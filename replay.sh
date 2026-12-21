#!/usr/bin/env bash
# Replay the Lean proof of the bound 0.1956 for Erdős problem #128 from source.
#
#   bash replay.sh            # = sums + lake + bundle + final
#   bash replay.sh sums       # check SHA256SUMS
#   bash replay.sh lake       # Mathlib cache + `lake build` of the 284 E128 library modules
#   bash replay.sh bundle     # compile the 1279 bundle modules with plain `lean -o` into $BUILD
#   bash replay.sh final      # `#print axioms` of the final theorems, incl. the formal-conjectures wording (needs bundle)
#   bash replay.sh plan       # print the expected wall time (nothing is compiled)
# Every stage is resumable: finished modules (matching .ok) are skipped.
#
# Environment (all optional):
#   WORKERS=2        parallel Lean processes, 1..MAX_WORKERS (MAX_WORKERS=3)
#   BUDGET_GB=19     the MemoryMax caps of the running modules add up to at most this
#   CAP_MIN_GB=6     smallest per-process cap; CAP_MAX_GB=20 largest (HF3Key1 peaks at 18.5 GiB)
#   MIN_FREE_GB=8    a new process starts only if MemAvailable >= this (and >= its cap + 1)
#   TIMEOUT=14400    seconds per module
#   BUILD=./build    output directory for the bundle .olean/.log/.ok files
#   LAKE_PROJECT     lake project providing Mathlib + E128 (default ./lake).  An existing project
#                    may be given instead (same lean-toolchain and lake-manifest.json, byte-identical
#                    E128 sources are checked); it is then only checked, not built (`--no-build`).
#   ONLY="A B"       compile only these bundle modules and their dependencies
#   NO_SCOPE=1       run without systemd memory scopes (refused unless also FORCE=1)
#   FORCE=1          start even if another lean/lake process is running
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
mode=${1:-all}
case "$mode" in all|sums|lake|bundle|final|plan) ;; *) sed -n 2,26p "$0"; exit 2 ;; esac
WORKERS=${WORKERS:-2}; MAX_WORKERS=${MAX_WORKERS:-3}; BUDGET_GB=${BUDGET_GB:-19}
CAP_MIN_GB=${CAP_MIN_GB:-6}; CAP_MAX_GB=${CAP_MAX_GB:-20}; MIN_FREE_GB=${MIN_FREE_GB:-8}
TIMEOUT=${TIMEOUT:-14400}; BUILD=${BUILD:-$here/build}; LAKE_PROJECT=${LAKE_PROJECT:-$here/lake}
[[ "$WORKERS" =~ ^[0-9]+$ ]] && (( WORKERS >= 1 && WORKERS <= MAX_WORKERS && MAX_WORKERS <= 3 )) \
  || { echo "WORKERS must be 1..3"; exit 2; }
drv=(python3 -B "$here/tools/replay_driver.py" --pkg "$here" --build "$BUILD" --workers "$WORKERS"
     --budget "$BUDGET_GB" --cap-min "$CAP_MIN_GB" --cap-max "$CAP_MAX_GB" --min-free "$MIN_FREE_GB"
     --timeout "$TIMEOUT")
if [[ "$mode" == plan ]]; then "${drv[@]}" --simulate; exit 0; fi

if [[ -z "${FORCE:-}" ]] && { pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; }; then
  echo 'another lean/lake process is running: not starting (FORCE=1 overrides)'; exit 2
fi
mkdir -p "$BUILD"
exec 9>"$BUILD/replay.lock"
flock -n 9 || { echo "another replay.sh is using $BUILD"; exit 2; }
log() { echo "$(date '+%F %T') $*" | tee -a "$BUILD/replay.log"; }

do_sums() {
  log "checking SHA256SUMS"
  (cd "$here" && sha256sum -c --quiet SHA256SUMS) || { log 'SHA256SUMS mismatch'; exit 1; }
  log "SHA256SUMS OK"
}

# run a command in its own memory scope (unless NO_SCOPE=1 FORCE=1)
scoped() {
  local g=$1; shift
  if [[ -n "${NO_SCOPE:-}" ]]; then "$@"
  else systemd-run --user --scope -q -p MemoryMax="${g}G" -p MemorySwapMax=0 "$@"; fi
}

lake_mods() { awk -F'\t' '$2=="lake"{print $1}' "$here/manifest.tsv"; }

do_lake() {
  command -v lake >/dev/null || { echo 'lake not found: install elan (https://github.com/leanprover/elan)'; exit 2; }
  if [[ "$(cd "$LAKE_PROJECT" && pwd)" == "$here/lake" ]]; then
    cd "$here/lake"
    log "lake exe cache get (Mathlib oleans; about 5 GB download on a clean machine)"
    lake exe cache get 2>&1 | tail -3 | tee -a "$BUILD/replay.log"
    # One module at a time in manifest (topological) order: a single `lake build E128` runs many
    # lean processes at once and was OOM-killed at 19 GB on a 21.5 GB machine.
    # Lean elaborates the theorems of a file in parallel threads; with many `decide +kernel` proofs
    # (E128.L29Keys) that peaked above 17 GB. One thread keeps every module far below the cap.
    export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
    local cap=${LAKE_CAP_GB:-$BUDGET_GB} k=0 n; n=$(lake_mods | wc -l)
    log "lake build of the $n E128 modules, one at a time (MemoryMax=${cap}G each)"
    : > "$BUILD/lake_build.log"
    # `lake build` keeps the whole dependency job graph in memory; for E128.L29Keys that exceeded 17 GB
    # while plain `lean` needs about 0.5 GB (note 216L). If `lake build` of a module fails, that module
    # and every later one are compiled with `lake env lean -R . -o` instead (same sources, same oleans).
    local direct=0
    for m in $(lake_mods); do
      k=$((k+1))
      if (( direct == 0 )); then
        scoped "$cap" lake build "+$m:olean" >> "$BUILD/lake_build.log" 2>&1 && { (( k % 25 == 0 )) && log "lake: $k/$n built"; continue; }
        log "lake build of $m failed; compiling it and all later lake modules with plain lean -o"
        direct=1
      fi
      local rel; rel=$(awk -F'\t' -v m="$m" '$1==m{print $3}' "$here/manifest.tsv"); rel=${rel#lake/}
      mkdir -p ".lake/build/lib/lean/$(dirname "$rel")"
      if ! scoped "$cap" lake env lean -R . -o ".lake/build/lib/lean/${rel%.lean}.olean" \
             -i ".lake/build/lib/lean/${rel%.lean}.ilean" "$rel" >> "$BUILD/lake_build.log" 2>&1; then
        tail -20 "$BUILD/lake_build.log"; log "lean -o failed at $m ($k/$n)"; exit 1
      fi
      (( k % 25 == 0 )) && log "lake: $k/$n built"
    done
    tail -2 "$BUILD/lake_build.log"
    ! grep -Eq "declaration uses 'sorry'|error:" "$BUILD/lake_build.log" || { log 'lake build reports sorry/error'; exit 1; }
  else
    log "using existing lake project $LAKE_PROJECT (checked, not built)"
    for f in lean-toolchain lake-manifest.json; do
      cmp -s <(tr -d '\r' < "$here/lake/$f") <(tr -d '\r' < "$LAKE_PROJECT/$f") \
        || { log "$f of $LAKE_PROJECT differs from lake/$f"; exit 1; }
    done
    awk -F'\t' '$2=="lake"{print $4"  "$3}' "$here/manifest.tsv" | sed 's#  lake/#  #' \
      | (cd "$LAKE_PROJECT" && sha256sum -c --quiet -) || { log "E128 sources of $LAKE_PROJECT differ"; exit 1; }
    (cd "$LAKE_PROJECT" && lake build --no-build $(lake_mods | sed 's/^/+/; s/$/:olean/') >/dev/null) \
      || { log "the E128 modules of $LAKE_PROJECT are not built: run lake build there"; exit 1; }
  fi
  log "lake part OK"
}

setup_env() {
  LEAN=$(cd "$LAKE_PROJECT" && { elan which lean 2>/dev/null || lake env which lean; })
  "$LEAN" --version | grep -q 'version 4.37.0-rc2' || { echo "wrong lean: $($LEAN --version)"; exit 2; }
  export LEAN_PATH="$BUILD:$(cd "$LAKE_PROJECT" && lake env printenv LEAN_PATH)"
  ulimit -s 262144 || true
  scope=1
  if [[ -n "${NO_SCOPE:-}" ]]; then
    [[ -n "${FORCE:-}" ]] || { echo 'NO_SCOPE needs FORCE=1 (memory caps are then not enforced)'; exit 2; }
    scope=0
  else
    systemd-run --user --scope -q -p MemoryMax=1G -p MemorySwapMax=0 true \
      || { echo 'systemd user scopes unavailable (WSL: enable systemd in /etc/wsl.conf); NO_SCOPE=1 FORCE=1 to run without caps'; exit 2; }
  fi
}

do_bundle() {
  setup_env
  log "bundle: $(awk -F'\t' '$2=="bundle"' "$here/manifest.tsv" | wc -l) modules, WORKERS=$WORKERS, LEAN=$LEAN"
  free -g | sed -n 1,2p
  "${drv[@]}" --lean "$LEAN" --scope "$scope" --only "${ONLY:-}" && code=0 || code=$?
  log "bundle exit $code"
  (( code == 0 )) || exit $code
}

do_final() {
  setup_env
  local m
  for m in HF3Literal FCErdos128; do
    [[ -f "$BUILD/$m.olean" && -f "$BUILD/$m.ok" ]] || { echo "$m not built: run bundle first"; exit 2; }
  done
  log "final: #print axioms"
  cd "$here"
  check_axioms check/Axioms.lean Axioms \
    E128.HF3.erdos128_sparse_01956 E128.HF3.erdos128_sparse_nat_01956 E128.HF3.bound
  # the formal-conjectures wording of erdos_128 (sparse range), src/FCErdos128.lean
  check_axioms check/AxiomsFC.lean AxiomsFC Erdos128.erdos_128.variants.density_01956
  log "FINAL OK: the theorems depend only on propext, Classical.choice, Quot.sound"
}

# check_axioms <check file> <log name> <theorem>...: run the check file, require every theorem's
# `depends on axioms` line to list only propext, Classical.choice, Quot.sound, and no error/sorry
check_axioms() {
  local f=$1 lg="$BUILD/$2.log"; shift 2
  scoped "$CAP_MAX_GB" "$LEAN" -j1 -s262144 "$f" > "$lg" 2>&1 || { cat "$lg"; log "final check $f FAILED"; exit 1; }
  cat "$lg"
  python3 - "$lg" "$@" <<'PY' || { log "final check $f FAILED"; exit 1; }
import re, sys
t = open(sys.argv[1], encoding="utf-8").read()
want = sys.argv[2:]
ok = True
for n in want:
    m = re.search(r"'%s' depends on axioms: \[([^\]]*)\]" % re.escape(n), t)
    ax = sorted(x.strip() for x in m.group(1).split(",")) if m else None
    good = ax is not None and set(ax) <= {"propext", "Classical.choice", "Quot.sound"}
    print(("OK   " if good else "BAD  ") + n + " : " + (", ".join(ax) if ax else "no axiom line"))
    ok &= good
if re.search(r"error|sorry", t):
    print("BAD  error/sorry in output"); ok = False
sys.exit(0 if ok else 1)
PY
}

case "$mode" in
  sums) do_sums ;;
  lake) do_lake ;;
  bundle) do_bundle ;;
  final) do_final ;;
  all) do_sums; do_lake; do_bundle; do_final ;;
esac
