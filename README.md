# Erdős problem #128 at edge density 0.1956: a Lean 4 proof package

This repository holds every Lean source needed to re-check, from scratch, a machine-checked proof
of the "sparse" case of Erdős problem #128 for triangle-free graphs whose edge density is at most
0.1956. It also holds a script that replays the proof. No compiled `.olean` files are included:
everything is rebuilt from source.

## 1. The statement

### In plain mathematics

Let G be a triangle-free finite simple graph on n ≥ 1 vertices with e(G) edges, and suppose

    2·e(G) ≤ 0.1956 · n²        (equivalently 10000·2e(G) ≤ 1956·n²).

Then some set S of exactly ⌊n/2⌋ vertices spans at most n²/50 edges.

Erdős problem #128 asks whether every graph on n vertices has a set of ⌊n/2⌋ vertices spanning
at most n²/50 edges, or else contains a triangle. This package proves that statement for
triangle-free graphs whose density is at most 0.1956.

The proof goes through a weighted statement, which it proves first. Let w ≥ 0 be vertex weights
with Σw = 1. Define:

- the weighted average degree `avgDeg G w = Σ_u Σ_v [u~v] w_u w_v`;
- β(G, w, 1/2), the least edge cost `e(y) = Σ_{uv∈E} y_u y_v` over all fractional halves y, that
  is, all y with 0 ≤ y ≤ w and Σy = 1/2.

If G is triangle-free and avgDeg G w ≤ 0.1956, then β(G, w, 1/2) ≤ 1/50. This weighted statement
is `GeneralBound (1956/10000)`. The unweighted statement follows from it through the generic
bridge `E128.L27B.erdos128_sparse_of`.

### In Lean (file `src/HF3Literal.lean`)

```lean
theorem E128.HF3.erdos128_sparse_01956 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1956 / 10000 * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50

theorem E128.HF3.erdos128_sparse_nat_01956 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3) (hE : 10000 * (2 * G.edgeFinset.card) ≤ 1956 * (Fintype.card V) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card ≤ (Fintype.card V) ^ 2
```

Both theorems rest on the weighted theorem in `src/HF3End.lean`:

```lean
theorem E128.HF3.bound : E128.L27B.GeneralBound.{u} (1956/10000)

-- lake/E128/L27Bridge.lean
def GeneralBound (d : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) → ∀ {w : V → ℝ}, (∀ v, 0 ≤ w v) →
      ∑ v, w v = 1 → avgDeg G w ≤ d → beta G w (1 / 2) ≤ 1 / 50
```

`beta`, `cost` and `avgDeg` are defined in `lake/E128/HalfCost.lean` and
`lake/E128/AvgDegree.lean`.

### In the formal-conjectures wording (file `src/FCErdos128.lean`)

The statement `erdos_128` of `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/128.lean`) reads, verbatim:

```lean
theorem erdos_128 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3
```

`src/FCErdos128.lean` proves exactly this wording with one extra hypothesis, the density bound
`2|E| ≤ 0.1956 n²`:

```lean
theorem Erdos128.erdos_128.variants.density_01956 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      10000 * (2 * G.edgeSet.ncard) ≤ 1956 * Fintype.card V ^ 2 →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3
```

It follows from `erdos128_sparse_nat_01956` with `V' = S` (then `2·⌊n/2⌋ + 1 ≥ n`), since the edges
of `G.induce S` inject into the edges of `G` inside `S` via `Sym2.map Subtype.val`. The case
`n = 0` is handled by `V' = ∅`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`;
`replay.sh final` checks this with `check/AxiomsFC.lean`.

## 2. What is proved, and the axioms

- **No hypotheses remain.** There is no `sorry` and no added `axiom`. Neither `native_decide` nor
  `implemented_by` is used: the large finite checks are done by the kernel (`decide`,
  `decide +kernel`, `rfl`).
- **Axioms.** `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for
  `erdos128_sparse_01956`, `erdos128_sparse_nat_01956` and `bound`. These are the three standard
  axioms of Lean and Mathlib.
- **Checked by the replay.** `replay.sh` checks this at the end with `check/Axioms.lean`. While
  compiling, it rejects any module whose log contains `error:`, `declaration uses 'sorry'` or
  `sorryAx`. It also rejects any module that prints a `depends on axioms` line naming another
  axiom.
- **Toolchain.** `leanprover/lean4:v4.37.0-rc2`, with Mathlib at commit
  `0c200c9b54fe785fbaeea52be8f47c60245788bc` (tag `v4.37.0-rc2`). Both are pinned in
  `lake/lean-toolchain` and `lake/lake-manifest.json`.

## 3. How to replay

You need Linux x86_64 (WSL 2 with systemd works), `elan`, `git`, `curl`, `python3`, `flock`,
`sha256sum` and a systemd user session (`systemd-run --user --scope` must work).

```bash
git clone <this repository> erdos128-0p1956 && cd erdos128-0p1956
bash replay.sh plan                # expected wall time, nothing compiled
WORKERS=2 bash replay.sh           # sums + lake + bundle + final
```

Stages, each resumable:

| stage | what it does |
|---|---|
| `sums` | `sha256sum -c SHA256SUMS` |
| `lake` | in `lake/`: `lake exe cache get` (Mathlib oleans), then the 284 needed E128 library modules one at a time in topological order, each in its own memory scope: `lake build +M:olean`, and from the first module where that fails (lake itself needed more than 17 GB at `E128.L29Keys`) plain `lake env lean -R . -o` for that module and all later ones |
| `bundle` | compiles the 1279 bundle modules of `src/` with plain `lean -j1 -o` in topological order into `build/`, with `LEAN_PATH = build : <lake env LEAN_PATH>` |
| `final` | runs `check/Axioms.lean` (`#print axioms` of the final theorems) and `check/AxiomsFC.lean` (the formal-conjectures wording) and checks the axiom lists |

Rules of the bundle stage (see `tools/replay_driver.py`):

- **Workers.** At most `WORKERS` Lean processes run at once (default 2, at most 3).
- **Memory scopes.** Each process runs under
  `systemd-run --user --scope -p MemoryMax=<cap>G -p MemorySwapMax=0`. The cap of a module is
  `ceil(1.15·peak + 0.5)` GiB, clamped to 6..20 GiB, where `peak` is the peak memory measured for
  that module in the original run (column `peak_gib` of `manifest.tsv`). The caps of the running
  modules add up to at most `BUDGET_GB` (default 19). A module whose cap exceeds the budget runs
  alone.
- **Free memory.** A module starts only if MemAvailable ≥ max(8 GiB, cap + 1).
- **Logs and resuming.** Each module writes `build/<M>.log`. A successful module writes
  `build/<M>.ok`, which records the sha256 of its source, its olean and the oleans of its
  dependencies. A rerun skips every module whose `.ok` still matches.
- **Failures.** After the first failure no new module starts. The modules already running finish,
  and then the script exits with code 1. Fix the cause and run the same command again.
- **Other options.** `ONLY="M1 M2"` compiles just those modules and their dependencies.
  `LAKE_PROJECT=/path` uses an existing lake project with the same toolchain and manifest instead
  of `lake/`; its E128 sources are checked byte for byte, and it is checked but not built.

### Hardware and time

- **Memory.** The largest module, `HF3Key1`, peaked at 18.5 GiB, and `HF3Key0` at 14.7 GiB. About
  60 other modules need 8 to 11.5 GiB. The machine therefore needs about 21 GiB of RAM available to
  Linux. The original run used WSL 2 with 21.5 GiB on a 16-thread laptop.
- **Time.** The measured compile times of the bundle modules add up to about 32 CPU-hours.
  `replay.sh plan` simulates the scheduler with these times:
  - 1 worker: about 32 h;
  - 2 workers: about 21 h;
  - 3 workers: about 20 h.

  The big HF3 key modules have to run nearly alone, which is why extra workers help little. Add
  the Mathlib cache download (about 5 GB) and the `lake build` of the E128 library. In the clean replay of 19–20 December 2026
  that stage took about 7.5 h (one module at a time).
- **Disk.** About 6.5 GB for `build/`, plus about 7 GB for Mathlib and the lake build.

## 4. Provenance

- **Lake library.** The E128 lake library (`lake/E128`) was written in this project. It contains
  the half-cost framework, the bridge from weighted to unweighted statements, and the reduction of
  the 0.1956 case to finite certificate checks.
- **Codex.** The certificate modules up to bundle 89 were written by an earlier AI model (Codex),
  which led the Lean work for a while. That covers the files from Codex's `outputs/` and from its
  check stages `check38`, `check40`, `check51`, `check70` and `check89`.
- **Completion.** The proof was then taken over and completed in this project:
  - bundle 90;
  - bundle 91, which closes the hypothesis `ht` and adds repairs of some Codex modules;
  - the HF3 bundle, which closes the last hypothesis, `identityGoal bank`;
  - `HF3Literal`, which gives the unweighted form.
- **Origin of each file.** Column `origin` of `manifest.tsv` records where each source was taken
  from. `CX:` is the earlier model's work folder and `R3:` is this project's output folder.
- **How the sources were matched.** For every module, the source was matched to the compiled
  object that the final run actually loaded:
  - for 1249 modules, by the source sha256 recorded by the check run that compiled it;
  - for 29 small early modules, by file time;
  - for the 284 lake modules, as byte-identical with the lake project that was built.
- **Byte-identical recompiles.** Several modules were recompiled in the dry test and gave
  byte-identical `.olean` files: L30Split, L30Bridge, L30Lift, L30Table, E128.L29CovDef,
  E128.L29Fam and E128.L29Sq25.

## 5. Layout

| path | content |
|---|---|
| `src/*.lean` | the 1279 bundle modules (flat; module name = file name): the 1278 modules of the proof plus `FCErdos128` |
| `lake/` | lake project `e128`: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `E128.lean` (root importing the 284 needed modules), `E128/*.lean` |
| `check/Axioms.lean`, `check/AxiomsFC.lean` | final `#print axioms` checks |
| `manifest.tsv` | all 1563 modules in topological order: module, kind (`lake`/`bundle`), path, sha256, dependencies, measured peak (GiB) and time (s), origin |
| `SHA256SUMS` | sha256 of every file in the repository |
| `replay.sh`, `tools/replay_driver.py` | the replay |
| `lean-toolchain` | the same toolchain pin at the top level |
| `LICENSE` | MIT |

The final theorems are in `src/HF3Literal.lean`. The last module of `manifest.tsv`,
`src/FCErdos128.lean`, restates them in the formal-conjectures wording (origin `pkg:`: written
directly in this package).
