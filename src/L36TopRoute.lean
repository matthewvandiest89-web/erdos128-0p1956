import L35Apply
import L33Link
import L33TopCode
/-! Global routing of seven-root signatures to the row certificate.
    There is no need to test every key against every row. -/
namespace E128.L36Top
open E128.L29 E128.L30 E128.L33 E128.L33Top E128.L35 Finset
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 100000

theorem all_found : table.all found = true := by
  simp only [table,List.all_append,Bool.and_self,found00, found01, found02, found03, found04, found05, found06, found07, found08, found09, found10, found11, found12, found13, found14, found15, found16, found17, found18, found19, found20, found21, found22, found23, found24, found25, found26, found27, found28, found29]

attribute [local irreducible] table R9 fingerprint inverse9 signature rebuild raw active value
  E128.Eight.permN valid9 free9 topDomain autCount

theorem lookup_ok {r : ℕ} (hr : r ∈ R9) : inverse9.get (fingerprint r) = r := by
  rw [← table_masks] at hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp all_found x hx)

def owner (s : Sig) := inverse9.get (fingerprint (rebuild s))

def Good (s : Sig) : Prop :=
  canon s = s ∧ raw (rebuild s) = s ∧ valid9 (rebuild s) = true

theorem owner_eq {s : Sig} (hs : Good s) :
    owner s ∈ R9 ∧ fingerprint (rebuild s) = fingerprint (owner s) := by
  obtain ⟨r,hr,τ,hτ,he⟩ := cov9 _ (mem_gen hs.2.2)
  let e : P := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have he' : E128.Eight.permN 9 r e = rebuild s := he
  have hf : fingerprint (rebuild s) = fingerprint r :=
    he' ▸ fingerprint_perm r e
  have ho : owner s = r := by rw [owner,hf,lookup_ok hr]
  rw [ho]
  exact ⟨hr,hf⟩

theorem canon_signature (r : ℕ) (σ : P) : canon (signature r σ) = signature r σ := by
  unfold canon signature
  simp only [min_eq_left (min_le_max : min (cell r σ 7) (cell r σ 8) ≤
    max (cell r σ 7) (cell r σ 8)),max_eq_right (min_le_max :
    min (cell r σ 7) (cell r σ 8) ≤ max (cell r σ 7) (cell r σ 8))]

theorem actual {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true) (σ : P) :
    Good (signature r σ) ∧ owner (signature r σ) = r := by
  have hc := canon_signature r σ
  have h := (top_test separated hr ht _ hc).mp ⟨σ,rfl⟩
  exact ⟨⟨hc,h.1,h.2.1⟩, by rw [owner,h.2.2,lookup_ok hr]⟩

/-- Two global obligations. Each stored key is well formed and filed at
    its owner, and all admissible active extensions have been filed. -/
structure Routing (K : ℕ → Finset Sig) : Prop where
  stored : ∀ r, ∀ s ∈ K r, Good s ∧ owner s = r
  full : ∀ s, active s.1 = true → Good s → s ∈ K (owner s)

variable {K : ℕ → Finset Sig} {r : ℕ}

theorem covered (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true) (σ : P)
    (h : active (signature r σ).1 = true) : signature r σ ∈ K r := by
  obtain ⟨hg,ho⟩ := actual hr ht σ
  have hm := C.full _ h hg
  rw [ho] at hm
  exact hm

theorem omitted (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true) (σ : P)
    (hn : signature r σ ∉ K r) : value (signature r σ) = 0 := by
  apply inactive
  cases h : active (signature r σ).1
  · rfl
  · exact (hn (covered C hr ht σ h)).elim

theorem counts (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true)
    (hn : E128.Eight.permN 9 r (fun i => i) = r)
    {s : Sig} (hs : s ∈ K r) {n : ℕ} (h : n * mult s = autCount r) :
    n = hit topDomain (signature r) s := by
  obtain ⟨hg,ho⟩ := C.stored r s hs
  have hf := (owner_eq hg).2
  rw [ho] at hf
  have hc := top_count separated hr ht hn s hg.1
  rw [ite_eq_left (And.intro hg.2.1 (And.intro hg.2.2 hf))] at hc
  have hp : 0 < mult s := by unfold mult; split <;> decide
  unfold hit topDomain
  unfold domain at hc
  exact Nat.eq_of_mul_eq_mul_right hp (h.trans hc.symm)

/-- Only the stored keys need local inequalities. The number of
    nonnegative omitted terms is immaterial, including for an empty row. -/
def certificate (C : Routing K) (x : Row) (hr : x.mask ∈ R9) (ht : free9 x.mask = true)
    (hn : E128.Eight.permN 9 x.mask (fun i => i) = x.mask)
    (n : Sig → ℕ) (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hc : ∀ s ∈ K x.mask, n s * mult s = autCount x.mask)
    (hl : ∀ s ∈ K x.mask, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (hb : x.a * 362880 * (den : ℤ) ≤ 100000000 * E128.L33.score (K x.mask) n lo) : TopCert x where
  keys := K x.mask
  n := n
  lo := lo
  den := den
  pos := hp
  counts := fun s hs => counts C hr ht hn hs (hc s hs)
  localBound := hl
  omitted := fun σ _ h => le_of_eq (omitted C hr ht σ h).symm
  check := hb

def emptyCertificate (C : Routing K) (x : Row) (hr : x.mask ∈ R9)
    (ht : free9 x.mask = true) (he : K x.mask = ∅) (ha : x.a = 0) : TopCert x where
  keys := ∅
  n := fun _ => 0
  lo := fun _ => 0
  den := 1
  pos := Nat.zero_lt_one
  counts := by simp
  localBound := by simp
  omitted := by
    intro σ _ _
    exact le_of_eq (omitted C hr ht σ (by rw [he]; simp)).symm
  check := by simp [ha,E128.L33.score]

#print axioms owner_eq
#print axioms counts
#print axioms omitted
#print axioms certificate
#print axioms emptyCertificate
end
end E128.L36Top
