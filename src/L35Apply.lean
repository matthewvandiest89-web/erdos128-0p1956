import L35Sep
import L33TopFibre
import L33FiveCompletion

/-! Local orbit tests for seven- and five-root signatures.
Validity checks take place on a single nine-mask, never on a list of genD 9.
The explicit Separated argument may be filled by L35.separated. -/
namespace E128.L35
open E128.L30 E128.L29 E128.L28 E128.Eight E128.Seven Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local irreducible] R9 genD fingerprint

def free9 (m : ℕ) := decide (∀ a b c : Fin 9,
  adjC m a b = true → adjC m b c = true → ¬ adjC m a c = true)

def valid9 (m : ℕ) := free9 m && (permN 9 m (fun i => i) == m)

def graph9 (m : ℕ) : SimpleGraph (Fin 9) where
  Adj i j := adjC m i j = true
  symm := by
    constructor
    intro i j h
    rw [adjC_comm]
    exact h
  loopless := ⟨fun i h => by rw [adjC_self] at h; exact Bool.false_ne_true h⟩

theorem mem_gen {m : ℕ} (hm : valid9 m = true) : m ∈ genD 9 := by
  rw [valid9,Bool.and_eq_true] at hm
  obtain ⟨hf,he⟩ := hm
  unfold free9 at hf
  letI : DecidableRel (graph9 m).Adj := fun i j =>
    inferInstanceAs (Decidable (adjC m i j = true))
  have ht : ∀ a b c, (graph9 m).Adj a b → (graph9 m).Adj b c → ¬ (graph9 m).Adj a c :=
    of_decide_eq_true hf
  have ht' := TmC_mem_genD (graph9 m) ht 9 (fun i => i)
  have heq : TmC (graph9 m) 9 (fun i => i) = permN 9 m (fun i => i) := by
    unfold TmC permN
    apply congrArg (maskC 9)
    funext i j
    change decide (adjC m i j = true) = adjC m i j
    simp
  rw [heq,eq_of_beq he] at ht'
  exact ht'

theorem valid_perm {r : ℕ} (hr : free9 r = true) (σ : P) :
    valid9 (permN 9 r σ) = true := by
  rw [valid9,Bool.and_eq_true]
  refine ⟨?_,beq_iff_eq.mpr (permN_id_permN r σ)⟩
  have he (i j : Fin 9) : adjC (permN 9 r σ) i j = adjC r (σ i) (σ j) := by
    by_cases h : i = j
    · subst j
      simp [adjC_self]
    · exact adjC_permN r σ h
  unfold free9 at hr ⊢
  rw [decide_eq_true_eq] at hr ⊢
  intro a b c
  simp only [he]
  exact hr (σ a) (σ b) (σ c)

attribute [local irreducible] permN valid9 free9

theorem orbit_test (hs : Separated) {m r : ℕ} (hr : r ∈ R9) (ht : free9 r = true) :
    (∃ σ : P, permN 9 r σ = m) ↔ valid9 m = true ∧ fingerprint m = fingerprint r := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨valid_perm ht σ,fingerprint_perm r σ⟩
  · rintro ⟨hm,h⟩
    exact (fingerprint_iff hs (mem_gen hm) hr).mp h

section Five
open E128.L33Five

def candidates (r : ℕ) (s : Sig) :=
  ((univ : Finset Missing).image (rebuild s)).filter fun m =>
    raw m = s ∧ valid9 m = true ∧ fingerprint m = fingerprint r

theorem five_completions (hs : Separated) {r : ℕ} (hr : r ∈ R9)
    (ht : free9 r = true) (s : Sig) : completions r s = candidates r s := by
  ext m
  constructor
  · intro hm
    have h := from_completion hm
    obtain ⟨ho,he⟩ := mem_filter.mp hm
    obtain ⟨σ,_,hσ⟩ := mem_image.mp ho
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,h⟩,he,
      (orbit_test hs hr ht).mp ⟨σ,hσ⟩⟩
  · intro hm
    obtain ⟨_,he,h⟩ := mem_filter.mp hm
    obtain ⟨σ,hσ⟩ := (orbit_test hs hr ht).mpr h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨σ,mem_univ _,hσ⟩,he⟩

theorem five_count (hs : Separated) {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r) (s : Sig) :
    ((domain.filter fun σ : P => key (permN 9 r σ) = sorted s).card) * mult s =
      (stabF action r).card * (candidates r s).card := by
  rw [← five_completions hs hr ht]
  exact fibre r hn s
end Five

section Top
open E128.L33Top

def canon (s : Sig) : Sig :=
  (s.1, min s.2.1 s.2.2.1, max s.2.1 s.2.2.1, s.2.2.2)

theorem top_realized (r : ℕ) (σ : P) :
    ∃ τ : P, raw (permN 9 r τ) = signature r σ := by
  unfold signature
  rcases le_total (cell r σ 7) (cell r σ 8) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨σ,raw_matches (matches_run r σ)⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨σ * Equiv.swap 7 8,raw_matches (matches_flip r σ)⟩

attribute [local irreducible] raw signature rebuild

theorem top_test (hs : Separated) {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true)
    (s : Sig) (hc : canon s = s) :
    (∃ σ : P, signature r σ = s) ↔ raw (rebuild s) = s ∧
      valid9 (rebuild s) = true ∧ fingerprint (rebuild s) = fingerprint r := by
  constructor
  · rintro ⟨σ,rfl⟩
    obtain ⟨τ,hτ⟩ := top_realized r σ
    have h : permN 9 r τ = rebuild (signature r σ) := by
      rw [← hτ,rebuild_eq]
    exact ⟨by rw [← h,hτ],(orbit_test hs hr ht).mp ⟨τ,h⟩⟩
  · rintro ⟨hraw,h⟩
    obtain ⟨σ,hσ⟩ := (orbit_test hs hr ht).mpr h
    have hcan : canon (raw (permN 9 r σ)) = signature r σ := by
      rw [raw_matches (matches_run r σ)]
      unfold canon signature
      rfl
    refine ⟨σ,?_⟩
    rw [← hcan,hσ,hraw,hc]

theorem top_count (hs : Separated) {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r) (s : Sig) (hc : canon s = s) :
    ((domain.filter fun σ => signature r σ = s).card) * mult s =
      if raw (rebuild s) = s ∧ valid9 (rebuild s) = true ∧
         fingerprint (rebuild s) = fingerprint r then autCount r else 0 := by
  split
  next h =>
      obtain ⟨τ,hτ⟩ := (top_test hs hr ht s hc).mpr h
      rw [← hτ]
      exact fibre r hn τ
  next h =>
      have he : (domain.filter fun σ => signature r σ = s) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro σ hσ
        exact h ((top_test hs hr ht s hc).mp ⟨σ,(mem_filter.mp hσ).2⟩)
      rw [he,card_empty,zero_mul]
end Top

theorem classify {r m : ℕ} (hr : r ∈ R9) (ht : free9 r = true) :
    (∃ σ : P, permN 9 r σ = m) ↔ valid9 m = true ∧ fingerprint m = fingerprint r :=
  orbit_test separated hr ht

#print axioms classify
#check five_count separated
#check top_count separated
#print axioms orbit_test
#print axioms five_count
#print axioms top_count
end
end E128.L35
