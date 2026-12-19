import E128.IndepFill

/-!
# Phase 3, P3: the Petersen lemma (note 60 §3, Theorem P)

`Petersen` is the Kneser graph `K(5,2)`: its vertices `Fin 10` stand for the ten 2-subsets of
`{0,…,4}` (`petSet`, lexicographic order; `petSet_card`, `petSet_injective`, `petSet_surj` check
that
this is a bijection onto the 2-subsets), and two vertices are adjacent iff their 2-subsets are
disjoint. For `w ≥ 0` with `Σw = 1`:

  `β(Petersen, w, 1/2) ≤ 1/50`                                       (`petersen_lemma`).

Proof (note 60 §3). For `a ∈ {0,…,4}` the star `I_a = {x : a ∈ x}` (4 vertices) is independent;
`s_a = w(I_a)` and `Σ_a s_a = 2`. The other six vertices form three matched pairs `{bc, de}`
(`{b,c,d,e} = [5]∖{a}`), there are no edges between different pairs, and every vertex of `I_a` is
adjacent to exactly one end of each pair. If some `s_a ≥ 1/2`, `β ≤ 0`. Otherwise the star step
(`beta_le_star`) gives `β ≤ (1/2 − s_a)·s_a/2` for every `a`, so
`5β ≤ Σ_a (1/2 − s_a) s_a / 2 = 1/2 − (1/2)Σ s_a² ≤ 1/2 − 2/5 = 1/10`.
All finite combinatorial facts are checked by `decide`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

/-- The ten 2-subsets of `{0,…,4}`, in lexicographic order. -/
def petSet : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

theorem petSet_card : ∀ i, (petSet i).card = 2 := by decide

theorem petSet_injective : Function.Injective petSet := by decide

theorem petSet_surj : ∀ s : Finset (Fin 5), s.card = 2 → ∃ i, petSet i = s := by decide

/-- The Petersen graph `K(5,2)`: two 2-subsets of `{0,…,4}` are adjacent iff they are disjoint. -/
def Petersen : SimpleGraph (Fin 10) where
  Adj i j := Disjoint (petSet i) (petSet j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by revert i; decide⟩

instance : DecidableRel Petersen.Adj := fun _ _ => inferInstanceAs (Decidable (Disjoint _ _))

theorem petersen_adj_iff (i j : Fin 10) : Petersen.Adj i j ↔ Disjoint (petSet i) (petSet j) :=
  Iff.rfl

/-- The star `I_a = {x : a ∈ x}`. -/
def petStar (a : Fin 5) : Finset (Fin 10) := univ.filter fun v => a ∈ petSet v

theorem petStar_eq : petStar 0 = {0, 1, 2, 3} ∧ petStar 1 = {0, 4, 5, 6} ∧
    petStar 2 = {1, 4, 7, 8} ∧ petStar 3 = {2, 5, 7, 9} ∧ petStar 4 = {3, 6, 8, 9} := by decide

/-- One star step on the Petersen graph, with all combinatorial hypotheses checked by `decide`. -/
theorem pet_star {w : Fin 10 → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (I : Finset (Fin 10))
    (p q : Fin 3 → Fin 10) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ Petersen.Adj a b)
    (hpI : ∀ i, p i ∉ I) (hqI : ∀ i, q i ∉ I)
    (hne : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ q j)
    (hcross : ∀ i j, i ≠ j → ¬ Petersen.Adj (p i) (p j) ∧ ¬ Petersen.Adj (p i) (q j) ∧
      ¬ Petersen.Adj (q i) (q j))
    (hsplit : ∀ i, ∀ u ∈ I, (Petersen.Adj (p i) u ↔ ¬ Petersen.Adj (q i) u))
    (hcov : ∑ v, w v = ∑ v ∈ I, w v + ∑ i, (w (p i) + w (q i))) :
    (1 / 2 ≤ ∑ v ∈ I, w v → beta Petersen w (1 / 2) ≤ 0) ∧
    (∑ v ∈ I, w v ≤ 1 / 2 →
      beta Petersen w (1 / 2) ≤ (1 / 2 - ∑ v ∈ I, w v) * ((∑ v ∈ I, w v) / 2)) :=
  ⟨fun h => beta_le_zero_of_indep Petersen hw hI (by norm_num) h,
   fun h => beta_le_star Petersen hw I hI p q hpI hqI hne hcross hsplit (by rw [← hcov, hw1]) h⟩

/-- **P3 (the Petersen lemma; note 60 §3, Theorem P).** For every `w ≥ 0` on the Petersen graph
with `Σw = 1`, `β(Petersen, w, 1/2) ≤ 1/50`. -/
theorem petersen_lemma {w : Fin 10 → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) :
    beta Petersen w (1 / 2) ≤ 1 / 50 := by
  -- the five stars with their matchings
  have P0 := pet_star hw hw1 {0, 1, 2, 3} ![4, 5, 6] ![9, 8, 7] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [Fin.sum_univ_succ, Finset.sum_insert]; ring)
  have P1 := pet_star hw hw1 {0, 4, 5, 6} ![1, 2, 3] ![9, 8, 7] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [Fin.sum_univ_succ, Finset.sum_insert]; ring)
  have P2 := pet_star hw hw1 {1, 4, 7, 8} ![0, 2, 3] ![9, 6, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [Fin.sum_univ_succ, Finset.sum_insert]; ring)
  have P3 := pet_star hw hw1 {2, 5, 7, 9} ![0, 1, 3] ![8, 6, 4] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [Fin.sum_univ_succ, Finset.sum_insert]; ring)
  have P4 := pet_star hw hw1 {3, 6, 8, 9} ![0, 1, 2] ![7, 5, 4] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [Fin.sum_univ_succ, Finset.sum_insert]; ring)
  -- every vertex lies in exactly two stars: `Σ_a s_a = 2`
  have hS : ∑ v ∈ ({0, 1, 2, 3} : Finset (Fin 10)), w v
      + ∑ v ∈ ({0, 4, 5, 6} : Finset (Fin 10)), w v
      + ∑ v ∈ ({1, 4, 7, 8} : Finset (Fin 10)), w v + ∑ v ∈ ({2, 5, 7, 9} : Finset (Fin 10)), w v
      + ∑ v ∈ ({3, 6, 8, 9} : Finset (Fin 10)), w v = 2 := by
    have h := hw1
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    simp [Finset.sum_insert]
    norm_num at h ⊢
    linarith
  set s0 := ∑ v ∈ ({0, 1, 2, 3} : Finset (Fin 10)), w v
  set s1 := ∑ v ∈ ({0, 4, 5, 6} : Finset (Fin 10)), w v
  set s2 := ∑ v ∈ ({1, 4, 7, 8} : Finset (Fin 10)), w v
  set s3 := ∑ v ∈ ({2, 5, 7, 9} : Finset (Fin 10)), w v
  set s4 := ∑ v ∈ ({3, 6, 8, 9} : Finset (Fin 10)), w v
  by_cases h0 : 1 / 2 ≤ s0
  · linarith [P0.1 h0]
  by_cases h1 : 1 / 2 ≤ s1
  · linarith [P1.1 h1]
  by_cases h2 : 1 / 2 ≤ s2
  · linarith [P2.1 h2]
  by_cases h3 : 1 / 2 ≤ s3
  · linarith [P3.1 h3]
  by_cases h4 : 1 / 2 ≤ s4
  · linarith [P4.1 h4]
  have b0 := P0.2 (by linarith)
  have b1 := P1.2 (by linarith)
  have b2 := P2.2 (by linarith)
  have b3 := P3.2 (by linarith)
  have b4 := P4.2 (by linarith)
  nlinarith [sq_nonneg (s0 - 2 / 5), sq_nonneg (s1 - 2 / 5), sq_nonneg (s2 - 2 / 5),
    sq_nonneg (s3 - 2 / 5), sq_nonneg (s4 - 2 / 5)]

end E128

#print axioms E128.petSet_surj
#print axioms E128.pet_star
#print axioms E128.petersen_lemma
