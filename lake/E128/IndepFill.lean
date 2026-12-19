import E128.GroupPiece

/-!
# Phase 3: independent halves, filled independent sets, and the star-and-matching bound

General lemmas used for the C5 lemma and the Petersen lemma (note 60 §2–§3).

* `beta_le_zero_of_indep` (note 60, Lemma 8): an independent set `I` with `w(I) ≥ s` gives
  `β(G,w,s) ≤ 0`.
* `beta_le_fill`: `I`, `J` disjoint independent sets, `w(I) ≤ s ≤ w(I) + w(J)`, and every `x ∈ J`
  has `w(N(x) ∩ I) ≤ M`. Then `β(G,w,s) ≤ (s − w(I))·M`. (The half is `w|_I` plus the proportional
  fill `(ρ/w(J))·w|_J`, `ρ = s − w(I)`; its only edges are `I`–`J` edges.)
* `beta_le_star`: the step of Theorem P (note 60 §3). `I` independent, three disjoint pairs
  `{p_i, q_i}` outside `I` covering the rest of the weight, no edges between different pairs, and
  every `u ∈ I` adjacent to exactly one of `p_i, q_i`. Then, with `Σw = 1` and `w(I) ≤ 1/2`,
  `β(G,w,1/2) ≤ (1/2 − w(I))·w(I)/2`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cost_restrictW_indep (w : V → ℝ) {I : Finset V} (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    cost G (restrictW w I) = 0 := by
  rw [cost, bil_eq_zero_of_indep G I hI (fun v hv => by simp [restrictW, hv])
    (fun v hv => by simp [restrictW, hv])]
  simp

/-- `w(N(x) ∩ I)`, written as a filtered sum. -/
theorem nbr_inter_eq_filter (x : V) (I : Finset V) :
    G.neighborFinset x ∩ I = I.filter (G.Adj x) := by
  ext u; simp [and_comm]

/-- **Note 60, Lemma 8 (independent half).** If `I` is independent and `0 ≤ s ≤ w(I)`, then
`β(G,w,s) ≤ 0`. -/
theorem beta_le_zero_of_indep {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {I : Finset V}
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) {s : ℝ} (hs0 : 0 ≤ s) (hsI : s ≤ ∑ v ∈ I, w v) :
    beta G w s ≤ 0 := by
  have hρ : s = s - ∑ v ∈ (∅ : Finset V), w v := by simp
  have h := beta_le_lemmaG G hw (disjoint_empty_left I) hI (empty_subset ∅) zero_le_one
    le_rfl hρ hs0 (by rw [one_mul]; exact hsI)
  have h0 : cost G (restrictW w ∅) = 0 := cost_restrictW_indep G w (by simp)
  simpa [h0] using h

/-- **Filled independent set.** `I`, `J` disjoint and independent, `w(I) ≤ s ≤ w(I) + w(J)`, and
`w(N(x) ∩ I) ≤ M` for every `x ∈ J`. Then `β(G,w,s) ≤ (s − w(I))·M`. -/
theorem beta_le_fill {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {I J : Finset V} (hIJ : Disjoint I J)
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (hJ : ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) {s M : ℝ}
    (hs0 : ∑ v ∈ I, w v ≤ s) (hs1 : s ≤ ∑ v ∈ I, w v + ∑ v ∈ J, w v)
    (hM : ∀ x ∈ J, ∑ u ∈ I.filter (G.Adj x), w u ≤ M) :
    beta G w s ≤ (s - ∑ v ∈ I, w v) * M := by
  set ρ := s - ∑ v ∈ I, w v with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρJ : ρ ≤ 1 * ∑ v ∈ J, w v := by linarith
  obtain ⟨hr0, -, hrW⟩ := ratio_props hw J zero_le_one hρ0 hρJ
  have hfeas := groupHalf_feasible hw hIJ hρ zero_le_one le_rfl hρ0 hρJ
  refine (beta_le_cost G hfeas).trans ?_
  have hbil : bil G (restrictW w J) (restrictW w I) =
      ∑ x ∈ J, w x * ∑ u ∈ I.filter (G.Adj x), w u := by
    rw [bil_eq_sum_nbr]
    simp only [sum_restrictW]
    rw [sum_restrictW_mul w _ J]
    simp only [nbr_inter_eq_filter]
  have hle : ∑ x ∈ J, w x * ∑ u ∈ I.filter (G.Adj x), w u ≤ (∑ v ∈ J, w v) * M := by
    rw [sum_mul]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hM x hx) (hw x)
  rw [groupHalf, cost_add_smul, cost_restrictW_indep G w hI, cost_restrictW_indep G w hJ,
    bil_comm, hbil]
  have := mul_le_mul_of_nonneg_left hle hr0
  rw [← mul_assoc, hrW] at this
  linarith

/-- **The star step of Theorem P (note 60 §3).** `I` independent; `p, q : Fin 3 → V` three pairs
outside `I`, the six vertices distinct, no edge between different pairs; the weight outside `I`
sits on the pairs; every `u ∈ I` is adjacent to exactly one of `p_i`, `q_i`. If `Σw = 1` and
`w(I) ≤ 1/2`, then `β(G,w,1/2) ≤ (1/2 − w(I))·w(I)/2`. -/
theorem beta_le_star {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (I : Finset V)
    (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (p q : Fin 3 → V)
    (hpI : ∀ i, p i ∉ I) (hqI : ∀ i, q i ∉ I)
    (hne : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ q j)
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (p i) (p j) ∧ ¬ G.Adj (p i) (q j) ∧ ¬ G.Adj (q i) (q j))
    (hsplit : ∀ i, ∀ u ∈ I, (G.Adj (p i) u ↔ ¬ G.Adj (q i) u))
    (hsum : 1 = ∑ v ∈ I, w v + ∑ i, (w (p i) + w (q i)))
    (hI2 : ∑ v ∈ I, w v ≤ 1 / 2) :
    beta G w (1 / 2) ≤ (1 / 2 - ∑ v ∈ I, w v) * ((∑ v ∈ I, w v) / 2) := by
  set sI := ∑ v ∈ I, w v with hsI
  have hsI0 : 0 ≤ sI := sum_nonneg fun v _ => hw v
  -- `c(x) = w(N(x) ∩ I)`
  set c : V → ℝ := fun x => ∑ u ∈ I.filter (G.Adj x), w u with hc
  have hcpq : ∀ i, c (p i) + c (q i) = sI := by
    intro i
    simp only [hc, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    by_cases h : G.Adj (p i) u
    · simp [h, (hsplit i u hu).1 h]
    · have : G.Adj (q i) u := by by_contra h'; exact h ((hsplit i u hu).2 h')
      simp [h, this]
  -- the cheaper endpoint `x i` and the other endpoint `x' i`
  set x : Fin 3 → V := fun i => if c (p i) ≤ c (q i) then p i else q i with hx
  set x' : Fin 3 → V := fun i => if c (p i) ≤ c (q i) then q i else p i with hx'
  have hxc : ∀ i, c (x i) ≤ sI / 2 := by
    intro i; have := hcpq i
    simp only [hx]; split_ifs with h <;> linarith
  have hxw : ∀ i, w (x i) + w (x' i) = w (p i) + w (q i) := by
    intro i; simp only [hx, hx']; split_ifs <;> ring
  have hx_mem : ∀ i, x i = p i ∨ x i = q i := by
    intro i; simp only [hx]; split_ifs <;> simp
  have hx'_mem : ∀ i, x' i = p i ∨ x' i = q i := by
    intro i; simp only [hx']; split_ifs <;> simp
  -- facts about a choice `y i ∈ {p i, q i}`
  have choice_inj : ∀ y : Fin 3 → V, (∀ i, y i = p i ∨ y i = q i) → Function.Injective y := by
    intro y hy i j hij
    by_contra h
    rcases hy i with hi | hi <;> rcases hy j with hj | hj <;> rw [hi, hj] at hij
    · exact (hne i j h).1 hij
    · exact (hne i j h).2.1 hij
    · exact (hne j i (Ne.symm h)).2.1 hij.symm
    · exact (hne i j h).2.2 hij
  have choice_indep : ∀ y : Fin 3 → V, (∀ i, y i = p i ∨ y i = q i) →
      ∀ a ∈ univ.image y, ∀ b ∈ univ.image y, ¬ G.Adj a b := by
    intro y hy a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    by_cases h : i = j
    · subst h; exact G.irrefl hab
    rcases hy i with hi | hi <;> rcases hy j with hj | hj <;> rw [hi, hj] at hab
    · exact (hcross i j h).1 hab
    · exact (hcross i j h).2.1 hab
    · exact (hcross j i (Ne.symm h)).2.1 hab.symm
    · exact (hcross i j h).2.2 hab
  have choice_sum : ∀ y : Fin 3 → V, (∀ i, y i = p i ∨ y i = q i) →
      ∑ v ∈ univ.image y, w v = ∑ i, w (y i) := fun y hy =>
    sum_image fun i _ j _ h => choice_inj y hy h
  have choice_disj : ∀ y : Fin 3 → V, (∀ i, y i = p i ∨ y i = q i) → Disjoint I (univ.image y) := by
    intro y hy
    rw [disjoint_right]
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    rcases hy i with h | h <;> rw [h]
    · exact hpI i
    · exact hqI i
  have hJK : ∑ i, w (x i) + ∑ i, w (x' i) = 1 - sI := by
    rw [← sum_add_distrib]; simp only [hxw]; linarith
  have hK0 : 0 ≤ ∑ i, w (x' i) := sum_nonneg fun i _ => hw _
  rcases le_or_gt (1 / 2) (∑ i, w (x' i)) with hK | hK
  · -- the other endpoints form an independent set of weight `≥ 1/2`
    have h0 := beta_le_zero_of_indep G hw (choice_indep x' hx'_mem) (s := 1 / 2) (by norm_num)
      (by rw [choice_sum x' hx'_mem]; exact hK)
    have : 0 ≤ (1 / 2 - sI) * (sI / 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  · -- fill `I` with the cheaper endpoints
    have h := beta_le_fill G hw (choice_disj x hx_mem) hI (choice_indep x hx_mem) (M := sI / 2)
      (s := 1 / 2) hI2 (by rw [choice_sum x hx_mem]; linarith) (by
        intro v hv
        obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        exact hxc i)
    exact h

end E128

#print axioms E128.beta_le_zero_of_indep
#print axioms E128.beta_le_fill
#print axioms E128.beta_le_star
