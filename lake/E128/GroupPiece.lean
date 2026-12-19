import E128.HalfCost

/-!
# T4. Lemma G (note 167, group piece)

Let `w ≥ 0`, `S, U ⊆ V` disjoint, `U` independent, `F ⊆ S`, `0 ≤ τ ≤ 1`, a mass `m`
(`m = s/2` in note 167) and `ρ = m − w(S)` with `ρ ≥ 0` and `τ·w(U) ≥ ρ`.
The half `y = w|_S + (ρ/w(U))·w|_U` (with `ρ/0 = 0`) is feasible of mass `m`, and
  `e(y) ≤ e_w(S) + ρ·w(F ∩ N(U)) + τ·Σ_{x ∈ S∖F} w_x·w(N(x) ∩ U)`,
where `e_w(S) = e(w|_S) = Σ_{ab ∈ E, a,b ∈ S} w_a w_b`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The group-piece half `w|_S + (ρ/w(U))·w|_U`. -/
noncomputable def groupHalf (w : V → ℝ) (S U : Finset V) (ρ : ℝ) : V → ℝ :=
  restrictW w S + (ρ / ∑ u ∈ U, w u) • restrictW w U

/-- The filling ratio `r = ρ/w(U)` satisfies `0 ≤ r ≤ τ` and `r·w(U) = ρ`. -/
theorem ratio_props {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (U : Finset V) {τ ρ : ℝ} (hτ0 : 0 ≤ τ)
    (hρ0 : 0 ≤ ρ) (hτU : ρ ≤ τ * ∑ v ∈ U, w v) :
    0 ≤ ρ / (∑ u ∈ U, w u) ∧ ρ / (∑ u ∈ U, w u) ≤ τ ∧ ρ / (∑ u ∈ U, w u) * ∑ u ∈ U, w u = ρ := by
  have hWU : 0 ≤ ∑ u ∈ U, w u := sum_nonneg fun v _ => hw v
  rcases hWU.eq_or_lt with h | h
  · rw [← h] at hτU ⊢
    have : ρ = 0 := by linarith
    simp [this, hτ0]
  · refine ⟨div_nonneg hρ0 h.le, (div_le_iff₀ h).2 hτU, ?_⟩
    field_simp

/-- **T4, feasibility.** The group-piece half is a feasible half of mass `m`. -/
theorem groupHalf_feasible {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S U : Finset V}
    (hSU : Disjoint S U) {τ m ρ : ℝ} (hρ : ρ = m - ∑ v ∈ S, w v) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hτU : ρ ≤ τ * ∑ v ∈ U, w v) : Feasible w m (groupHalf w S U ρ) := by
  obtain ⟨hr0, hrτ, hrW⟩ := ratio_props hw U hτ0 hρ0 hτU
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · simp only [groupHalf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrictW]
    split_ifs <;> first
      | positivity
      | linarith [hw v, mul_nonneg hr0 (hw v)]
  · simp only [groupHalf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrictW]
    by_cases hS : v ∈ S
    · have hU : v ∉ U := Finset.disjoint_left.1 hSU hS
      simp [hS, hU]
    · by_cases hU : v ∈ U
      · simp only [hS, hU, ↓reduceIte, zero_add]
        exact mul_le_of_le_one_left (hw v) (hrτ.trans hτ1)
      · simp [hS, hU, hw v]
  · simp only [groupHalf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_restrictW, univ_inter, hrW]
    rw [hρ]; ring

/-- **T4, cost bound (Lemma G of note 167).** -/
theorem groupHalf_cost {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S U F : Finset V}
    (hU : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) (hFS : F ⊆ S) {τ ρ : ℝ} (hτ0 : 0 ≤ τ)
    (hρ0 : 0 ≤ ρ) (hτU : ρ ≤ τ * ∑ v ∈ U, w v) :
    cost G (groupHalf w S U ρ) ≤ cost G (restrictW w S)
      + ρ * ∑ x ∈ F.filter (fun x => ∃ u ∈ U, G.Adj x u), w x
      + τ * ∑ x ∈ S \ F, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u := by
  obtain ⟨hr0, hrτ, hrW⟩ := ratio_props hw U hτ0 hρ0 hτU
  set r := ρ / (∑ u ∈ U, w u) with hr
  have hb0 : cost G (restrictW w U) = 0 := by
    rw [cost, bil_eq_zero_of_indep G U hU (fun v hv => by simp [restrictW, hv])
      (fun v hv => by simp [restrictW, hv])]
    simp
  -- `B(w|_S, w|_U) = Σ_{x ∈ S} w_x · w(N(x) ∩ U)`
  have hbil : bil G (restrictW w S) (restrictW w U) =
      ∑ x ∈ S, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u := by
    rw [bil_eq_sum_nbr]
    simp only [sum_restrictW]
    exact sum_restrictW_mul w _ S
  have hWx0 : ∀ x, 0 ≤ ∑ u ∈ G.neighborFinset x ∩ U, w u := fun x => sum_nonneg fun v _ => hw v
  -- the part on `F`
  have hF : r * ∑ x ∈ F, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u ≤
      ρ * ∑ x ∈ F.filter (fun x => ∃ u ∈ U, G.Adj x u), w x := by
    rw [mul_sum, mul_sum, sum_filter]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hx
    · have hle : ∑ u ∈ G.neighborFinset x ∩ U, w u ≤ ∑ u ∈ U, w u :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun v _ _ => hw v
      have : r * ∑ u ∈ G.neighborFinset x ∩ U, w u ≤ ρ := by
        rw [← hrW]; exact mul_le_mul_of_nonneg_left hle hr0
      nlinarith [hw x]
    · have : ∑ u ∈ G.neighborFinset x ∩ U, w u = 0 := by
        refine sum_eq_zero fun v hv => ?_
        rw [mem_inter, SimpleGraph.mem_neighborFinset] at hv
        exact absurd ⟨v, hv.2, hv.1⟩ hx
      rw [this]; simp
  -- the part on `S ∖ F`
  have hSF : r * ∑ x ∈ S \ F, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u ≤
      τ * ∑ x ∈ S \ F, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u :=
    mul_le_mul_of_nonneg_right hrτ (sum_nonneg fun x _ => mul_nonneg (hw x) (hWx0 x))
  have hsplit := sum_sdiff (f := fun x => w x * ∑ u ∈ G.neighborFinset x ∩ U, w u) hFS
  rw [groupHalf, cost_add_smul, hb0, hbil, ← hsplit]
  nlinarith

/-- **T4 (Lemma G of note 167), combined form.** -/
theorem lemmaG {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S U F : Finset V} (hSU : Disjoint S U)
    (hU : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) (hFS : F ⊆ S) {τ m ρ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hρ : ρ = m - ∑ v ∈ S, w v) (hρ0 : 0 ≤ ρ) (hτU : ρ ≤ τ * ∑ v ∈ U, w v) :
    Feasible w m (groupHalf w S U ρ) ∧
    cost G (groupHalf w S U ρ) ≤ cost G (restrictW w S)
      + ρ * ∑ x ∈ F.filter (fun x => ∃ u ∈ U, G.Adj x u), w x
      + τ * ∑ x ∈ S \ F, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u :=
  ⟨groupHalf_feasible hw hSU hρ hτ0 hτ1 hρ0 hτU, groupHalf_cost G hw hU hFS hτ0 hρ0 hτU⟩

/-- **T4, β-form:** `β(G,w,m) ≤ e_w(S) + ρ·w(F ∩ N(U)) + τ·Σ_{x∈S∖F} w_x·w(N(x) ∩ U)`. -/
theorem beta_le_lemmaG {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S U F : Finset V} (hSU : Disjoint S U)
    (hU : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) (hFS : F ⊆ S) {τ m ρ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hρ : ρ = m - ∑ v ∈ S, w v) (hρ0 : 0 ≤ ρ) (hτU : ρ ≤ τ * ∑ v ∈ U, w v) :
    beta G w m ≤ cost G (restrictW w S)
      + ρ * ∑ x ∈ F.filter (fun x => ∃ u ∈ U, G.Adj x u), w x
      + τ * ∑ x ∈ S \ F, w x * ∑ u ∈ G.neighborFinset x ∩ U, w u := by
  obtain ⟨hf, hc⟩ := lemmaG G hw hSU hU hFS hτ0 hτ1 hρ hρ0 hτU
  exact (beta_le_cost G hf).trans hc

/-- `e_w(S)` is the sum of `w_a w_b` over the edges inside `S` (convenient form). -/
theorem cost_restrictW (w : V → ℝ) (S : Finset V) :
    cost G (restrictW w S) =
      (1 / 2) * ∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then w a * w b else 0 := by
  rw [cost_eq_half_sum]
  congr 1
  rw [← sum_filter_of_ne (p := fun a => a ∈ S), filter_mem_eq_inter, univ_inter]
  · refine sum_congr rfl fun a ha => ?_
    rw [← sum_filter_of_ne (p := fun b => b ∈ S), filter_mem_eq_inter, univ_inter]
    · refine sum_congr rfl fun b hb => ?_
      simp [restrictW, ha, hb]
    · intro b _ hne; by_contra hb; simp [restrictW, hb] at hne
  · intro a _ hne; by_contra ha
    apply hne; refine sum_eq_zero fun b _ => ?_; simp [restrictW, ha]

end E128

#print axioms E128.groupHalf_feasible
#print axioms E128.groupHalf_cost
#print axioms E128.lemmaG
#print axioms E128.beta_le_lemmaG
#print axioms E128.cost_restrictW
