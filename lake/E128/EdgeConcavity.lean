import E128.HalfCost

/-!
# T1 (edge concavity) and T2 (a minimiser with at most one fractional coordinate)

T1. If `y` is feasible, `u ~ v`, `0 < y_u < w_u` and `0 < y_v < w_v`, then arbitrarily close to `y`
there is a feasible `y'` with `e(y') < e(y)`. Hence `y` is neither a local nor a global minimiser.
Proof: along `y + t(e_u - e_v)` the cost is `e(y) + t L - t²`.

T2. If `w ≥ 0` and `0 ≤ s ≤ Σw`, some global minimiser has at most one coordinate with
`0 < y_v < w_v`. Proof: take a minimiser; while two fractional coordinates `a ≠ b` exist they are
non-adjacent (T1), so along `y + t(e_a - e_b)` the cost is affine in `t`; push in the non-increasing
direction until `a` or `b` hits a bound. The fractional set strictly shrinks; induct on its size.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **T1, local form.** Two adjacent fractional coordinates: for every `ε > 0` there is a feasible
`y'` within sup-distance `ε` of `y` with strictly smaller edge cost. -/
theorem exists_nearby_lower_of_adj_fractional {w : V → ℝ} {s : ℝ} {y : V → ℝ}
    (hy : Feasible w s y) {u v : V} (huv : G.Adj u v) (hu0 : 0 < y u) (huw : y u < w u)
    (hv0 : 0 < y v) (hvw : y v < w v) {ε : ℝ} (hε : 0 < ε) :
    ∃ y', Feasible w s y' ∧ (∀ x, |y' x - y x| < ε) ∧ cost G y' < cost G y := by
  have hne : u ≠ v := G.ne_of_adj huv
  obtain ⟨δ, hδ0, h1, h2, h3, h4, h5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < y u ∧ δ < w u - y u ∧ δ < y v ∧
      δ < w v - y v ∧ δ < ε := by
    have hm : 0 < min (min (min (y u) (w u - y u)) (min (y v) (w v - y v))) ε := by
      simp only [lt_min_iff]; exact ⟨⟨⟨hu0, by linarith⟩, hv0, by linarith⟩, hε⟩
    have := half_lt_self hm
    simp only [lt_min_iff] at this
    exact ⟨_, half_pos hm, this.1.1.1, this.1.1.2, this.1.2.1, this.1.2.2, this.2⟩
  obtain ⟨t, ht, htL⟩ : ∃ t : ℝ, |t| = δ ∧ t * bil G y (dvec u v) ≤ 0 := by
    rcases le_or_gt 0 (bil G y (dvec u v)) with hL | hL
    · exact ⟨-δ, by rw [abs_neg, abs_of_pos hδ0], by nlinarith⟩
    · exact ⟨δ, abs_of_pos hδ0, by nlinarith⟩
  have htb := abs_le.1 ht.le
  refine ⟨y + t • dvec u v,
    feasible_move hy hne (by linarith) (by linarith) (by linarith) (by linarith), ?_, ?_⟩
  · intro x
    show |y x + t * dvec u v x - y x| < ε
    rw [show y x + t * dvec u v x - y x = t * dvec u v x by ring, abs_mul]
    calc |t| * |dvec u v x| ≤ |t| * 1 := mul_le_mul_of_nonneg_left (abs_dvec_le u v x) (abs_nonneg t)
      _ < ε := by rw [ht]; linarith
  · have hA : adj G u v = 1 := by simp [adj, huv]
    rw [cost_move, hA]
    have : 0 < t ^ 2 := by rw [← sq_abs, ht]; positivity
    linarith

/-- **T1, global form.** Some feasible half has strictly smaller cost. -/
theorem exists_lower_of_adj_fractional {w : V → ℝ} {s : ℝ} {y : V → ℝ}
    (hy : Feasible w s y) {u v : V} (huv : G.Adj u v) (hu0 : 0 < y u) (huw : y u < w u)
    (hv0 : 0 < y v) (hvw : y v < w v) : ∃ y', Feasible w s y' ∧ cost G y' < cost G y := by
  obtain ⟨y', hy', -, hlt⟩ :=
    exists_nearby_lower_of_adj_fractional G hy huv hu0 huw hv0 hvw one_pos
  exact ⟨y', hy', hlt⟩

/-- **T1.** Such a `y` is not a global minimiser. -/
theorem not_isMinOn_of_adj_fractional {w : V → ℝ} {s : ℝ} {y : V → ℝ}
    (hy : Feasible w s y) {u v : V} (huv : G.Adj u v) (hu0 : 0 < y u) (huw : y u < w u)
    (hv0 : 0 < y v) (hvw : y v < w v) : ¬ IsMinOn (cost G) (feasSet w s) y := by
  intro hmin
  obtain ⟨y', hy', hlt⟩ := exists_lower_of_adj_fractional G hy huv hu0 huw hv0 hvw
  exact absurd (isMinOn_iff.1 hmin y' hy') (not_le.2 hlt)

/-- **T1.** Such a `y` is not even a local minimiser (on the feasible set, product topology). -/
theorem not_isLocalMinOn_of_adj_fractional {w : V → ℝ} {s : ℝ} {y : V → ℝ}
    (hy : Feasible w s y) {u v : V} (huv : G.Adj u v) (hu0 : 0 < y u) (huw : y u < w u)
    (hv0 : 0 < y v) (hvw : y v < w v) : ¬ IsLocalMinOn (cost G) (feasSet w s) y := by
  intro hloc
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ε, hε, hball⟩ := hloc
  obtain ⟨y', hy', hclose, hlt⟩ :=
    exists_nearby_lower_of_adj_fractional G hy huv hu0 huw hv0 hvw hε
  have hd : dist y' y < ε := (dist_pi_lt_iff hε).2 fun x => by rw [Real.dist_eq]; exact hclose x
  exact absurd (hball hd hy') (not_le.2 hlt)

/-- One push step: two non-adjacent fractional coordinates with `B(y, e_a - e_b) ≤ 0`. -/
theorem exists_push {w : V → ℝ} {s : ℝ} {y : V → ℝ} (hy : Feasible w s y) {a b : V}
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (ha : a ∈ fracSet w y) (hb : b ∈ fracSet w y)
    (hL : bil G y (dvec a b) ≤ 0) :
    ∃ y', Feasible w s y' ∧ cost G y' ≤ cost G y ∧ fracSet w y' ⊂ fracSet w y := by
  have ha' := ha
  have hb' := hb
  simp only [fracSet, mem_filter, mem_univ, true_and] at ha' hb'
  obtain ⟨t, ht⟩ : ∃ t, t = min (w a - y a) (y b) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ lt_min (by linarith [ha'.2]) hb'.1
  have hta : t ≤ w a - y a := ht ▸ min_le_left _ _
  have htb : t ≤ y b := ht ▸ min_le_right _ _
  have hfa : (y + t • dvec a b) a = y a + t := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dvec_left hab]; ring
  have hfb : (y + t • dvec a b) b = y b - t := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dvec_right hab]; ring
  have hfo : ∀ x, x ≠ a → x ≠ b → (y + t • dvec a b) x = y x := fun x h1 h2 => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dvec_other h1 h2]; ring
  refine ⟨y + t • dvec a b, feasible_move hy hab (by linarith) (by linarith) (by linarith)
    (by linarith [hy.le_w b]), ?_, ?_⟩
  · have hA : adj G a b = 0 := by simp [adj, hnadj]
    rw [cost_move, hA]; nlinarith
  · have hsub : fracSet w (y + t • dvec a b) ⊆ fracSet w y := by
      intro x hx
      by_cases h1 : x = a
      · rw [h1]; exact ha
      by_cases h2 : x = b
      · rw [h2]; exact hb
      simp only [fracSet, mem_filter, mem_univ, true_and] at hx ⊢
      rwa [hfo x h1 h2] at hx
    rw [ssubset_iff_of_subset hsub]
    rcases min_choice (w a - y a) (y b) with h | h
    · refine ⟨a, ha, ?_⟩
      simp only [fracSet, mem_filter, mem_univ, true_and, hfa, not_and, not_lt]
      intro _; linarith
    · refine ⟨b, hb, ?_⟩
      simp only [fracSet, mem_filter, mem_univ, true_and, hfb, not_and, not_lt]
      intro h'; linarith

/-- **T2 (Finset form).** A global minimiser whose fractional set has at most one element. -/
theorem exists_isMinOn_fracSet_card_le_one {w : V → ℝ} {s : ℝ} (hw : ∀ v, 0 ≤ w v)
    (hs0 : 0 ≤ s) (hsw : s ≤ ∑ v, w v) :
    ∃ y ∈ feasSet w s, IsMinOn (cost G) (feasSet w s) y ∧ (fracSet w y).card ≤ 1 := by
  obtain ⟨y0, hy0, hmin0⟩ := exists_isMinOn G hw hs0 hsw
  suffices H : ∀ n, ∀ y, (fracSet w y).card = n → y ∈ feasSet w s →
      IsMinOn (cost G) (feasSet w s) y →
      ∃ y ∈ feasSet w s, IsMinOn (cost G) (feasSet w s) y ∧ (fracSet w y).card ≤ 1 from
    H _ y0 rfl hy0 hmin0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hn hy hmin
    by_cases h1 : (fracSet w y).card ≤ 1
    · exact ⟨y, hy, hmin, h1⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h1)
    have hfa := ha
    have hfb := hb
    simp only [fracSet, mem_filter, mem_univ, true_and] at hfa hfb
    have hnadj : ¬ G.Adj a b := fun hadj =>
      not_isMinOn_of_adj_fractional G hy hadj hfa.1 hfa.2 hfb.1 hfb.2 hmin
    have key : ∃ y', Feasible w s y' ∧ cost G y' ≤ cost G y ∧ fracSet w y' ⊂ fracSet w y := by
      rcases le_total (bil G y (dvec a b)) 0 with hL | hL
      · exact exists_push G hy hab hnadj ha hb hL
      · refine exists_push G hy hab.symm (fun h => hnadj h.symm) hb ha ?_
        rw [bil_dvec_right] at hL ⊢; linarith
    obtain ⟨y', hy', hle, hsub⟩ := key
    have hmin' : IsMinOn (cost G) (feasSet w s) y' :=
      isMinOn_iff.2 fun x hx => hle.trans (isMinOn_iff.1 hmin x hx)
    exact ih _ (hn ▸ card_lt_card hsub) y' rfl hy' hmin'

/-- **T2.** If `w ≥ 0` and `0 ≤ s ≤ Σw`, there is a global minimiser `y` of the edge cost over the
feasible halves of mass `s` with at most one coordinate satisfying `0 < y_v < w_v`. -/
theorem exists_minimizer_at_most_one_fractional {w : V → ℝ} {s : ℝ} (hw : ∀ v, 0 ≤ w v)
    (hs0 : 0 ≤ s) (hsw : s ≤ ∑ v, w v) :
    ∃ y, Feasible w s y ∧ (∀ x, Feasible w s x → cost G y ≤ cost G x) ∧
      ∀ a b, (0 < y a ∧ y a < w a) → (0 < y b ∧ y b < w b) → a = b := by
  obtain ⟨y, hy, hmin, hcard⟩ := exists_isMinOn_fracSet_card_le_one G hw hs0 hsw
  refine ⟨y, hy, fun x hx => isMinOn_iff.1 hmin x hx, fun a b ha hb => ?_⟩
  exact Finset.card_le_one.1 hcard a (by simp [fracSet, ha]) b (by simp [fracSet, hb])

/-- Consequently `β(G,w,s)` is attained by such a half. -/
theorem beta_eq_cost_one_fractional {w : V → ℝ} {s : ℝ} (hw : ∀ v, 0 ≤ w v)
    (hs0 : 0 ≤ s) (hsw : s ≤ ∑ v, w v) :
    ∃ y, Feasible w s y ∧ beta G w s = cost G y ∧
      ∀ a b, (0 < y a ∧ y a < w a) → (0 < y b ∧ y b < w b) → a = b := by
  obtain ⟨y, hy, hmin, hone⟩ := exists_minimizer_at_most_one_fractional G hw hs0 hsw
  exact ⟨y, hy, beta_eq_of_isMinOn G hy (isMinOn_iff.2 hmin), hone⟩

end E128

#print axioms E128.exists_nearby_lower_of_adj_fractional
#print axioms E128.exists_lower_of_adj_fractional
#print axioms E128.not_isMinOn_of_adj_fractional
#print axioms E128.not_isLocalMinOn_of_adj_fractional
#print axioms E128.exists_minimizer_at_most_one_fractional
#print axioms E128.beta_eq_cost_one_fractional
