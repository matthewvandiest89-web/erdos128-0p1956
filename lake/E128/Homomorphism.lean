import E128.HalfCost

/-!
# Phase 3, P1: homomorphism monotonicity of β

Let `f : V → W` map a graph `G` on `V` into a graph `K` on `W` such that adjacent vertices of
positive weight go to adjacent vertices, let `w ≥ 0` on `V`, and let `f_* w` be the pushforward
`(f_* w)(x) = Σ_{f v = x} w_v`. Then for every mass `s`

  `β(G, w, s) ≤ β(K, f_* w, s)`                                  (`beta_le_beta_of_hom`).

Proof. For a feasible `z` of `(K, f_* w)` put `y_v = w_v · z_{f v} / (f_* w)_{f v}` (`= 0` when the
denominator is `0`). Then `y` is feasible for `(G, w)` and `f_* y = z` (`feasible_liftHalf`,
`push_liftHalf`). For every `y ≥ 0` whose support is mapped homomorphically,
`e_G(y) ≤ e_K(f_* y)` (`cost_le_cost_push`): each edge `uv` of `G` goes to an edge of `K`, and
`Σ_u Σ_v [f u ~ f v] y_u y_v = Σ_x Σ_x' [x ~ x'] (f_* y)_x (f_* y)_x'`.
If `(K, f_* w)` has no feasible
half then neither has `(G, w)` (`feasible_push`), and both infima are `sInf ∅ = 0`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The pushforward `(f_* y)(x) = Σ_{v : f v = x} y_v`. -/
noncomputable def push (f : V → W) (y : V → ℝ) : W → ℝ :=
  fun x => ∑ v ∈ univ.filter (fun v => f v = x), y v

theorem push_apply (f : V → W) (y : V → ℝ) (x : W) :
    push f y x = ∑ v ∈ univ.filter (fun v => f v = x), y v := rfl

/-- `Σ_v h(f v) y_v = Σ_x h(x) (f_* y)_x`. -/
theorem sum_comp_mul_push (f : V → W) (h : W → ℝ) (y : V → ℝ) :
    ∑ v, h (f v) * y v = ∑ x, h x * push f y x := by
  simp only [push_apply, mul_sum]
  rw [← Finset.sum_fiberwise univ f (fun v => h (f v) * y v)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v hv => ?_
  rw [(mem_filter.1 hv).2]

theorem sum_push (f : V → W) (y : V → ℝ) : ∑ x, push f y x = ∑ v, y v := by
  simpa using (sum_comp_mul_push f (fun _ => 1) y).symm

theorem push_nonneg (f : V → W) {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) (x : W) : 0 ≤ push f y x :=
  sum_nonneg fun v _ => hy v

theorem push_mono (f : V → W) {y y' : V → ℝ} (h : ∀ v, y v ≤ y' v) (x : W) :
    push f y x ≤ push f y' x :=
  sum_le_sum fun v _ => h v

/-- A feasible half of `(G, w)` pushes forward to a feasible half of `(K, f_* w)`. -/
theorem feasible_push (f : V → W) {w : V → ℝ} {s : ℝ} {y : V → ℝ} (hy : Feasible w s y) :
    Feasible (push f w) s (push f y) where
  nonneg := push_nonneg f hy.nonneg
  le_w := push_mono f hy.le_w
  sum_eq := by rw [sum_push, hy.sum_eq]

/-- **Cost comparison.** If `y ≥ 0` and every edge `uv` of `G` with `y_u ≠ 0 ≠ y_v` is mapped to an
edge of `K`, then `e_G(y) ≤ e_K(f_* y)`. -/
theorem cost_le_cost_push (G : SimpleGraph V) [DecidableRel G.Adj] (K : SimpleGraph W)
    [DecidableRel K.Adj] (f : V → W) {y : V → ℝ} (hy : ∀ v, 0 ≤ y v)
    (hf : ∀ u v, G.Adj u v → y u ≠ 0 → y v ≠ 0 → K.Adj (f u) (f v)) :
    cost G y ≤ cost K (push f y) := by
  have key : bil G y y ≤ ∑ u, ∑ v, adj K (f u) (f v) * y u * y v := by
    unfold bil
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases hu : y u = 0
    · simp [hu]
    by_cases hv : y v = 0
    · simp [hv]
    have hle : adj G u v ≤ adj K (f u) (f v) := by
      by_cases h : G.Adj u v
      · simp [adj, h, hf u v h hu hv]
      · simp only [adj, h, ↓reduceIte]; exact adj_nonneg K _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hy u)) (hy v)
  have h1 : ∀ u, ∑ v, adj K (f u) (f v) * y u * y v =
      (∑ x', adj K (f u) x' * push f y x') * y u := by
    intro u
    rw [← sum_comp_mul_push f (fun x' => adj K (f u) x') y, sum_mul]
    exact sum_congr rfl fun v _ => by ring
  have heq : ∑ u, ∑ v, adj K (f u) (f v) * y u * y v = bil K (push f y) (push f y) := by
    simp_rw [h1]
    rw [sum_comp_mul_push f (fun x => ∑ x', adj K x x' * push f y x') y]
    unfold bil
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x' _ => by ring
  unfold cost
  rw [← heq]
  linarith

/-- The lifted half `y_v = w_v · z_{f v} / (f_* w)_{f v}` (Lean's `t / 0 = 0` gives `y_v = 0` when
the denominator vanishes). -/
noncomputable def liftHalf (f : V → W) (w : V → ℝ) (z : W → ℝ) : V → ℝ :=
  fun v => w v * (z (f v) / push f w (f v))

/-- The lift pushes forward to `z`. -/
theorem push_liftHalf (f : V → W) {w : V → ℝ} {z : W → ℝ} (hz0 : ∀ x, 0 ≤ z x)
    (hzw : ∀ x, z x ≤ push f w x) : push f (liftHalf f w z) = z := by
  funext x
  rw [push_apply]
  have h : ∀ v ∈ univ.filter (fun v => f v = x),
      liftHalf f w z v = w v * (z x / push f w x) := by
    intro v hv; simp only [liftHalf, (mem_filter.1 hv).2]
  rw [sum_congr rfl h, ← sum_mul, ← push_apply]
  rcases eq_or_ne (push f w x) 0 with h0 | h0
  · have : z x = 0 := le_antisymm (h0 ▸ hzw x) (hz0 x)
    rw [h0, this]; simp
  · field_simp

/-- The lift of a feasible half of `(K, f_* w)` is a feasible half of `(G, w)`. -/
theorem feasible_liftHalf (f : V → W) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {s : ℝ} {z : W → ℝ}
    (hz : Feasible (push f w) s z) : Feasible w s (liftHalf f w z) where
  nonneg v := mul_nonneg (hw v) (div_nonneg (hz.nonneg _) (push_nonneg f hw _))
  le_w v := by
    unfold liftHalf
    apply mul_le_of_le_one_right (hw v)
    rcases eq_or_lt_of_le (push_nonneg f hw (f v)) with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).2 (hz.le_w _)
  sum_eq := by rw [← sum_push f, push_liftHalf f hz.nonneg hz.le_w, hz.sum_eq]

/-- **P1 (homomorphism monotonicity), support form.** Let `w ≥ 0` and let `f : V → W` send every
edge `uv` of `G` with `w_u, w_v > 0` to an edge of `K` (a homomorphism `G[supp w] → K`). Then for
every mass `s`, `β(G, w, s) ≤ β(K, f_* w, s)`. -/
theorem beta_le_beta_of_hom (G : SimpleGraph V) [DecidableRel G.Adj] (K : SimpleGraph W)
    [DecidableRel K.Adj] (f : V → W) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hf : ∀ u v, 0 < w u → 0 < w v → G.Adj u v → K.Adj (f u) (f v)) (s : ℝ) :
    beta G w s ≤ beta K (push f w) s := by
  by_cases hne : (feasSet (push f w) s).Nonempty
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hy := feasible_liftHalf f hw hz
    have hpos : ∀ v, liftHalf f w z v ≠ 0 → 0 < w v := fun v hv =>
      lt_of_lt_of_le (lt_of_le_of_ne (hy.nonneg v) (Ne.symm hv)) (hy.le_w v)
    calc beta G w s ≤ cost G (liftHalf f w z) := beta_le_cost G hy
      _ ≤ cost K (push f (liftHalf f w z)) :=
          cost_le_cost_push G K f hy.nonneg fun u v h hu hv => hf u v (hpos u hu) (hpos v hv) h
      _ = cost K z := by rw [push_liftHalf f hz.nonneg hz.le_w]
  · have hK : feasSet (push f w) s = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hG : feasSet w s = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 fun ⟨y, hy⟩ => hne ⟨_, feasible_push f hy⟩
    simp only [beta, hK, hG, Set.image_empty, Real.sInf_empty, le_refl]

/-- **P1 (homomorphism monotonicity).** If `f` is a graph homomorphism `G → K` (adjacent vertices go
to adjacent vertices) and `w ≥ 0`, then `β(G, w, s) ≤ β(K, f_* w, s)` for every `s`. -/
theorem beta_le_beta_of_isHom (G : SimpleGraph V) [DecidableRel G.Adj] (K : SimpleGraph W)
    [DecidableRel K.Adj] (f : V → W) (hf : ∀ u v, G.Adj u v → K.Adj (f u) (f v)) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (s : ℝ) : beta G w s ≤ beta K (push f w) s :=
  beta_le_beta_of_hom G K f hw (fun u v _ _ h => hf u v h) s

/-- The same for a Mathlib graph homomorphism `φ : G →g K`. -/
theorem beta_le_beta_hom {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph W}
    [DecidableRel K.Adj] (φ : G →g K) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (s : ℝ) :
    beta G w s ≤ beta K (push φ w) s :=
  beta_le_beta_of_isHom G K φ (fun _ _ h => φ.map_rel h) hw s

end E128

#print axioms E128.cost_le_cost_push
#print axioms E128.feasible_liftHalf
#print axioms E128.push_liftHalf
#print axioms E128.beta_le_beta_of_hom
#print axioms E128.beta_le_beta_of_isHom
#print axioms E128.beta_le_beta_hom
