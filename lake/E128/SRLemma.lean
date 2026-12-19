import E128.AvgDegree

/-!
# Phase 10: the strengthened cut rows of note 218b — the lemmas

Setting: a finite triangle-free graph `G`, a probability weighting `w`, and `β(G, w, 1/2) > 1/50`
(the hypothesis of the contradiction argument). For a set `S` of mass `s ≥ 1/2` (the heavy side)
put `t = s − 1/2`, `T = Sᶜ`, `D = avgDeg G w`, `P(U) = score G w U = D·w(U) − 2e(U)`.

* `removal` — the removal lemma (referee report 218b §1.1): a probability weighting `W` of a
  triangle-free graph with mean degree `p ≥ 4/25` has, for `0 ≤ q ≤ 3/20`, a part `y ≤ W` of mass
  `1 − q` with `e(y) ≤ (1 − 2q)·e(W)`.
* `heavy_cost`, `heavy_score`, `light_score` — Lemma 1 of note 218b:
  `P(S) ≤ base(t) − G2(t)` and `P(T) ≤ base(t) − G3(t)`.
* `two_class` — two disjoint independent sets of total mass `≥ 1/2` force `D > 1/5`.
* `indep_corr` — Lemma 2 of note 218b: if `D ≤ 1/5` and `S ⊆ N(x₁) ∪ N(x₂) ∪ N(x₃)`, both sides get
  the gain `G2`.

Here `base(t; d) = d·s − (4/25)·s²`, `G2 = (4/25)s²·R₁(t)`, `G3 = (4/25)s·t·R₁(t)` with
`R₁(t) = t²/(1/4 − t²)` for `t ≤ 3/34` and `9/280` beyond (note 218b §1). The arithmetic is done
in separate lemmas over plain real numbers (`alg_*`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.SR

/-! ## The gain functions -/

noncomputable def Rm1 (t : ℝ) : ℝ := if t ≤ 3 / 34 then t ^ 2 / (1 / 4 - t ^ 2) else 9 / 280

noncomputable def baseF (d t : ℝ) : ℝ := d * (1 / 2 + t) - 4 / 25 * (1 / 2 + t) ^ 2

noncomputable def G2 (t : ℝ) : ℝ := 4 / 25 * (1 / 2 + t) ^ 2 * Rm1 t

noncomputable def G3 (t : ℝ) : ℝ := 4 / 25 * (1 / 2 + t) * t * Rm1 t

/-- `g(t) = base(t; d) − (c·G2 + (1 − c)·G3)`. -/
noncomputable def gB (d c t : ℝ) : ℝ := baseF d t - (c * G2 t + (1 - c) * G3 t)

/-- The bound function of note 218b in the signed imbalance `m = 2a − 1`. -/
noncomputable def gfun (d cP cN m : ℝ) : ℝ := if 0 ≤ m then gB d cP (m / 2) else gB d cN (-m / 2)

theorem Rm1_nonneg {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ Rm1 t := by
  unfold Rm1
  split_ifs with h
  · apply div_nonneg (sq_nonneg _); nlinarith
  · norm_num

/-- `R − 1 = q²/(1 − 2q)` with `q = min(t/s, 3/20)`, `s = 1/2 + t`. -/
theorem Rm1_eq {s : ℝ} (h0 : 1 / 2 ≤ s) :
    Rm1 (s - 1 / 2) = min ((s - 1 / 2) / s) (3 / 20) ^ 2 / (1 - 2 * min ((s - 1 / 2) / s) (3 / 20)) := by
  have hs : 0 < s := by linarith
  unfold Rm1
  split_ifs with h
  · have hq : (s - 1 / 2) / s ≤ 3 / 20 := by rw [div_le_iff₀ hs]; linarith
    rw [min_eq_left hq]
    have h2 : 0 < 1 - s := by linarith
    have h3 : (1 / 4 - (s - 1 / 2) ^ 2) = s * (1 - s) := by ring
    have h4 : 1 - 2 * ((s - 1 / 2) / s) = (1 - s) / s := by field_simp; ring
    have h5 : s ^ 2 * ((1 - s) / s) = s * (1 - s) := by
      rw [mul_div_assoc', div_eq_iff hs.ne']; ring
    rw [h3, h4, div_pow, div_div, h5]
  · have hq : 3 / 20 ≤ (s - 1 / 2) / s := by rw [le_div_iff₀ hs]; linarith
    rw [min_eq_right hq]
    norm_num

/-- `4·s·(1 − s)·(1 + R₁) ≤ 1`: the gain of Lemma 2 dominates `G2`. -/
theorem gain2_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 2) :
    4 * (1 / 2 + t) * (1 / 2 - t) * (1 + Rm1 t) ≤ 1 := by
  unfold Rm1
  split_ifs with h
  · have h2 : (0 : ℝ) < 1 / 4 - t ^ 2 := by nlinarith
    have h3 : 1 + t ^ 2 / (1 / 4 - t ^ 2) = (1 / 4) / (1 / 4 - t ^ 2) := by
      rw [eq_div_iff h2.ne', add_mul, div_mul_cancel₀ _ h2.ne']; ring
    rw [h3, mul_div_assoc', div_le_one h2]
    nlinarith
  · push Not at h
    nlinarith

/-! ## Arithmetic lemmas -/

theorem alg_uniform {s A : ℝ} (hs : 1 / 2 ≤ s) (h : 1 / 50 < (1 / (2 * s)) ^ 2 * A) :
    2 / 25 * s ^ 2 < A := by
  have hs0 : 0 < s := by linarith
  have e : (1 / (2 * s)) ^ 2 * A = A / (4 * s ^ 2) := by
    rw [div_pow, one_pow, mul_pow]; ring
  rw [e, lt_div_iff₀ (by positivity)] at h
  linarith

theorem alg_heavy {s A q cy : ℝ} (hs : 1 / 2 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 3 / 20)
    (hcy : cy ≤ (1 - 2 * q) * (A / s ^ 2)) (hh : 1 / 50 < (1 / (2 * (1 - q))) ^ 2 * cy) :
    4 / 25 * s ^ 2 * (1 + q ^ 2 / (1 - 2 * q)) < 2 * A := by
  have hs0 : 0 < s := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h12 : 0 < 1 - 2 * q := by linarith
  have hk : (1 / (2 * (1 - q))) ^ 2 = 1 / (4 * (1 - q) ^ 2) := by
    rw [div_pow, one_pow, mul_pow]; ring
  rw [hk] at hh
  have h2 : 1 / 50 < (1 - 2 * q) * (A / s ^ 2) / (4 * (1 - q) ^ 2) := by
    calc (1 : ℝ) / 50 < 1 / (4 * (1 - q) ^ 2) * cy := hh
      _ ≤ 1 / (4 * (1 - q) ^ 2) * ((1 - 2 * q) * (A / s ^ 2)) :=
          mul_le_mul_of_nonneg_left hcy (by positivity)
      _ = (1 - 2 * q) * (A / s ^ 2) / (4 * (1 - q) ^ 2) := by ring
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 : (1 - 2 * q) * (A / s ^ 2) = (1 - 2 * q) * A / s ^ 2 := by ring
  rw [h3, lt_div_iff₀ (by positivity)] at h2
  have e : 1 + q ^ 2 / (1 - 2 * q) = (1 - q) ^ 2 / (1 - 2 * q) := by
    rw [eq_div_iff h12.ne', add_mul, div_mul_cancel₀ _ h12.ne']; ring
  rw [e, mul_div_assoc', div_lt_iff₀ h12]
  nlinarith

theorem alg_light {s t A B C D R : ℝ} (hs : 1 / 2 ≤ s) (ht : t = s - 1 / 2) (hR : 0 ≤ R)
    (hA : 4 / 25 * s ^ 2 * (1 + R) < 2 * A) (hh : 1 / 50 < B + t / s * C + (t / s) ^ 2 * A)
    (hD : D = 2 * A + 2 * C + 2 * B) :
    D * (1 - s) - 2 * B ≤ D * s - 4 / 25 * s ^ 2 - 4 / 25 * s * t * R := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have e : s ^ 2 * (B + t / s * C + (t / s) ^ 2 * A) = s ^ 2 * B + t * s * C + t ^ 2 * A := by
    field_simp
  have hh2 : s ^ 2 / 50 < s ^ 2 * B + t * s * C + t ^ 2 * A := by
    have := mul_lt_mul_of_pos_left hh (by positivity : (0 : ℝ) < s ^ 2)
    rw [← e]; linarith
  have hC : C = D / 2 - A - B := by linarith
  rw [hC, ht] at hh2
  have htA : (s - 1 / 2) * (4 / 25 * s ^ 2 * (1 + R)) ≤ (s - 1 / 2) * (2 * A) :=
    mul_le_mul_of_nonneg_left hA.le (by linarith)
  have key : s * (D * (1 - s) - 2 * B) ≤ s * (D * s - 4 / 25 * s ^ 2 - 4 / 25 * s * t * R) := by
    rw [ht]; linarith
  exact le_of_mul_le_mul_left key hs0

theorem alg_scale {u t c b : ℝ} (hu : 0 < u) (hh : 1 / 50 < c + t / u * b + (t / u) ^ 2 * 0) :
    1 / 50 * u < u * c + t * b := by
  have h := mul_lt_mul_of_pos_left hh hu
  have e : u * (c + t / u * b + (t / u) ^ 2 * 0) = u * c + t * b := by
    have : u * (t / u) = t := mul_div_cancel₀ t hu.ne'
    linear_combination b * this
  linarith

theorem alg_scale_neg {u t c b : ℝ} (hu : 0 < u)
    (hh : 1 / 50 < c + -(t / u) * b + (-(t / u)) ^ 2 * 0) : 1 / 50 * u < u * c - t * b := by
  have h := mul_lt_mul_of_pos_left hh hu
  have e : u * (c + -(t / u) * b + (-(t / u)) ^ 2 * 0) = u * c - t * b := by
    have : u * (t / u) = t := mul_div_cancel₀ t hu.ne'
    linear_combination (-b) * this
  linarith

theorem alg_two {F0 F Gq H p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q = 1) (hF : 0 ≤ F)
    (hG : 0 ≤ Gq) (hH : 0 ≤ H) (h1 : 1 / 50 < F0) (h2 : 1 / 50 < 0 + p * F + p ^ 2 * H)
    (h3 : 1 / 50 < 0 + q * Gq + q ^ 2 * H) : 1 / 5 < 2 * (F0 + F + Gq + H) := by
  have h4 : 1 / 50 < p * q * (F + Gq + H) := by
    have e : q * (0 + p * F + p ^ 2 * H) + p * (0 + q * Gq + q ^ 2 * H) = p * q * (F + Gq + H) := by
      have : p * q * (p + q) = p * q := by rw [hpq, mul_one]
      linear_combination H * this
    have a1 := mul_lt_mul_of_pos_left h2 hq0
    have a2 := mul_lt_mul_of_pos_left h3 hp0
    nlinarith
  have hpq4 : p * q ≤ 1 / 4 := by nlinarith [sq_nonneg (p - q)]
  have h5 : 4 / 50 < F + Gq + H := by
    by_contra hc; push Not at hc
    have : p * q * (F + Gq + H) ≤ 1 / 4 * (4 / 50) :=
      mul_le_mul hpq4 hc (by linarith) (by norm_num)
    linarith
  linarith

theorem alg_indep {s t A B C D R u1 u2 u3 b1 b2 b3 c1 c2 c3 : ℝ} (hs : 1 / 2 ≤ s)
    (ht : t = s - 1 / 2) (hs34 : s < 3 / 4) (hR : 0 ≤ R) (hg : 4 * s * (1 - s) * (1 + R) ≤ 1)
    (hu : u1 + u2 + u3 = s) (hu1 : t < u1) (hu2 : t < u2) (hu3 : t < u3)
    (H1 : 1 / 50 * u1 < u1 * A - t * b1) (H2 : 1 / 50 * u2 < u2 * A - t * b2)
    (H3 : 1 / 50 * u3 < u3 * A - t * b3)
    (L1 : 1 / 50 * u1 < u1 * B + t * c1) (L2 : 1 / 50 * u2 < u2 * B + t * c2)
    (L3 : 1 / 50 * u3 < u3 * B + t * c3)
    (hb : b1 + b2 + b3 = 2 * A) (hc : c1 + c2 + c3 = C) (hD : D = 2 * A + 2 * C + 2 * B) :
    D * s - 2 * A ≤ D * s - 4 / 25 * s ^ 2 - 4 / 25 * s ^ 2 * R ∧
      D * (1 - s) - 2 * B ≤ D * s - 4 / 25 * s ^ 2 - 4 / 25 * s ^ 2 * R := by
  have h1s : 0 < 1 - s := by linarith
  have ht0 : 0 ≤ t := by linarith
  -- `s/50 < (1 − s)·A` and `s/50 < s·B + t·C`
  have hA : s / 50 < (1 - s) * A := by
    have : 1 / 50 * (u1 + u2 + u3) < (u1 + u2 + u3) * A - t * (b1 + b2 + b3) := by linarith
    rw [hu, hb] at this
    rw [ht] at this; linarith
  have hB : s / 50 < s * B + t * C := by
    have : 1 / 50 * (u1 + u2 + u3) < (u1 + u2 + u3) * B + t * (c1 + c2 + c3) := by linarith
    rw [hu, hc] at this; linarith
  have h2A : 4 / 25 * s ^ 2 * (1 + R) ≤ 2 * A := by
    have h6 : s * (4 * s * (1 - s) * (1 + R)) ≤ s * 1 := mul_le_mul_of_nonneg_left hg (by linarith)
    have : 4 / 25 * s ^ 2 * (1 + R) * (1 - s) ≤ 2 * A * (1 - s) := by linarith
    exact le_of_mul_le_mul_right this h1s
  constructor
  · linarith
  · have hC : C = D / 2 - A - B := by linarith
    rw [hC] at hB
    have hB2 : s / 25 - t * D + 2 * t * A < B := by
      have e : s * B + t * (D / 2 - A - B) = (s - t) * B + t * D / 2 - t * A := by ring
      rw [e, show s - t = 1 / 2 by rw [ht]; ring] at hB
      linarith
    have h4 : 4 * t * (s / 50) ≤ 4 * t * ((1 - s) * A) :=
      mul_le_mul_of_nonneg_left hA.le (by linarith)
    have h5 : (1 - s) * (s / 25 - t * D + 2 * t * A) < (1 - s) * B := mul_lt_mul_of_pos_left hB2 h1s
    have h6 : s * (4 * s * (1 - s) * (1 + R)) ≤ s * 1 := mul_le_mul_of_nonneg_left hg (by linarith)
    have hgoal : (D * (1 - s) - 2 * B) * (1 - s) ≤
        (D * s - 4 / 25 * s ^ 2 - 4 / 25 * s ^ 2 * R) * (1 - s) := by
      rw [ht] at h4 h5; linarith
    exact le_of_mul_le_mul_right hgoal h1s

/-! ## Graph facts -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem restrictW_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) (v : V) :
    0 ≤ restrictW w S v := by
  unfold restrictW; split_ifs <;> simp [hw v]

theorem restrictW_le {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) (v : V) :
    restrictW w S v ≤ w v := by
  unfold restrictW; split_ifs <;> simp [hw v]

theorem sum_restrictW_univ (w : V → ℝ) (S : Finset V) : ∑ v, restrictW w S v = ∑ v ∈ S, w v := by
  rw [sum_restrictW, univ_inter]

theorem sum_le_one {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (S : Finset V) :
    ∑ v ∈ S, w v ≤ 1 := by
  rw [← hw1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun v _ _ => hw v

theorem bil_self (y : V → ℝ) : bil G y y = 2 * cost G y := by unfold cost; ring

/-- `β > 1/50` makes every feasible half expensive. -/
theorem half_gt {w : V → ℝ} (hβ : 1 / 50 < beta G w (1 / 2)) {y : V → ℝ}
    (hy : Feasible w (1 / 2) y) : 1 / 50 < cost G y :=
  lt_of_lt_of_le hβ (beta_le_cost G hy)

/-- A scaled vector `k • x` with `0 ≤ x ≤ w`, `0 ≤ k ≤ 1`, `k·Σx = 1/2` is a feasible half. -/
theorem scaled_feasible {w x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hxw : ∀ v, x v ≤ w v) {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hsum : k * ∑ v, x v = 1 / 2) : Feasible w (1 / 2) (k • x) := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hk0 (hx0 v)
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc k * x v ≤ 1 * x v := mul_le_mul_of_nonneg_right hk1 (hx0 v)
      _ ≤ w v := by rw [one_mul]; exact hxw v
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact hsum

/-! ## The removal lemma -/

section Removal

variable (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

/-- The discriminant condition of the removal lemma. -/
theorem disc_nonneg {p q : ℝ} (hp : 4 / 25 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 3 / 20) :
    0 ≤ 2 * p ^ 2 * (1 - 2 * q) - (2 - 3 * p) * q ^ 2 := by
  have h1 : 2 * (4 / 25) ^ 2 * (1 - 2 * q) ≤ 2 * p ^ 2 * (1 - 2 * q) := by
    have : (4 / 25 : ℝ) ^ 2 ≤ p ^ 2 := by nlinarith
    nlinarith
  have h2 : (2 - 3 * p) * q ^ 2 ≤ (2 - 3 * (4 / 25)) * q ^ 2 := by nlinarith [sq_nonneg q]
  nlinarith

/-- `Φ(r) ≥ 0`: a failing root has `g < (r − p)²`. -/
theorem phi_nonneg {p q : ℝ} (hp : 4 / 25 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 3 / 20) (r : ℝ) :
    0 ≤ (1 - q) ^ 2 * ((r - p) ^ 2 - p / 2 + p * r) + (1 - 2 * q) * (1 - r) ^ 2 * p / 2 := by
  have hX : 0 < (1 - q) ^ 2 := pow_pos (by linarith) 2
  have hY : 0 < 1 - 2 * q := by linarith
  have ha : 0 < (1 - q) ^ 2 + p * (1 - 2 * q) / 2 := by nlinarith
  have key : 4 * ((1 - q) ^ 2 + p * (1 - 2 * q) / 2) *
      ((1 - q) ^ 2 * ((r - p) ^ 2 - p / 2 + p * r) + (1 - 2 * q) * (1 - r) ^ 2 * p / 2) =
      (2 * ((1 - q) ^ 2 + p * (1 - 2 * q) / 2) * r - (p * (1 - q) ^ 2 + p * (1 - 2 * q))) ^ 2 +
        p * (1 - q) ^ 2 * (2 * p ^ 2 * (1 - 2 * q) - (2 - 3 * p) * q ^ 2) := by ring
  have hd := disc_nonneg hp hq0 hq1
  have hp0 : 0 ≤ p * (1 - q) ^ 2 := by nlinarith
  have h4 : 0 ≤ 4 * ((1 - q) ^ 2 + p * (1 - 2 * q) / 2) *
      ((1 - q) ^ 2 * ((r - p) ^ 2 - p / 2 + p * r) + (1 - 2 * q) * (1 - r) ^ 2 * p / 2) := by
    rw [key]; exact add_nonneg (sq_nonneg _) (mul_nonneg hp0 hd)
  exact (mul_nonneg_iff_of_pos_left (by linarith)).1 h4

/-- The neighbourhood vector `W|_{N(v)}`. -/
noncomputable def wN (W : V → ℝ) (v : V) : V → ℝ := fun u => adj G v u * W u

include htf in
theorem cost_wN (W : V → ℝ) (v : V) : cost G (wN G W v) = 0 := by
  unfold cost bil wN
  rw [Finset.sum_eq_zero, zero_div]
  intro u _
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold adj
  by_cases h1 : G.Adj v u
  · by_cases h2 : G.Adj v x
    · have : ¬ G.Adj u x := htf u v x h1.symm h2
      simp [this]
    · simp [h2]
  · simp [h1]

/-- `B(W, W|_{N(v)}) = Σ_{x ∈ N(v)} W_x r(x)`. -/
theorem bil_W_wN (W : V → ℝ) (v : V) :
    bil G W (wN G W v) = ∑ x, adj G v x * W x * ∑ u, adj G x u * W u := by
  unfold bil wN
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [adj_comm G u x]; ring

include htf in
/-- **The removal lemma** (referee report 218b §1.1). -/
theorem removal {W : V → ℝ} (hW : ∀ v, 0 ≤ W v) (hW1 : ∑ v, W v = 1) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 3 / 20) (hp : 4 / 25 ≤ bil G W W) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ v, y v ≤ W v) ∧ ∑ v, y v = 1 - q ∧
      cost G y ≤ (1 - 2 * q) * cost G W := by
  set p := bil G W W with hpdef
  set rr : V → ℝ := fun v => ∑ u, adj G v u * W u with hrr
  set gg : V → ℝ := fun v => ∑ u, adj G v u * W u * (rr u - p) with hgg
  have hrr0 : ∀ v, 0 ≤ rr v := fun v => sum_nonneg fun u _ => mul_nonneg (adj_nonneg G v u) (hW u)
  have hpr : ∑ v, W v * rr v = p := by
    rw [hpdef]; unfold bil
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun u _ => ?_; ring
  have hcW : cost G W = p / 2 := by unfold cost; rw [← hpdef]
  -- the identity `Σ W g = Σ W (r − p)²`
  have hid : ∑ v, W v * gg v = ∑ v, W v * (rr v - p) ^ 2 := by
    have h1 : ∑ v, W v * gg v = ∑ u, W u * (rr u - p) * rr u := by
      simp only [hgg, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [hrr]; simp only [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [adj_comm G v u]; ring
    have h2 : ∑ u, W u * (rr u - p) * rr u - ∑ v, W v * (rr v - p) ^ 2 =
        p * (∑ u, W u * rr u - p * ∑ u, W u) := by
      rw [← sum_sub_distrib, mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_; ring
    rw [hpr, hW1] at h2
    linarith
  -- a good root exists
  have hgood : ∃ v, (q ≤ rr v ∧ 0 ≤ gg v) ∨
      (rr v < q ∧ (1 - q) ^ 2 * (p / 2 - p * rr v - gg v) ≤ (1 - 2 * q) * (1 - rr v) ^ 2 * p / 2) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ v, gg v < (rr v - p) ^ 2 := by
      intro v
      obtain ⟨ha, hb⟩ := hno v
      rcases le_or_gt q (rr v) with h | h
      · exact lt_of_lt_of_le (ha h) (sq_nonneg _)
      · have := hb h
        have hΦ := phi_nonneg hp hq0 hq1 (rr v)
        have hX : 0 < (1 - q) ^ 2 := pow_pos (by linarith) 2
        by_contra hc; push Not at hc
        have : (1 - q) ^ 2 * (rr v - p) ^ 2 ≤ (1 - q) ^ 2 * gg v :=
          mul_le_mul_of_nonneg_left hc hX.le
        nlinarith
    have hpos : ∃ v, 0 < W v := by
      by_contra h; push Not at h
      have : ∑ v, W v ≤ 0 := sum_nonpos fun v _ => h v
      linarith
    obtain ⟨v0, hv0⟩ := hpos
    have : ∑ v, W v * gg v < ∑ v, W v * (rr v - p) ^ 2 :=
      Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (hlt v).le (hW v))
        ⟨v0, mem_univ _, mul_lt_mul_of_pos_left (hlt v0) hv0⟩
    linarith
  obtain ⟨v, hv⟩ := hgood
  have hbil : bil G W (wN G W v) = gg v + p * rr v := by
    rw [bil_W_wN]
    have e1 : gg v + p * rr v = ∑ x, (adj G v x * W x * (rr x - p) + p * (adj G v x * W x)) := by
      show (∑ u, adj G v u * W u * (rr u - p)) + p * (∑ u, adj G v u * W u) = _
      rw [sum_add_distrib, ← mul_sum]
    rw [e1]
    refine sum_congr rfl fun x _ => ?_
    show adj G v x * W x * rr x = _
    ring
  have hsumN : ∑ u, wN G W v u = rr v := rfl
  have hN0 : ∀ u, 0 ≤ wN G W v u := fun u => mul_nonneg (adj_nonneg G v u) (hW u)
  have hNle : ∀ u, wN G W v u ≤ W u := by
    intro u; unfold wN adj; split_ifs <;> simp [hW u]
  rcases hv with ⟨hqr, hg⟩ | ⟨hrq, hK⟩
  · -- remove the fraction `q / r` of `N(v)`
    set k := q / rr v
    have hk0 : 0 ≤ k := div_nonneg hq0 (hrr0 v)
    have hk1 : k ≤ 1 := by
      rcases (hrr0 v).eq_or_lt with h | h
      · simp [k, ← h]
      · exact (div_le_one h).2 hqr
    have hkr : k * rr v = q := by
      rcases (hrr0 v).eq_or_lt with h | h
      · have : q = 0 := le_antisymm (h ▸ hqr) hq0
        simp [k, this]
      · exact div_mul_cancel₀ q h.ne'
    refine ⟨W + (-k) • wN G W v, fun u => ?_, fun u => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hNle u, hN0 u]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hN0 u]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hsumN, hW1]
      linarith
    · rw [cost_add_smul, cost_wN G htf, hbil, hcW]
      have : k * gg v ≥ 0 := mul_nonneg hk0 hg
      nlinarith
  · -- remove `N(v)` and rescale
    have hr1 : 0 < 1 - rr v := by linarith
    set k := (1 - q) / (1 - rr v)
    have hk0 : 0 ≤ k := div_nonneg (by linarith) hr1.le
    have hk1 : k ≤ 1 := (div_le_one hr1).2 (by linarith)
    have hkr : k * (1 - rr v) = 1 - q := div_mul_cancel₀ _ hr1.ne'
    refine ⟨k • (W + (-1 : ℝ) • wN G W v), fun u => ?_, fun u => ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact mul_nonneg hk0 (by linarith [hNle u])
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have h1 : W u + -1 * wN G W v u ≤ W u := by linarith [hN0 u]
      have h2 : 0 ≤ W u + -1 * wN G W v u := by linarith [hNle u]
      nlinarith
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, hsumN, hW1]
      linarith
    · rw [cost_smul, cost_add_smul, cost_wN G htf, hbil, hcW]
      have hk2 : k ^ 2 * (1 - rr v) ^ 2 = (1 - q) ^ 2 := by rw [← mul_pow, hkr]
      have hr2 : 0 < (1 - rr v) ^ 2 := by positivity
      have : (1 - rr v) ^ 2 * (k ^ 2 * (p / 2 + -1 * (gg v + p * rr v) + (-1) ^ 2 * 0)) ≤
          (1 - rr v) ^ 2 * ((1 - 2 * q) * (p / 2)) := by
        have e : (1 - rr v) ^ 2 * (k ^ 2 * (p / 2 + -1 * (gg v + p * rr v) + (-1) ^ 2 * 0)) =
            (1 - q) ^ 2 * (p / 2 - p * rr v - gg v) := by rw [← hk2]; ring
        rw [e]; linarith
      exact le_of_mul_le_mul_left this hr2

end Removal

/-! ## Lemma 1: the removal rows -/

section Lemma1

variable {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

include hw hβ in
/-- The uniform half of a heavy set: `e(S) > (2/25)·s²`. -/
theorem heavy_uniform (S : Finset V) (hs : 1 / 2 ≤ ∑ v ∈ S, w v) :
    2 / 25 * (∑ v ∈ S, w v) ^ 2 < cost G (restrictW w S) := by
  have hs0 : 0 < ∑ v ∈ S, w v := by linarith
  have hy := scaled_feasible (x := restrictW w S) (restrictW_nonneg hw S) (restrictW_le hw S)
    (k := 1 / (2 * ∑ v ∈ S, w v)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
    (by rw [sum_restrictW_univ]; field_simp)
  have h := half_gt G hβ hy
  rw [cost_smul] at h
  exact alg_uniform hs h

include hw hw1 hβ htf in
/-- **Lemma 1, heavy side, cost form**: `2e(S) > (4/25)s²(1 + R₁(t))`. -/
theorem heavy_cost (S : Finset V) (hs : 1 / 2 ≤ ∑ v ∈ S, w v) :
    4 / 25 * (∑ v ∈ S, w v) ^ 2 * (1 + Rm1 (∑ v ∈ S, w v - 1 / 2)) < 2 * cost G (restrictW w S) := by
  obtain ⟨s, hsS⟩ : ∃ s, ∑ v ∈ S, w v = s := ⟨_, rfl⟩
  obtain ⟨A, hAS⟩ : ∃ A, cost G (restrictW w S) = A := ⟨_, rfl⟩
  have hu := heavy_uniform G hw hβ S hs
  rw [hsS] at hs hu ⊢
  rw [hAS] at hu ⊢
  have hs0 : 0 < s := by linarith
  -- the normalised weighting on `S`
  set W : V → ℝ := (1 / s) • restrictW w S with hWdef
  have hW0 : ∀ v, 0 ≤ W v := fun v => by
    simp only [hWdef, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (restrictW_nonneg hw S v)
  have hW1 : ∑ v, W v = 1 := by
    simp only [hWdef, Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_restrictW_univ, hsS]
    field_simp
  have hcW : cost G W = A / s ^ 2 := by
    rw [hWdef, cost_smul, hAS, div_pow, one_pow]; ring
  have hpW : 4 / 25 ≤ bil G W W := by
    rw [bil_self, hcW]
    rw [show 2 * (A / s ^ 2) = 2 * A / s ^ 2 by ring, le_div_iff₀ (by positivity)]
    linarith
  set q := min ((s - 1 / 2) / s) (3 / 20) with hqdef
  have hq0 : 0 ≤ q := le_min (div_nonneg (by linarith) hs0.le) (by norm_num)
  have hq1 : q ≤ 3 / 20 := min_le_right _ _
  have hqts : q * s ≤ s - 1 / 2 := by
    have := min_le_left ((s - 1 / 2) / s) (3 / 20)
    rw [← hqdef] at this
    calc q * s ≤ (s - 1 / 2) / s * s := mul_le_mul_of_nonneg_right this hs0.le
      _ = s - 1 / 2 := div_mul_cancel₀ _ hs0.ne'
  obtain ⟨y0, hy00, hy0W, hy0s, hy0c⟩ := removal G htf hW0 hW1 hq0 hq1 hpW
  have h1q : 0 < 1 - q := by linarith
  -- scale `y0` to a half
  set k := 1 / (2 * (1 - q)) with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hy : Feasible w (1 / 2) (k • y0) := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hk0 (hy00 v)
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hWv : W v ≤ w v / s := by
        simp only [hWdef, Pi.smul_apply, smul_eq_mul]
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (restrictW_le hw S v) hs0.le
      have hks : k / s ≤ 1 := by
        rw [div_le_one hs0, hkdef, div_le_iff₀ (by positivity)]
        nlinarith
      calc k * y0 v ≤ k * (w v / s) := mul_le_mul_of_nonneg_left ((hy0W v).trans hWv) hk0
        _ = k / s * w v := by ring
        _ ≤ 1 * w v := mul_le_mul_of_nonneg_right hks (hw v)
        _ = w v := one_mul _
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hy0s, hkdef]
      field_simp
  have hh := half_gt G hβ hy
  rw [cost_smul] at hh
  have hR : Rm1 (s - 1 / 2) = q ^ 2 / (1 - 2 * q) := Rm1_eq hs
  rw [hR]
  exact alg_heavy hs hq0 hq1 (hcW ▸ hy0c) hh

include hw hw1 hβ htf in
/-- **Lemma 1, heavy side**: `P(S) ≤ base(t; D) − G2(t)`. -/
theorem heavy_score (S : Finset V) (hs : 1 / 2 ≤ ∑ v ∈ S, w v) :
    score G w S ≤ baseF (avgDeg G w) (∑ v ∈ S, w v - 1 / 2) - G2 (∑ v ∈ S, w v - 1 / 2) := by
  have h := heavy_cost G hw hw1 hβ htf S hs
  unfold score baseF G2
  rw [show (1 : ℝ) / 2 + (∑ v ∈ S, w v - 1 / 2) = ∑ v ∈ S, w v by ring]
  nlinarith

include hw hw1 hβ htf in
/-- **Lemma 1, light side**: `P(T) ≤ base(t; D) − G3(t)`. -/
theorem light_score (S : Finset V) (hs : 1 / 2 ≤ ∑ v ∈ S, w v) :
    score G w Sᶜ ≤ baseF (avgDeg G w) (∑ v ∈ S, w v - 1 / 2) - G3 (∑ v ∈ S, w v - 1 / 2) := by
  have hA := heavy_cost G hw hw1 hβ htf S hs
  have hbc := sum_compl_eq hw1 S
  have hρ : ∑ v ∈ S, w v - 1 / 2 = 1 / 2 - ∑ v ∈ Sᶜ, w v := by rw [hbc]; ring
  have hy := groupHalf_feasible hw (disjoint_compl_left : Disjoint Sᶜ S) hρ zero_le_one le_rfl
    (by linarith) (by rw [one_mul]; linarith)
  have hh := half_gt G hβ hy
  rw [groupHalf, cost_add_smul] at hh
  have hsplit := avgDeg_split G w S
  rw [bil_comm G (restrictW w S) (restrictW w Sᶜ)] at hsplit
  have hR := Rm1_nonneg (by linarith : (0 : ℝ) ≤ ∑ v ∈ S, w v - 1 / 2)
  have key := alg_light hs rfl hR hA hh hsplit
  unfold score baseF G3
  rw [hbc, show (1 : ℝ) / 2 + (∑ v ∈ S, w v - 1 / 2) = ∑ v ∈ S, w v by ring]
  linarith

/-! ## The two-class lemma and Lemma 2 -/

include hw hw1 hβ in
/-- **Two-class lemma** (referee report 218b §1.2): two disjoint independent sets of total
mass `≥ 1/2` force `D > 1/5`. -/
theorem two_class {X Y : Finset V} (hXY : Disjoint X Y) (hX : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) (h : 1 / 2 ≤ ∑ v ∈ X, w v + ∑ v ∈ Y, w v) :
    1 / 5 < avgDeg G w := by
  obtain ⟨a, haX⟩ : ∃ a, ∑ v ∈ X, w v = a := ⟨_, rfl⟩
  obtain ⟨b, hbY⟩ : ∃ b, ∑ v ∈ Y, w v = b := ⟨_, rfl⟩
  rw [haX, hbY] at h
  have ha : a < 1 / 2 := by
    by_contra h'; push Not at h'
    have := beta_le_zero_of_indep G hw hX (by norm_num : (0 : ℝ) ≤ 1 / 2) (haX ▸ h')
    linarith
  have hb : b < 1 / 2 := by
    by_contra h'; push Not at h'
    have := beta_le_zero_of_indep G hw hY (by norm_num : (0 : ℝ) ≤ 1 / 2) (hbY ▸ h')
    linarith
  set R := (X ∪ Y)ᶜ with hRdef
  have hR : ∑ v ∈ R, w v = 1 - a - b := by
    rw [hRdef, sum_compl_eq hw1, sum_union hXY, haX, hbY]; ring
  have hr : 0 < 1 - a - b := by linarith
  have hXR : Disjoint X R := disjoint_compl_right.mono_left subset_union_left
  have hYR : Disjoint Y R := disjoint_compl_right.mono_left subset_union_right
  -- decomposition of `w`
  have hdec : restrictW w X + restrictW w Y + restrictW w R = w := by
    ext v
    simp only [Pi.add_apply, restrictW, hRdef, mem_compl, mem_union]
    by_cases h1 : v ∈ X
    · have : v ∉ Y := disjoint_left.1 hXY h1
      simp [h1, this]
    · by_cases h2 : v ∈ Y <;> simp [h1, h2]
  have hcX : cost G (restrictW w X) = 0 := cost_restrictW_indep G w hX
  have hcY : cost G (restrictW w Y) = 0 := cost_restrictW_indep G w hY
  have hD : avgDeg G w = 2 * (bil G (restrictW w X) (restrictW w Y) +
      bil G (restrictW w X) (restrictW w R) + bil G (restrictW w Y) (restrictW w R) +
      cost G (restrictW w R)) := by
    have e := cost_add G (restrictW w X + restrictW w Y) (restrictW w R)
    rw [hdec, cost_add, bil_add_left, hcX, hcY] at e
    unfold avgDeg; rw [bil_self, e]; ring
  have hF : 0 ≤ bil G (restrictW w X) (restrictW w R) :=
    bil_nonneg G (restrictW_nonneg hw X) (restrictW_nonneg hw R)
  have hG : 0 ≤ bil G (restrictW w Y) (restrictW w R) :=
    bil_nonneg G (restrictW_nonneg hw Y) (restrictW_nonneg hw R)
  have hH : 0 ≤ cost G (restrictW w R) := cost_nonneg G (restrictW_nonneg hw R)
  have hF0 : 0 ≤ bil G (restrictW w X) (restrictW w Y) :=
    bil_nonneg G (restrictW_nonneg hw X) (restrictW_nonneg hw Y)
  -- half 1: inside `X ∪ Y`
  have h1 : 1 / 50 < bil G (restrictW w X) (restrictW w Y) := by
    have hab : 0 < a + b := by linarith
    have hk1 : 1 / (2 * (a + b)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hy := scaled_feasible (x := restrictW w X + restrictW w Y)
      (fun v => add_nonneg (restrictW_nonneg hw X v) (restrictW_nonneg hw Y v))
      (fun v => by
        have := congrFun hdec v
        simp only [Pi.add_apply] at this ⊢
        linarith [restrictW_nonneg hw R v])
      (k := 1 / (2 * (a + b))) (by positivity) hk1
      (by simp only [Pi.add_apply, sum_add_distrib, sum_restrictW_univ, haX, hbY]; field_simp)
    have hh := half_gt G hβ hy
    rw [cost_smul, cost_add, hcX, hcY] at hh
    have hk2 : (1 / (2 * (a + b))) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by positivity) hk1 2
      simpa using this
    nlinarith
  -- halves 2 and 3: one class plus a fraction of the rest
  have hp := groupHalf_feasible hw hXR (show 1 / 2 - a = 1 / 2 - ∑ v ∈ X, w v by rw [haX])
    zero_le_one le_rfl (by linarith) (by rw [one_mul, hR]; linarith)
  have hq := groupHalf_feasible hw hYR (show 1 / 2 - b = 1 / 2 - ∑ v ∈ Y, w v by rw [hbY])
    zero_le_one le_rfl (by linarith) (by rw [one_mul, hR]; linarith)
  have h2 := half_gt G hβ hp
  have h3 := half_gt G hβ hq
  rw [groupHalf, cost_add_smul, hcX, hR] at h2
  rw [groupHalf, cost_add_smul, hcY, hR] at h3
  have hpq : (1 / 2 - a) / (1 - a - b) + (1 / 2 - b) / (1 - a - b) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hr.ne']; ring
  rw [hD]
  exact alg_two (div_pos (by linarith) hr) (div_pos (by linarith) hr) hpq hF hG hH h1 h2 h3

include hw hw1 hβ htf in
/-- **Lemma 2 (independent correction)**: if `D ≤ 1/5` and the heavy side `S` lies in three
neighbourhoods, both sides get the gain `G2`. -/
theorem indep_corr (hD5 : avgDeg G w ≤ 1 / 5) (S : Finset V) (hs : 1 / 2 ≤ ∑ v ∈ S, w v)
    (x1 x2 x3 : V) (hcov : ∀ v ∈ S, G.Adj x1 v ∨ G.Adj x2 v ∨ G.Adj x3 v) :
    score G w S ≤ baseF (avgDeg G w) (∑ v ∈ S, w v - 1 / 2) - G2 (∑ v ∈ S, w v - 1 / 2) ∧
      score G w Sᶜ ≤ baseF (avgDeg G w) (∑ v ∈ S, w v - 1 / 2) - G2 (∑ v ∈ S, w v - 1 / 2) := by
  -- the three groups
  set P1 := S.filter (fun v => G.Adj x1 v) with hP1
  set P2 := S.filter (fun v => ¬ G.Adj x1 v ∧ G.Adj x2 v) with hP2
  set P3 := S.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v) with hP3
  have hind : ∀ x : V, ∀ P : Finset V, (∀ v ∈ P, G.Adj x v) → ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b :=
    fun x P hP a ha b hb hab => htf x a b (hP a ha) hab (hP b hb)
  have hI1 : ∀ a ∈ P1, ∀ b ∈ P1, ¬ G.Adj a b :=
    hind x1 P1 fun v hv => (mem_filter.1 hv).2
  have hI2 : ∀ a ∈ P2, ∀ b ∈ P2, ¬ G.Adj a b :=
    hind x2 P2 fun v hv => (mem_filter.1 hv).2.2
  have hI3 : ∀ a ∈ P3, ∀ b ∈ P3, ¬ G.Adj a b := by
    refine hind x3 P3 fun v hv => ?_
    obtain ⟨hvS, h1, h2⟩ := mem_filter.1 hv
    rcases hcov v hvS with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  have d12 : Disjoint P1 P2 := disjoint_filter.2 fun v _ h1 h2 => h2.1 h1
  have d13 : Disjoint P1 P3 := disjoint_filter.2 fun v _ h1 h2 => h2.1 h1
  have d23 : Disjoint P2 P3 := disjoint_filter.2 fun v _ h1 h2 => h2.2 h1.2
  have hdecF : restrictW w S = restrictW w P1 + restrictW w P2 + restrictW w P3 := by
    funext v
    simp only [Pi.add_apply, restrictW, hP1, hP2, hP3, mem_filter]
    by_cases hv : v ∈ S
    · by_cases h1 : G.Adj x1 v
      · simp [hv, h1]
      · by_cases h2 : G.Adj x2 v <;> simp [hv, h1, h2]
    · simp [hv]
  have hu : ∑ v ∈ P1, w v + ∑ v ∈ P2, w v + ∑ v ∈ P3, w v = ∑ v ∈ S, w v := by
    have := congrArg (fun f => ∑ v, f v) hdecF
    simp only [Pi.add_apply, sum_add_distrib, sum_restrictW_univ] at this
    linarith
  have pair : ∀ X Y : Finset V, Disjoint X Y → (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) →
      (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) → ∑ v ∈ X, w v + ∑ v ∈ Y, w v < 1 / 2 := by
    intro X Y hXY hX hY
    by_contra h; push Not at h
    have := two_class G hw hw1 hβ hXY hX hY h
    linarith
  have p12 := pair P1 P2 d12 hI1 hI2
  have p13 := pair P1 P3 d13 hI1 hI3
  have p23 := pair P2 P3 d23 hI2 hI3
  set t := ∑ v ∈ S, w v - 1 / 2 with htdef
  have ht0 : 0 ≤ t := by linarith
  have hu1 : t < ∑ v ∈ P1, w v := by linarith
  have hu2 : t < ∑ v ∈ P2, w v := by linarith
  have hu3 : t < ∑ v ∈ P3, w v := by linarith
  have hs34 : ∑ v ∈ S, w v < 3 / 4 := by linarith
  -- heavy halves: `w|_S − (t/u)·w|_P`
  have heavyHalf : ∀ P : Finset V, P ⊆ S → (∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b) →
      t < ∑ v ∈ P, w v → 1 / 50 * ∑ v ∈ P, w v <
        (∑ v ∈ P, w v) * cost G (restrictW w S) - t * bil G (restrictW w S) (restrictW w P) := by
    intro P hPS hIP hPt
    have hu0 : 0 < ∑ v ∈ P, w v := by linarith
    have hk0 : 0 ≤ t / ∑ v ∈ P, w v := div_nonneg ht0 hu0.le
    have hk1 : t / ∑ v ∈ P, w v ≤ 1 := (div_le_one hu0).2 hPt.le
    have hy : Feasible w (1 / 2) (restrictW w S + (-(t / ∑ v ∈ P, w v)) • restrictW w P) := by
      refine ⟨fun v => ?_, fun v => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrictW]
        by_cases hv : v ∈ P
        · simp only [hPS hv, hv, ite_true]; nlinarith [hw v]
        · simp only [hv, ite_false]; split_ifs <;> simp [hw v]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [restrictW_le hw S v, restrictW_nonneg hw P v]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          sum_restrictW_univ]
        rw [neg_mul, div_mul_cancel₀ _ hu0.ne', htdef]; ring
    have hh := half_gt G hβ hy
    rw [cost_add_smul, cost_restrictW_indep G w hIP] at hh
    exact alg_scale_neg hu0 hh
  have lightHalf : ∀ P : Finset V, P ⊆ S → (∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b) →
      t < ∑ v ∈ P, w v → 1 / 50 * ∑ v ∈ P, w v <
        (∑ v ∈ P, w v) * cost G (restrictW w Sᶜ) + t * bil G (restrictW w Sᶜ) (restrictW w P) := by
    intro P hPS hIP hPt
    have hu0 : 0 < ∑ v ∈ P, w v := by linarith
    have hρ : t = 1 / 2 - ∑ v ∈ Sᶜ, w v := by rw [sum_compl_eq hw1, htdef]; ring
    have hdis : Disjoint Sᶜ P := disjoint_compl_left.mono_right hPS
    have hy := groupHalf_feasible hw hdis hρ zero_le_one le_rfl ht0 (by rw [one_mul]; exact hPt.le)
    have hh := half_gt G hβ hy
    rw [groupHalf, cost_add_smul, cost_restrictW_indep G w hIP] at hh
    exact alg_scale hu0 hh
  have s1 : P1 ⊆ S := filter_subset _ _
  have s2 : P2 ⊆ S := filter_subset _ _
  have s3 : P3 ⊆ S := filter_subset _ _
  have hbS : bil G (restrictW w S) (restrictW w P1) + bil G (restrictW w S) (restrictW w P2) +
      bil G (restrictW w S) (restrictW w P3) = 2 * cost G (restrictW w S) := by
    rw [← bil_add_right, ← bil_add_right, ← hdecF, bil_self]
  have hbT : bil G (restrictW w Sᶜ) (restrictW w P1) + bil G (restrictW w Sᶜ) (restrictW w P2) +
      bil G (restrictW w Sᶜ) (restrictW w P3) = bil G (restrictW w Sᶜ) (restrictW w S) := by
    rw [← bil_add_right, ← bil_add_right, ← hdecF]
  have hsplit := avgDeg_split G w S
  rw [bil_comm G (restrictW w S) (restrictW w Sᶜ)] at hsplit
  have hg := gain2_le ht0 (by linarith : t < 1 / 2)
  rw [show 1 / 2 - t = 1 - ∑ v ∈ S, w v by rw [htdef]; ring,
    show 1 / 2 + t = ∑ v ∈ S, w v by rw [htdef]; ring] at hg
  have key := alg_indep hs htdef hs34 (Rm1_nonneg ht0) hg hu hu1 hu2 hu3
    (heavyHalf P1 s1 hI1 hu1) (heavyHalf P2 s2 hI2 hu2) (heavyHalf P3 s3 hI3 hu3)
    (lightHalf P1 s1 hI1 hu1) (lightHalf P2 s2 hI2 hu2) (lightHalf P3 s3 hI3 hu3) hbS hbT hsplit
  unfold score baseF G2
  rw [sum_compl_eq hw1, show (1 : ℝ) / 2 + t = ∑ v ∈ S, w v by rw [htdef]; ring]
  exact key

end Lemma1

end E128.SR
