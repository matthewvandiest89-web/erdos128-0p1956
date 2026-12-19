import E128.IndepFill

/-!
# Phase 4, T6: the average-degree theorem (note 192, refereed in note 191 §1)

`D = Σ_v w_v d_v = B(w,w)` (`avgDeg`), `e(A) = cost(w|_A)`, and the *score*
`P(A) = D·w(A) − 2e(A)` (`score`; **not** the cut weight, see note 191 §0.2).

* **T6a, criterion** (`criterion`): for every `A` there is a feasible half `y` with
  `8x²·e(y) ≤ D·x − P(A)`, `x = max(w(A), 1 − w(A))`. Hence `P(A) ≥ 25D²/16` (`= D²/0.64`)
  implies `β ≤ 1/50` (`beta_le_of_score`), and `P(A) > 0` implies `β ≤ D²/(32·P(A))`
  (`beta_le_of_score_quant`). No triangle-freeness, no regularity.
* **T6b, averaging** (`exists_score_ge`): for any finite probability space carrying a random set `I`
  with `P(v ∈ I) = p_v ≤ 1/2` and no edge inside `I`, some outcome of `A = (I₁ ∪ I₂ ∪ I₃)ᶜ`
  (three independent copies) has `P(A) ≥ Σ_v w_v (D(1 − p_v)³ − d_v(1 − 2p_v)³)`.
  The random set of note 192 §2 (root `r ~ w`, keep `v ∈ N(r)` with probability `p_v/d_v`,
  `p_v = min(d_v, 1/2)`) is built on `Ω = V × (V → Bool)` (`rootμ`, `rootI`).
* tangent line (`tangent_le`) and the final bound (`avg_degree_theorem`):
  `D ≤ (18 − √163)/28 ⟹ β(H, w, 1/2) ≤ 1/50` for every triangle-free `H` and probability weighting `w`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace E128

section Criterion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D = Σ_v w_v d_v = B(w, w)` (twice the weighted edge mass). -/
noncomputable def avgDeg (w : V → ℝ) : ℝ := bil G w w

/-- The score `P(A) = D·w(A) − 2e(A)`. -/
noncomputable def score (w : V → ℝ) (A : Finset V) : ℝ :=
  avgDeg G w * ∑ v ∈ A, w v - 2 * cost G (restrictW w A)

theorem restrictW_add_compl (w : V → ℝ) (A : Finset V) : restrictW w A + restrictW w Aᶜ = w := by
  ext v; by_cases h : v ∈ A <;> simp [restrictW, h]

theorem sum_compl_eq {w : V → ℝ} (hw1 : ∑ v, w v = 1) (A : Finset V) :
    ∑ v ∈ Aᶜ, w v = 1 - ∑ v ∈ A, w v := by
  have := sum_compl_add_sum A w; linarith

theorem avgDeg_split (w : V → ℝ) (A : Finset V) :
    avgDeg G w = 2 * cost G (restrictW w A) + 2 * bil G (restrictW w A) (restrictW w Aᶜ)
      + 2 * cost G (restrictW w Aᶜ) := by
  have h := cost_add G (restrictW w A) (restrictW w Aᶜ)
  rw [restrictW_add_compl] at h
  unfold avgDeg; unfold cost at h ⊢; linarith

/-- `h(A) = Σ_{v∈A} w_v d_v = 2e(A) + B(w|_A, w|_{Aᶜ})`. -/
theorem bil_restrict_w (w : V → ℝ) (A : Finset V) :
    bil G (restrictW w A) w =
      2 * cost G (restrictW w A) + bil G (restrictW w A) (restrictW w Aᶜ) := by
  have h := bil_add_right G (restrictW w A) (restrictW w A) (restrictW w Aᶜ)
  rw [restrictW_add_compl] at h
  rw [h]; unfold cost; ring

/-- The criterion for a set with `h(B) ≤ D·w(B)`. -/
theorem crit_core {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (B : Finset V)
    (hB : bil G (restrictW w B) w ≤ avgDeg G w * ∑ v ∈ B, w v) :
    ∃ y, Feasible w (1 / 2) y ∧
      8 * max (∑ v ∈ B, w v) (1 - ∑ v ∈ B, w v) ^ 2 * cost G y ≤
        avgDeg G w * max (∑ v ∈ B, w v) (1 - ∑ v ∈ B, w v) - score G w B := by
  have hbc := sum_compl_eq hw1 B
  have hsplit := avgDeg_split G w B
  have hB' : 2 * cost G (restrictW w B) + bil G (restrictW w B) (restrictW w Bᶜ) ≤
      avgDeg G w * ∑ v ∈ B, w v := by rw [← bil_restrict_w]; exact hB
  have hb0 : 0 ≤ ∑ v ∈ B, w v := sum_nonneg fun v _ => hw v
  unfold score
  rcases le_or_gt (1 / 2) (∑ v ∈ B, w v) with hb2 | hb2
  · -- heavy side: `y = w|_B / (2 w(B))`
    rw [max_eq_left (by linarith)]
    have hρ : (1 / 2 : ℝ) = 1 / 2 - ∑ v ∈ (∅ : Finset V), w v := by simp
    refine ⟨_, groupHalf_feasible hw (disjoint_empty_left B) hρ zero_le_one le_rfl (by norm_num)
      (by rw [one_mul]; linarith), ?_⟩
    have h0 : restrictW w (∅ : Finset V) = 0 := by ext v; simp [restrictW]
    rw [groupHalf, h0, zero_add, cost_smul]
    have hpos : 0 < ∑ v ∈ B, w v := by linarith
    have : 8 * (∑ v ∈ B, w v) ^ 2 * ((1 / 2 / ∑ u ∈ B, w u) ^ 2 * cost G (restrictW w B)) =
        2 * cost G (restrictW w B) := by field_simp; ring
    linarith
  · -- light side: `y = w|_B + t·w|_{Bᶜ}`, `t = (1/2 − w(B))/(1 − w(B))`
    rw [max_eq_right (by linarith)]
    have hρ : (1 / 2 - ∑ v ∈ B, w v) = 1 / 2 - ∑ v ∈ B, w v := rfl
    have hcap : 1 / 2 - ∑ v ∈ B, w v ≤ 1 * ∑ v ∈ Bᶜ, w v := by rw [one_mul, hbc]; linarith
    obtain ⟨-, -, hrW⟩ := ratio_props hw Bᶜ zero_le_one (by linarith) hcap
    refine ⟨_, groupHalf_feasible hw disjoint_compl_right hρ zero_le_one le_rfl (by linarith)
      hcap, ?_⟩
    rw [groupHalf, cost_add_smul]
    have hrW' : (1 / 2 - ∑ v ∈ B, w v) / (∑ u ∈ Bᶜ, w u) * (1 - ∑ v ∈ B, w v) =
        1 / 2 - ∑ v ∈ B, w v := by rw [← hbc]; exact hrW
    have key : ∀ r b e X F : ℝ, 8 * (1 - b) ^ 2 * (e + r * X + r ^ 2 * F) =
        8 * (1 - b) ^ 2 * e + 8 * (1 - b) * (r * (1 - b)) * X + 8 * (r * (1 - b)) ^ 2 * F := by
      intros; ring
    rw [key, hrW']
    have hmul := mul_le_mul_of_nonneg_left hB' (by linarith : (0 : ℝ) ≤ 1 - 2 * ∑ v ∈ B, w v)
    rw [hsplit] at hmul ⊢
    nlinarith [hmul]

/-- **Criterion of note 192 §1 (T6a).** For every `A` there is a feasible half `y` with
`8x²·e(y) ≤ D·x − P(A)`, `x = max(w(A), 1 − w(A))`, `P(A) = D·w(A) − 2e(A)`. -/
theorem criterion {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (A : Finset V) :
    ∃ y, Feasible w (1 / 2) y ∧
      8 * max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v) ^ 2 * cost G y ≤
        avgDeg G w * max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v) - score G w A := by
  by_cases hA : bil G (restrictW w A) w ≤ avgDeg G w * ∑ v ∈ A, w v
  · exact crit_core G hw hw1 A hA
  · push Not at hA
    have hbc := sum_compl_eq hw1 A
    have hs1 := avgDeg_split G w A
    have hhc := bil_restrict_w G w Aᶜ
    rw [compl_compl, bil_comm G (restrictW w Aᶜ) (restrictW w A)] at hhc
    rw [bil_restrict_w] at hA
    have hc : bil G (restrictW w Aᶜ) w ≤ avgDeg G w * ∑ v ∈ Aᶜ, w v := by
      rw [hhc, hbc]; linarith
    obtain ⟨y, hy, hle⟩ := crit_core G hw hw1 Aᶜ hc
    refine ⟨y, hy, ?_⟩
    rw [hbc, sub_sub_cancel, max_comm] at hle
    have hsc : score G w A ≤ score G w Aᶜ := by
      unfold score; rw [hbc]; linarith
    linarith

theorem half_le_max (a : ℝ) : 1 / 2 ≤ max a (1 - a) := by
  rcases le_total a (1 / 2) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left h

/-- **Criterion, consequence.** `P(A) ≥ D²/0.64 = 25D²/16` implies `β ≤ 1/50`. -/
theorem beta_le_of_score {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (A : Finset V)
    (hP : 25 * avgDeg G w ^ 2 / 16 ≤ score G w A) : beta G w (1 / 2) ≤ 1 / 50 := by
  obtain ⟨y, hy, hle⟩ := criterion G hw hw1 A
  refine (beta_le_cost G hy).trans ?_
  have hx := half_le_max (∑ v ∈ A, w v)
  set x := max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v)
  have h8 : 8 * x ^ 2 * cost G y ≤ 8 * x ^ 2 * (1 / 50) := by
    nlinarith [sq_nonneg (2 * x / 5 - 5 * avgDeg G w / 4)]
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- **Criterion, quantitative form** (note 191 §1.1): `P(A) > 0` implies `β ≤ D²/(32·P(A))`. -/
theorem beta_le_of_score_quant {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (A : Finset V) (hP : 0 < score G w A) :
    beta G w (1 / 2) ≤ avgDeg G w ^ 2 / (32 * score G w A) := by
  obtain ⟨y, hy, hle⟩ := criterion G hw hw1 A
  refine (beta_le_cost G hy).trans ?_
  have hx := half_le_max (∑ v ∈ A, w v)
  set x := max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v)
  set P := score G w A
  set D := avgDeg G w
  have h8 : 8 * x ^ 2 * cost G y ≤ 8 * x ^ 2 * (D ^ 2 / (32 * P)) := by
    have e : 8 * x ^ 2 * (D ^ 2 / (32 * P)) = (x * D) ^ 2 / (4 * P) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x * D - 2 * P), mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 4 * P)]
  exact le_of_mul_le_mul_left h8 (by positivity)

end Criterion

/-! ## T6b: averaging over three independent random independent sets -/

section Average

variable {Ω : Type*} [Fintype Ω]

/-- Some outcome is at least the expectation. -/
theorem exists_ge_avg (μ f : Ω → ℝ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) :
    ∃ i, ∑ j, μ j * f j ≤ f i := by
  by_contra h
  push Not at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := μ) (by rw [hμ1]; norm_num)
  have hlt : ∑ j, μ j * f j < ∑ j, μ j * ∑ k, μ k * f k :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hμ0 j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (h i) (lt_of_le_of_ne (hμ0 i) (Ne.symm hi))⟩
  rw [← sum_mul, hμ1, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- Independence of three copies: `E[φ(ω₁)φ(ω₂)φ(ω₃)] = (Eφ)³`. -/
theorem sum_cube (μ φ : Ω → ℝ) :
    ∑ t : Ω × Ω × Ω, μ t.1 * μ t.2.1 * μ t.2.2 * (φ t.1 * φ t.2.1 * φ t.2.2) =
      (∑ a, μ a * φ a) ^ 3 := by
  simp only [Fintype.sum_prod_type]
  have e : ∀ a b c : Ω, μ a * μ b * μ c * (φ a * φ b * φ c) =
      (μ a * φ a) * ((μ b * φ b) * (μ c * φ c)) := fun a b c => by ring
  simp only [e, ← mul_sum, ← sum_mul]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Averaging (note 192 §2), abstract form.** `μ` a probability on a finite `Ω`, `I : Ω → Finset V`
a random set with `P(v ∈ I) = p_v ∈ [0, 1/2]` and no edge inside `I`. Then some set `A`
(the complement of three independent copies of `I`) has
`P(A) ≥ Σ_v w_v (D(1 − p_v)³ − d_v(1 − 2p_v)³)`. -/
theorem exists_score_ge (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (μ : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (I : Ω → Finset V) (p : V → ℝ)
    (hp : ∀ v, ∑ ω, μ ω * (if v ∈ I ω then 1 else 0) = p v) (hp0 : ∀ v, 0 ≤ p v)
    (hp1 : ∀ v, p v ≤ 1 / 2) (hdisj : ∀ ω u v, G.Adj u v → u ∈ I ω → v ∉ I ω) :
    ∃ A : Finset V, ∑ v, w v * (avgDeg G w * (1 - p v) ^ 3 -
        (∑ u ∈ G.neighborFinset v, w u) * (1 - 2 * p v) ^ 3) ≤ score G w A := by
  set D := avgDeg G w
  let μ3 : Ω × Ω × Ω → ℝ := fun t => μ t.1 * μ t.2.1 * μ t.2.2
  let A : Ω × Ω × Ω → Finset V := fun t => (I t.1 ∪ I t.2.1 ∪ I t.2.2)ᶜ
  let ind : Ω → V → ℝ := fun ω v => if v ∈ I ω then 0 else 1
  let χ : Ω × Ω × Ω → V → ℝ := fun t v => ind t.1 v * ind t.2.1 v * ind t.2.2 v
  have hμ30 : ∀ t, 0 ≤ μ3 t := fun t => mul_nonneg (mul_nonneg (hμ0 _) (hμ0 _)) (hμ0 _)
  have hμ31 : ∑ t, μ3 t = 1 := by
    have := sum_cube μ (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [hμ1] at this
    simpa using this
  obtain ⟨t0, ht0⟩ := exists_ge_avg μ3 (fun t => score G w (A t)) hμ30 hμ31
  refine ⟨A t0, le_trans ?_ ht0⟩
  -- the score as a polynomial in the indicators
  have hrA : ∀ t, restrictW w (A t) = fun v => w v * χ t v := by
    intro t; ext v
    simp only [restrictW, A, χ, ind, mem_compl, mem_union]
    by_cases h1 : v ∈ I t.1 <;> by_cases h2 : v ∈ I t.2.1 <;> by_cases h3 : v ∈ I t.2.2 <;>
      simp [h1, h2, h3]
  have hscore : ∀ t, score G w (A t) = D * ∑ v, w v * χ t v -
      ∑ u, ∑ v, adj G u v * (w u * χ t u) * (w v * χ t v) := by
    intro t
    have h1 : ∑ v ∈ A t, w v = ∑ v, restrictW w (A t) v := by rw [sum_restrictW, univ_inter]
    unfold score cost
    rw [h1, hrA t]
    unfold bil; ring
  -- linearity of expectation
  have hE1 : ∑ t, μ3 t * (D * ∑ v, w v * χ t v) = D * ∑ v, w v * ∑ t, μ3 t * χ t v := by
    calc ∑ t, μ3 t * (D * ∑ v, w v * χ t v) = ∑ t, ∑ v, D * w v * (μ3 t * χ t v) :=
          sum_congr rfl fun t _ => by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun v _ => by ring
      _ = ∑ v, ∑ t, D * w v * (μ3 t * χ t v) := sum_comm
      _ = D * ∑ v, w v * ∑ t, μ3 t * χ t v := by
          rw [mul_sum]; exact sum_congr rfl fun v _ => by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun t _ => by ring
  have hE2 : ∑ t, μ3 t * ∑ u, ∑ v, adj G u v * (w u * χ t u) * (w v * χ t v) =
      ∑ u, ∑ v, adj G u v * w u * w v * ∑ t, μ3 t * (χ t u * χ t v) := by
    calc ∑ t, μ3 t * ∑ u, ∑ v, adj G u v * (w u * χ t u) * (w v * χ t v)
        = ∑ t, ∑ u, ∑ v, adj G u v * w u * w v * (μ3 t * (χ t u * χ t v)) :=
          sum_congr rfl fun t _ => by
            rw [mul_sum]; exact sum_congr rfl fun u _ => by
              rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
      _ = ∑ u, ∑ t, ∑ v, adj G u v * w u * w v * (μ3 t * (χ t u * χ t v)) := sum_comm
      _ = ∑ u, ∑ v, ∑ t, adj G u v * w u * w v * (μ3 t * (χ t u * χ t v)) :=
          sum_congr rfl fun u _ => sum_comm
      _ = ∑ u, ∑ v, adj G u v * w u * w v * ∑ t, μ3 t * (χ t u * χ t v) :=
          sum_congr rfl fun u _ => sum_congr rfl fun v _ => (mul_sum _ _ _).symm
  -- one- and two-point marginals
  have hind : ∀ v, ∑ a, μ a * ind a v = 1 - p v := by
    intro v
    have e : ∀ a, μ a * ind a v = μ a - μ a * (if v ∈ I a then 1 else 0) := by
      intro a; simp only [ind]; split_ifs <;> ring
    rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, hμ1, hp]
  have hχ1 : ∀ v, ∑ t, μ3 t * χ t v = (1 - p v) ^ 3 := by
    intro v
    have h := sum_cube μ (fun a => ind a v)
    rw [hind] at h
    exact h
  have hχ2 : ∀ u v, G.Adj u v → ∑ t, μ3 t * (χ t u * χ t v) = (1 - p u - p v) ^ 3 := by
    intro u v huv
    have h := sum_cube μ (fun a => ind a u * ind a v)
    have e : ∀ a, μ a * (ind a u * ind a v) =
        μ a - μ a * (if u ∈ I a then 1 else 0) - μ a * (if v ∈ I a then 1 else 0) := by
      intro a
      by_cases hu : u ∈ I a
      · have hv := hdisj a u v huv hu
        simp [ind, hu, hv]
      · by_cases hv : v ∈ I a <;> simp [ind, hu, hv]
    rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, sum_sub_distrib, hμ1, hp, hp] at h
    rw [← h]
    exact sum_congr rfl fun t _ => by simp only [μ3, χ]; ring
  -- the expectation and its lower bound
  have hE : ∑ t, μ3 t * score G w (A t) =
      D * ∑ v, w v * (1 - p v) ^ 3 -
        ∑ u, ∑ v, adj G u v * w u * w v * ∑ t, μ3 t * (χ t u * χ t v) := by
    simp only [hscore, mul_sub, sum_sub_distrib, hE1, hE2, hχ1]
  set g : V → ℝ := fun v => (1 - 2 * p v) ^ 3 with hg
  have hpair : ∀ u v, adj G u v * w u * w v * ∑ t, μ3 t * (χ t u * χ t v) ≤
      adj G u v * w u * w v * ((g u + g v) / 2) := by
    intro u v
    by_cases huv : G.Adj u v
    · rw [hχ2 u v huv]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (adj_nonneg G u v) (hw u)) (hw v))
      have ha : 0 ≤ 1 - 2 * p u := by linarith [hp1 u]
      have hb : 0 ≤ 1 - 2 * p v := by linarith [hp1 v]
      simp only [hg]
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((1 - 2 * p u) - (1 - 2 * p v)))]
    · simp [adj, huv]
  have hsym : ∑ u, ∑ v, adj G u v * w u * w v * ((g u + g v) / 2) =
      ∑ v, w v * g v * ∑ u ∈ G.neighborFinset v, w u := by
    have h1 : ∑ u, ∑ v, adj G u v * w u * w v * ((g u + g v) / 2) =
        (bil G (fun x => w x * g x) w + bil G w (fun x => w x * g x)) / 2 := by
      unfold bil
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun v _ => by ring
    rw [h1, bil_comm G w, bil_eq_sum_nbr]
    ring
  have hlow := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hpair u v
  rw [hsym] at hlow
  rw [hE]
  have htarget : ∑ v, w v * (D * (1 - p v) ^ 3 - (∑ u ∈ G.neighborFinset v, w u) * (1 - 2 * p v) ^ 3)
      = D * ∑ v, w v * (1 - p v) ^ 3 - ∑ v, w v * g v * ∑ u ∈ G.neighborFinset v, w u := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by simp only [hg]; ring
  rw [htarget]
  linarith

end Average

/-! ## The random set of note 192 §2 -/

section Root

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `d_v = w(N(v))`. -/
noncomputable def nbrW (w : V → ℝ) (v : V) : ℝ := ∑ u ∈ G.neighborFinset v, w u

/-- `p_v = min(d_v, 1/2)`. -/
noncomputable def keepP (w : V → ℝ) (v : V) : ℝ := min (nbrW G w v) (1 / 2)

/-- The retention probability `p_v/d_v` (`0` when `d_v = 0`). -/
noncomputable def keepQ (w : V → ℝ) (v : V) : ℝ := keepP G w v / nbrW G w v

/-- Law of `(r, S)`: root `r ~ w`, independent coins `S v` with `P(S v) = p_v/d_v`. -/
noncomputable def rootμ (w : V → ℝ) (ω : V × (V → Bool)) : ℝ :=
  w ω.1 * ∏ v, (if ω.2 v then keepQ G w v else 1 - keepQ G w v)

/-- The random set `I = {v ∈ N(r) : S v}`. -/
def rootI (ω : V × (V → Bool)) : Finset V := univ.filter fun v => G.Adj ω.1 v ∧ ω.2 v = true

variable {G}

theorem nbrW_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) : 0 ≤ nbrW G w v :=
  sum_nonneg fun u _ => hw u

theorem keepQ_bounds {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) :
    0 ≤ keepQ G w v ∧ keepQ G w v ≤ 1 := by
  rcases (nbrW_nonneg (G := G) hw v).eq_or_lt with h | h
  · simp [keepQ, ← h]
  · refine ⟨div_nonneg (le_min (nbrW_nonneg hw v) (by norm_num)) h.le, ?_⟩
    exact (div_le_one h).2 (min_le_left _ _)

theorem nbrW_mul_keepQ {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) :
    nbrW G w v * keepQ G w v = keepP G w v := by
  rcases (nbrW_nonneg (G := G) hw v).eq_or_lt with h | h
  · simp [keepQ, keepP, ← h]
  · unfold keepQ; field_simp

theorem keepP_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) : 0 ≤ keepP G w v :=
  le_min (nbrW_nonneg hw v) (by norm_num)

theorem keepP_le_half (w : V → ℝ) (v : V) : keepP G w v ≤ 1 / 2 := min_le_right _ _

theorem sum_pi_bool (f : V → Bool → ℝ) :
    ∑ S : V → Bool, ∏ v, f v (S v) = ∏ v, (f v true + f v false) := by
  rw [← Fintype.prod_sum]; simp [Fintype.sum_bool]

theorem rootμ_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (ω : V × (V → Bool)) : 0 ≤ rootμ G w ω := by
  refine mul_nonneg (hw _) (prod_nonneg fun v _ => ?_)
  have := keepQ_bounds (G := G) hw v
  split_ifs <;> linarith

theorem rootμ_sum {w : V → ℝ} (hw1 : ∑ v, w v = 1) : ∑ ω, rootμ G w ω = 1 := by
  let g : V → Bool → ℝ := fun x b => if b then keepQ G w x else 1 - keepQ G w x
  have h := sum_pi_bool g
  have h1 : ∏ v, (g v true + g v false) = 1 := prod_eq_one fun v _ => by simp [g]
  rw [h1] at h
  simp only [g] at h
  simp only [rootμ, Fintype.sum_prod_type, ← mul_sum]
  simp only [h, mul_one]; exact hw1

theorem coin_marg (q : V → ℝ) (v : V) :
    ∑ S : V → Bool, (∏ x, (if S x then q x else 1 - q x)) * (if S v then 1 else 0) = q v := by
  let g : V → Bool → ℝ := fun x b =>
    (if b then q x else 1 - q x) * (if x = v then (if b then 1 else 0) else 1)
  have e : ∀ S : V → Bool, (∏ x, (if S x then q x else 1 - q x)) * (if S v then 1 else 0) =
      ∏ x, g x (S x) := by
    intro S
    simp only [g]
    rw [prod_mul_distrib, prod_ite_eq' univ v (fun x => if S x then (1 : ℝ) else 0)]
    simp
  rw [sum_congr rfl fun S _ => e S, sum_pi_bool g]
  have e2 : ∀ x, g x true + g x false = if x = v then q v else 1 := by
    intro x
    by_cases hx : x = v
    · subst hx; simp [g]
    · simp [g, hx]
  rw [prod_congr rfl fun x _ => e2 x, prod_ite_eq']
  simp

theorem rootμ_marg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) :
    ∑ ω, rootμ G w ω * (if v ∈ rootI G ω then 1 else 0) = keepP G w v := by
  have e : ∀ (r : V) (S : V → Bool), rootμ G w (r, S) * (if v ∈ rootI G (r, S) then 1 else 0) =
      (w r * (if G.Adj r v then 1 else 0)) *
        ((∏ x, (if S x then keepQ G w x else 1 - keepQ G w x)) * (if S v then 1 else 0)) := by
    intro r S
    simp only [rootμ, rootI, mem_filter, mem_univ, true_and]
    by_cases h1 : G.Adj r v <;> by_cases h2 : S v = true <;> simp [h1, h2]
  rw [Fintype.sum_prod_type]
  simp only [e, ← mul_sum, coin_marg]
  rw [← sum_mul, ← nbrW_mul_keepQ hw v]
  congr 1
  rw [nbrW, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  exact sum_congr rfl fun r _ => by
    by_cases h : G.Adj r v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v r := fun h' => h h'.symm
      simp [h, h']

theorem rootI_disj (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (ω : V × (V → Bool))
    (u v : V) (huv : G.Adj u v) (hu : u ∈ rootI G ω) : v ∉ rootI G ω := by
  simp only [rootI, mem_filter, mem_univ, true_and] at hu ⊢
  exact fun hv => htf ω.1 u v hu.1 huv hv.1

end Root

/-! ## Tangent line and the theorem -/

/-- `L_D(s) = D(1−p)³ − s(1−2p)³`, `p = min(s, 1/2)`, lies above its tangent at `s = D` for
`0 ≤ D ≤ 1/5` and `s ≥ 0` (note 192 §2; remainder `(s − D)²·[8s² + (15D−12)s + 22D² − 21D + 6]`). -/
theorem tangent_le {D s : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 5) (hs : 0 ≤ s) :
    D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 + (29 * D ^ 3 - 30 * D ^ 2 + 9 * D - 1) * (s - D) ≤
      D * (1 - min s (1 / 2)) ^ 3 - s * (1 - 2 * min s (1 / 2)) ^ 3 := by
  have low : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 + (29 * D ^ 3 - 30 * D ^ 2 + 9 * D - 1) * (t - D) ≤
        D * (1 - t) ^ 3 - t * (1 - 2 * t) ^ 3 := by
    intro t ht0 ht1
    have hB : 0 ≤ 8 * t ^ 2 + (15 * D - 12) * t + 22 * D ^ 2 - 21 * D + 6 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t) (by linarith : (0 : ℝ) ≤ 8 - 15 * D - 8 * t),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 - D) (by linarith : (0 : ℝ) ≤ 4 / 11 - D)]
    have hid : D * (1 - t) ^ 3 - t * (1 - 2 * t) ^ 3 -
        (D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 + (29 * D ^ 3 - 30 * D ^ 2 + 9 * D - 1) * (t - D)) =
        (t - D) ^ 2 * (8 * t ^ 2 + (15 * D - 12) * t + 22 * D ^ 2 - 21 * D + 6) := by ring
    nlinarith [mul_nonneg (sq_nonneg (t - D)) hB]
  rcases le_total s (1 / 2) with h | h
  · rw [min_eq_left h]; exact low s hs h
  · rw [min_eq_right h]
    have h1 := low (1 / 2) (by norm_num) le_rfl
    have hslope : 29 * D ^ 3 - 30 * D ^ 2 + 9 * D - 1 ≤ 0 := by
      nlinarith [sq_nonneg (D - 45 / 242), mul_nonneg (sq_nonneg D) (by linarith : (0 : ℝ) ≤ 1 / 5 - D)]
    nlinarith [mul_nonneg (neg_nonneg.2 hslope) (by linarith : (0 : ℝ) ≤ s - 1 / 2)]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `E P(A) ≥ D²(3 − 9D + 7D²)`: for `D ≤ 1/5` some set `A` has this score (note 192 §2). -/
theorem exists_score_ge_poly (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hD : avgDeg G w ≤ 1 / 5) :
    ∃ A : Finset V, avgDeg G w ^ 2 * (3 - 9 * avgDeg G w + 7 * avgDeg G w ^ 2) ≤ score G w A := by
  obtain ⟨A, hA⟩ := exists_score_ge G w hw (rootμ G w) (rootμ_nonneg hw) (rootμ_sum hw1)
    (rootI G) (keepP G w) (rootμ_marg hw) (keepP_nonneg hw) (keepP_le_half w) (rootI_disj htf)
  refine ⟨A, le_trans ?_ hA⟩
  have hD0 : 0 ≤ avgDeg G w := bil_nonneg G hw hw
  set D := avgDeg G w
  set c := 29 * D ^ 3 - 30 * D ^ 2 + 9 * D - 1
  have hterm : ∀ v, w v * (D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 + c * (nbrW G w v - D)) ≤
      w v * (D * (1 - keepP G w v) ^ 3 - (∑ u ∈ G.neighborFinset v, w u) * (1 - 2 * keepP G w v) ^ 3) :=
    fun v => mul_le_mul_of_nonneg_left (tangent_le hD0 hD (nbrW_nonneg hw v)) (hw v)
  have hsum := sum_le_sum fun v (_ : v ∈ univ) => hterm v
  have hdeg : ∑ v, w v * nbrW G w v = D := by
    simp only [D, avgDeg, bil_eq_sum_nbr, nbrW]
  have hlhs : ∑ v, w v * (D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 + c * (nbrW G w v - D)) =
      D ^ 2 * (3 - 9 * D + 7 * D ^ 2) := by
    have e : ∀ v, w v * (D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 + c * (nbrW G w v - D)) =
        (D * (1 - D) ^ 3 - D * (1 - 2 * D) ^ 3 - c * D) * w v + c * (w v * nbrW G w v) := by
      intro v; ring
    rw [sum_congr rfl fun v _ => e v, sum_add_distrib, ← mul_sum, ← mul_sum, hw1, hdeg]
    ring
  linarith

/-- **Average-degree theorem (note 192, refereed in note 191 §1).** For every triangle-free `G`
and probability weighting `w`, if `D = Σ_v w_v d_v ≤ (18 − √163)/28 ≈ 0.18689` then
`β(G, w, 1/2) ≤ 1/50`. -/
theorem avg_degree_theorem (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hD : avgDeg G w ≤ (18 - Real.sqrt 163) / 28) : beta G w (1 / 2) ≤ 1 / 50 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 163 by norm_num)
  have hs0 := Real.sqrt_nonneg 163
  have hs1 : 62 / 5 ≤ Real.sqrt 163 := by nlinarith
  have hD0 : 0 ≤ avgDeg G w := bil_nonneg G hw hw
  have hD5 : avgDeg G w ≤ 1 / 5 := by linarith
  obtain ⟨A, hA⟩ := exists_score_ge_poly htf hw hw1 hD5
  refine beta_le_of_score G hw hw1 A (le_trans ?_ hA)
  have hq : 0 ≤ 112 * avgDeg G w ^ 2 - 144 * avgDeg G w + 23 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (18 - Real.sqrt 163) / 28 - avgDeg G w)
      (by linarith : (0 : ℝ) ≤ (18 + Real.sqrt 163) / 28 - avgDeg G w)]
  nlinarith [mul_nonneg (sq_nonneg (avgDeg G w)) hq]

end E128

#print axioms E128.criterion
#print axioms E128.beta_le_of_score
#print axioms E128.beta_le_of_score_quant
#print axioms E128.exists_score_ge
#print axioms E128.tangent_le
#print axioms E128.avg_degree_theorem
