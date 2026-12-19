import E128.SRLemma
import E128.SixLabel

/-!
# Phase 10: the row proposition of note 218b

For a set `A` with `a = w(A)`, `h = B(w|_A, w)`, `b = B(w|_A, w|_A)` and `m = 2a − 1`, the
conditional expectation (given the roots) of the row function

`L(U, V, e) = U(1−V)e + s(d₀U − Ue) − α − β(U + V − 1) − γ(2U − 1)(2V − 1)`

is `T_s − (α + βm + γm²)` with `T_s = (h − b) + s(d₀a − h)` (`inner_SR`). The row proposition
(`row_T_le`, note 218b §2) bounds `T_s ≤ g_s(m; d₀)`, the bound function `gfun` with the weights
`(c_P, c_N)` of `cPNR`, whenever `β > 1/50`, `D ≤ d₀ ≤ 1/5`, `s ∈ {1, −1, 0}`, and the flags
`u_A`, `u_C` are backed by three roots whose neighbourhoods cover `A` resp. `Aᶜ`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.SR

/-- The weights `(c_P, c_N)` of note 218b §2. -/
noncomputable def cPNR (s : ℤ) (uA uC : ℝ) : ℝ × ℝ :=
  if s = 1 then (1, uC) else if s = -1 then (uA, 1) else ((1 + uA) / 2, (1 + uC) / 2)

noncomputable def b2r (f : Bool) : ℝ := if f then 1 else 0

theorem cPNR_one (uA uC : ℝ) : cPNR 1 uA uC = (1, uC) := if_pos rfl

theorem cPNR_neg (uA uC : ℝ) : cPNR (-1) uA uC = (uA, 1) := by
  unfold cPNR; rw [if_neg (by decide), if_pos rfl]

theorem cPNR_zero (uA uC : ℝ) : cPNR 0 uA uC = ((1 + uA) / 2, (1 + uC) / 2) := by
  unfold cPNR; rw [if_neg (by decide), if_neg (by decide)]

/-- `T_s = (h − b) + s(d₀a − h)`. -/
noncomputable def Tv (s : ℤ) (d0 a h b : ℝ) : ℝ := (h - b) + (s : ℝ) * (d0 * a - h)

/-- The row function over `ℝ`. -/
noncomputable def LnR (d0 : ℝ) (s : ℤ) (al be ga U V e : ℝ) : ℝ :=
  U * (1 - V) * e + (s : ℝ) * (d0 * U - U * e) - al - be * (U + V - 1) - ga * ((2 * U - 1) * (2 * V - 1))

theorem alg_T {D d0 sh a PH PL G2v G3v u : ℝ} (hD : D ≤ d0) (ha0 : 0 ≤ a) (hash : a ≤ sh)
    (hH : PH ≤ D * sh - 4 / 25 * sh ^ 2 - G2v)
    (hL : PL ≤ D * sh - 4 / 25 * sh ^ 2 - (u * G2v + (1 - u) * G3v)) :
    PH + (d0 - D) * a ≤ d0 * sh - 4 / 25 * sh ^ 2 - (1 * G2v + (1 - 1) * G3v) ∧
    PL - (d0 - D) * a ≤ d0 * sh - 4 / 25 * sh ^ 2 - (u * G2v + (1 - u) * G3v) ∧
    PL + (d0 - D) * a ≤ d0 * sh - 4 / 25 * sh ^ 2 - (u * G2v + (1 - u) * G3v) ∧
    PH - (d0 - D) * a ≤ d0 * sh - 4 / 25 * sh ^ 2 - (1 * G2v + (1 - 1) * G3v) ∧
    (PH + PL) / 2 ≤ d0 * sh - 4 / 25 * sh ^ 2 - ((1 + u) / 2 * G2v + (1 - (1 + u) / 2) * G3v) := by
  have h1 : 0 ≤ (d0 - D) * a := mul_nonneg (by linarith) ha0
  have h2 : (d0 - D) * a ≤ (d0 - D) * sh := mul_le_mul_of_nonneg_left hash (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Three vertices whose neighbourhoods cover `S`. -/
def FlagH (S : Finset V) : Prop := ∃ x1 x2 x3 : V, ∀ v ∈ S, G.Adj x1 v ∨ G.Adj x2 v ∨ G.Adj x3 v

/-- **Conditional expectation of a row of note 218b** given the roots. -/
theorem inner_SR {w : V → ℝ} (hw1 : ∑ v, w v = 1) (A : Finset V) (d0 al be ga : ℝ) (s : ℤ) :
    ∑ u, w u * ∑ v, w v *
      LnR d0 s al be ga (if u ∈ A then 1 else 0) (if v ∈ A then 1 else 0) (adj G u v) =
      Tv s d0 (∑ v ∈ A, w v) (bil G (restrictW w A) w) (bil G (restrictW w A) (restrictW w A)) -
        (al + be * (2 * ∑ v ∈ A, w v - 1) + ga * (2 * ∑ v ∈ A, w v - 1) ^ 2) := by
  set I : V → ℝ := fun u => if u ∈ A then 1 else 0 with hI
  have hrw : restrictW w A = fun u => w u * I u := by
    funext u; simp only [restrictW, hI]; split_ifs <;> simp
  have ha : ∑ v ∈ A, w v = ∑ v, w v * I v := by
    simp only [hI, mul_ite, mul_one, mul_zero]; rw [sum_ite_mem, univ_inter]
  have hpt : ∀ u v, w u * (w v * LnR d0 s al be ga (I u) (I v) (adj G u v)) =
      (1 - (s : ℝ)) * (adj G u v * (w u * I u) * w v) - adj G u v * (w u * I u) * (w v * I v)
        + (s : ℝ) * d0 * ((w u * I u) * w v) - (al - be) * (w u * w v)
        - be * ((w u * I u) * w v) - be * (w u * (w v * I v))
        - ga * ((w u * (2 * I u - 1)) * (w v * (2 * I v - 1))) := by
    intro u v; simp only [LnR]; ring
  have hS1 : ∑ u, ∑ v, adj G u v * (w u * I u) * w v = bil G (restrictW w A) w := by
    rw [hrw]; rfl
  have hS2 : ∑ u, ∑ v, adj G u v * (w u * I u) * (w v * I v) =
      bil G (restrictW w A) (restrictW w A) := by rw [hrw]; rfl
  have hS3 : ∑ u, ∑ v, (w u * I u) * w v = ∑ v ∈ A, w v := by
    rw [← sum_mul_sum, hw1, mul_one, ha]
  have hS3' : ∑ u, ∑ v, w u * (w v * I v) = ∑ v ∈ A, w v := by
    rw [← sum_mul_sum, hw1, one_mul, ha]
  have hS4 : ∑ u, ∑ v, w u * w v = 1 := by rw [← sum_mul_sum, hw1, one_mul]
  have hlin : ∑ v, w v * (2 * I v - 1) = 2 * ∑ v ∈ A, w v - 1 := by
    rw [ha]; simp only [mul_sub, mul_one, sum_sub_distrib, hw1, mul_left_comm _ (2 : ℝ), ← mul_sum]
  have hS5 : ∑ u, ∑ v, (w u * (2 * I u - 1)) * (w v * (2 * I v - 1)) = (2 * ∑ v ∈ A, w v - 1) ^ 2 := by
    rw [← sum_mul_sum, hlin, sq]
  calc ∑ u, w u * ∑ v, w v * LnR d0 s al be ga (I u) (I v) (adj G u v)
      = ∑ u, ∑ v, w u * (w v * LnR d0 s al be ga (I u) (I v) (adj G u v)) := by simp only [mul_sum]
    _ = ∑ u, ∑ v, ((1 - (s : ℝ)) * (adj G u v * (w u * I u) * w v) -
          adj G u v * (w u * I u) * (w v * I v)
          + (s : ℝ) * d0 * ((w u * I u) * w v) - (al - be) * (w u * w v)
          - be * ((w u * I u) * w v) - be * (w u * (w v * I v))
          - ga * ((w u * (2 * I u - 1)) * (w v * (2 * I v - 1)))) := by simp only [hpt]
    _ = (1 - (s : ℝ)) * ∑ u, ∑ v, adj G u v * (w u * I u) * w v
          - ∑ u, ∑ v, adj G u v * (w u * I u) * (w v * I v)
          + (s : ℝ) * d0 * ∑ u, ∑ v, (w u * I u) * w v - (al - be) * ∑ u, ∑ v, w u * w v
          - be * ∑ u, ∑ v, (w u * I u) * w v - be * ∑ u, ∑ v, w u * (w v * I v)
          - ga * ∑ u, ∑ v, (w u * (2 * I u - 1)) * (w v * (2 * I v - 1)) := by
        simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
    _ = _ := by
        rw [hS1, hS2, hS3, hS3', hS4, hS5]; unfold Tv; ring

section Rows

variable {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

include hw hw1 hβ htf in
/-- Lemma 1 and Lemma 2 of note 218b for a heavy side `S` with flag `f`. -/
theorem side_bounds (hD5 : avgDeg G w ≤ 1 / 5) (S : Finset V) (hs : 1 / 2 ≤ ∑ v ∈ S, w v)
    (f : Bool) (hf : f = true → FlagH G S) :
    score G w S ≤ baseF (avgDeg G w) (∑ v ∈ S, w v - 1 / 2) - G2 (∑ v ∈ S, w v - 1 / 2) ∧
      score G w Sᶜ ≤ baseF (avgDeg G w) (∑ v ∈ S, w v - 1 / 2) -
        (b2r f * G2 (∑ v ∈ S, w v - 1 / 2) + (1 - b2r f) * G3 (∑ v ∈ S, w v - 1 / 2)) := by
  cases f
  · refine ⟨heavy_score G hw hw1 hβ htf S hs, ?_⟩
    have h := light_score G hw hw1 hβ htf S hs
    have e : b2r false = 0 := by simp [b2r]
    rw [e]; linarith
  · obtain ⟨x1, x2, x3, hc⟩ := hf rfl
    obtain ⟨h1, h2⟩ := indep_corr G hw hw1 hβ htf hD5 S hs x1 x2 x3 hc
    have e : b2r true = 1 := by simp [b2r]
    refine ⟨h1, ?_⟩
    rw [e]; linarith

include hw hw1 hβ htf in
/-- **The row proposition of note 218b**: `T_s ≤ g_s(m; d₀)`. -/
theorem row_T_le {d0 : ℝ} (hD : avgDeg G w ≤ d0) (hd5 : d0 ≤ 1 / 5) (A : Finset V) {s : ℤ}
    (hs : s = 1 ∨ s = -1 ∨ s = 0) (fA fC : Bool) (hfA : fA = true → FlagH G A)
    (hfC : fC = true → FlagH G Aᶜ) :
    Tv s d0 (∑ v ∈ A, w v) (bil G (restrictW w A) w) (bil G (restrictW w A) (restrictW w A)) ≤
      gfun d0 (cPNR s (b2r fA) (b2r fC)).1 (cPNR s (b2r fA) (b2r fC)).2 (2 * ∑ v ∈ A, w v - 1) := by
  have hD5 : avgDeg G w ≤ 1 / 5 := hD.trans hd5
  have ha0 : 0 ≤ ∑ v ∈ A, w v := sum_nonneg fun v _ => hw v
  have hPA : score G w A = avgDeg G w * ∑ v ∈ A, w v - bil G (restrictW w A) (restrictW w A) := by
    unfold score; rw [bil_self]
  have hPC := E128.Six.score_compl G hw1 A
  by_cases hha : 1 / 2 ≤ ∑ v ∈ A, w v
  · obtain ⟨hH, hL⟩ := side_bounds G hw hw1 hβ htf hD5 A hha fA hfA
    have hm : 0 ≤ 2 * ∑ v ∈ A, w v - 1 := by linarith
    unfold gfun
    rw [if_pos hm, show (2 * ∑ v ∈ A, w v - 1) / 2 = ∑ v ∈ A, w v - 1 / 2 by ring]
    unfold baseF at hH hL
    unfold gB baseF
    obtain ⟨k1, k2, -, -, k5⟩ := alg_T (d0 := d0) (u := b2r fA) hD ha0 (by linarith) hH hL
    unfold Tv
    rcases hs with rfl | rfl | rfl
    · simp only [cPNR_one]; push_cast; linarith
    · simp only [cPNR_neg]; push_cast; linarith
    · simp only [cPNR_zero]; push_cast; linarith
  · push Not at hha
    have hc : 1 / 2 ≤ ∑ v ∈ Aᶜ, w v := by rw [sum_compl_eq hw1]; linarith
    obtain ⟨hH, hL⟩ := side_bounds G hw hw1 hβ htf hD5 Aᶜ hc fC hfC
    rw [compl_compl] at hL
    rw [sum_compl_eq hw1] at hH hL
    have hm : ¬ 0 ≤ 2 * ∑ v ∈ A, w v - 1 := by linarith
    unfold gfun
    rw [if_neg hm, show -(2 * ∑ v ∈ A, w v - 1) / 2 = 1 - ∑ v ∈ A, w v - 1 / 2 by ring]
    unfold baseF at hH hL
    unfold gB baseF
    obtain ⟨-, -, k3, k4, k5⟩ := alg_T (d0 := d0) (u := b2r fC) hD ha0 (by linarith) hH hL
    unfold Tv
    rcases hs with rfl | rfl | rfl
    · simp only [cPNR_one]; push_cast; linarith
    · simp only [cPNR_neg]; push_cast; linarith
    · simp only [cPNR_zero]; push_cast; linarith

end Rows

end E128.SR
