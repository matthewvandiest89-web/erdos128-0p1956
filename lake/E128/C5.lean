import E128.IndepFill

/-!
# Phase 3, P2: the C5 lemma (note 60 §3, Theorem C5)

`C5` is Mathlib's `SimpleGraph.cycleGraph 5` on `Fin 5` (`i ~ j` iff `i - j = ±1` in `Fin 5`).
For `w ≥ 0` with `Σw = 1`:

  `β(C5, w, 1/2) ≤ 1/50`                                                    (`c5_lemma`),

and, when `β > 0`, the quantitative form `β ≤ 1/50 − (1/10) Σ_i (p_i − 2/5)²` with
`p_i = w_{i−1} + w_{i+1}` (`c5_lemma_quant`).

Proof (note 60 §3). `N(i) = {i−1, i+1}` is independent with weight `p_i`, and `Σ p_i = 2`. If some
`p_i ≥ 1/2`, then `β ≤ 0` (independent half). Otherwise the ten pieces `(N(i), i+2)` and
`(N(i), i−2)`
(fill the rest of the mass `r_i = 1/2 − p_i` from the single vertex `i ± 2`, which sees only
`i ± 1` inside `N(i)`) are valid, because `p_i + w_{i+2} = 1 − p_{i−1} > 1/2` and
`p_i + w_{i−2} = 1 − p_{i+1} > 1/2`; they cost `r_i w_{i+1}` and `r_i w_{i−1}`. Averaging,
`10 β ≤ Σ_i (1/2 − p_i) p_i = 1 − Σ p_i² ≤ 1 − 4/5`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

/-- The 5-cycle (Mathlib's `cycleGraph 5`). -/
abbrev C5 : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

/-- One piece `({a, b}, u)` of the C5 average: `{a, b}` independent, `u ∉ {a, b}` adjacent to
exactly
`n` inside `{a, b}`, and `w_a + w_b ≤ 1/2 ≤ w_a + w_b + w_u`. Then
`β(C5, w, 1/2) ≤ (1/2 − w_a − w_b)·w_n`. -/
theorem c5_piece {w : Fin 5 → ℝ} (hw : ∀ v, 0 ≤ w v) (a b u n : Fin 5) (hab : a ≠ b)
    (hI : ∀ x ∈ ({a, b} : Finset (Fin 5)), ∀ y ∈ ({a, b} : Finset (Fin 5)), ¬ C5.Adj x y)
    (hu : u ∉ ({a, b} : Finset (Fin 5)))
    (hfilt : ({a, b} : Finset (Fin 5)).filter (C5.Adj u) = {n})
    (h1 : w a + w b ≤ 1 / 2) (h2 : 1 / 2 ≤ w a + w b + w u) :
    beta C5 w (1 / 2) ≤ (1 / 2 - (w a + w b)) * w n := by
  have hsum : ∑ v ∈ ({a, b} : Finset (Fin 5)), w v = w a + w b := sum_pair hab
  have h := beta_le_fill C5 hw (J := {u}) (disjoint_singleton_right.2 hu) hI
    (fun x hx y hy hxy => by
      rw [mem_singleton] at hx hy; subst hx; subst hy; exact C5.irrefl hxy)
    (s := 1 / 2) (M := w n) (by rw [hsum]; exact h1) (by rw [hsum, sum_singleton]; exact h2)
    (fun x hx => by rw [mem_singleton.1 hx, hfilt, sum_singleton])
  rwa [hsum] at h

/-- The ten pieces averaged: if every `p_i = w_{i−1} + w_{i+1}` is `< 1/2`, then
`10 β(C5, w, 1/2) ≤ Σ_i (1/2 − p_i) p_i`. -/
theorem c5_ten {w : Fin 5 → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (h0 : w 4 + w 1 < 1 / 2) (h1 : w 0 + w 2 < 1 / 2) (h2 : w 1 + w 3 < 1 / 2)
    (h3 : w 2 + w 4 < 1 / 2) (h4 : w 3 + w 0 < 1 / 2) :
    10 * beta C5 w (1 / 2) ≤ (1 / 2 - (w 4 + w 1)) * (w 4 + w 1)
      + (1 / 2 - (w 0 + w 2)) * (w 0 + w 2) + (1 / 2 - (w 1 + w 3)) * (w 1 + w 3)
      + (1 / 2 - (w 2 + w 4)) * (w 2 + w 4) + (1 / 2 - (w 3 + w 0)) * (w 3 + w 0) := by
  rw [Fin.sum_univ_five] at hw1
  -- i = 0: N(0) = {4, 1}; pieces (N(0), 2) and (N(0), 3)
  have f01 := c5_piece hw 4 1 2 1 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  have f02 := c5_piece hw 4 1 3 4 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  -- i = 1: N(1) = {0, 2}
  have f11 := c5_piece hw 0 2 3 2 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  have f12 := c5_piece hw 0 2 4 0 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  -- i = 2: N(2) = {1, 3}
  have f21 := c5_piece hw 1 3 4 3 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  have f22 := c5_piece hw 1 3 0 1 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  -- i = 3: N(3) = {2, 4}
  have f31 := c5_piece hw 2 4 0 4 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  have f32 := c5_piece hw 2 4 1 2 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  -- i = 4: N(4) = {3, 0}
  have f41 := c5_piece hw 3 0 1 0 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  have f42 := c5_piece hw 3 0 2 3 (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith)
  linarith

/-- If some `p_i = w_{i−1} + w_{i+1}` is `≥ 1/2`, then `β(C5, w, 1/2) ≤ 0`. -/
theorem c5_big {w : Fin 5 → ℝ} (hw : ∀ v, 0 ≤ w v)
    (h : 1 / 2 ≤ w 4 + w 1 ∨ 1 / 2 ≤ w 0 + w 2 ∨ 1 / 2 ≤ w 1 + w 3 ∨ 1 / 2 ≤ w 2 + w 4 ∨
      1 / 2 ≤ w 3 + w 0) : beta C5 w (1 / 2) ≤ 0 := by
  rcases h with h | h | h | h | h
  · exact beta_le_zero_of_indep C5 hw (I := {4, 1}) (by decide) (by norm_num)
      (by rw [sum_pair (by decide)]; exact h)
  · exact beta_le_zero_of_indep C5 hw (I := {0, 2}) (by decide) (by norm_num)
      (by rw [sum_pair (by decide)]; exact h)
  · exact beta_le_zero_of_indep C5 hw (I := {1, 3}) (by decide) (by norm_num)
      (by rw [sum_pair (by decide)]; exact h)
  · exact beta_le_zero_of_indep C5 hw (I := {2, 4}) (by decide) (by norm_num)
      (by rw [sum_pair (by decide)]; exact h)
  · exact beta_le_zero_of_indep C5 hw (I := {3, 0}) (by decide) (by norm_num)
      (by rw [sum_pair (by decide)]; exact h)

/-- **P2 (the C5 lemma; note 60 §3, Theorem C5).** For every `w ≥ 0` on `C5` with `Σw = 1`,
`β(C5, w, 1/2) ≤ 1/50`. -/
theorem c5_lemma {w : Fin 5 → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) :
    beta C5 w (1 / 2) ≤ 1 / 50 := by
  by_cases hbig : 1 / 2 ≤ w 4 + w 1 ∨ 1 / 2 ≤ w 0 + w 2 ∨ 1 / 2 ≤ w 1 + w 3 ∨
      1 / 2 ≤ w 2 + w 4 ∨ 1 / 2 ≤ w 3 + w 0
  · linarith [c5_big hw hbig]
  · simp only [not_or, not_le] at hbig
    obtain ⟨h0, h1, h2, h3, h4⟩ := hbig
    have hten := c5_ten hw hw1 h0 h1 h2 h3 h4
    rw [Fin.sum_univ_five] at hw1
    nlinarith [sq_nonneg (w 4 + w 1 - 2 / 5), sq_nonneg (w 0 + w 2 - 2 / 5),
      sq_nonneg (w 1 + w 3 - 2 / 5), sq_nonneg (w 2 + w 4 - 2 / 5), sq_nonneg (w 3 + w 0 - 2 / 5)]

/-- **P2, quantitative form (note 60, Theorem C5).** If `β(C5, w, 1/2) > 0`, then
`β ≤ 1/50 − (1/10) Σ_i (p_i − 2/5)²`, `p_i = w_{i−1} + w_{i+1}`. -/
theorem c5_lemma_quant {w : Fin 5 → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hpos : 0 < beta C5 w (1 / 2)) :
    beta C5 w (1 / 2) ≤ 1 / 50 - (1 / 10) * ((w 4 + w 1 - 2 / 5) ^ 2 + (w 0 + w 2 - 2 / 5) ^ 2
      + (w 1 + w 3 - 2 / 5) ^ 2 + (w 2 + w 4 - 2 / 5) ^ 2 + (w 3 + w 0 - 2 / 5) ^ 2) := by
  by_cases hbig : 1 / 2 ≤ w 4 + w 1 ∨ 1 / 2 ≤ w 0 + w 2 ∨ 1 / 2 ≤ w 1 + w 3 ∨
      1 / 2 ≤ w 2 + w 4 ∨ 1 / 2 ≤ w 3 + w 0
  · linarith [c5_big hw hbig]
  · simp only [not_or, not_le] at hbig
    obtain ⟨h0, h1, h2, h3, h4⟩ := hbig
    have hten := c5_ten hw hw1 h0 h1 h2 h3 h4
    rw [Fin.sum_univ_five] at hw1
    nlinarith

end E128

#print axioms E128.c5_piece
#print axioms E128.c5_ten
#print axioms E128.c5_lemma
#print axioms E128.c5_lemma_quant
