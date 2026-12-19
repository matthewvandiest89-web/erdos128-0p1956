import E128.SafeHom
import E128.EdgeConcavity

/-!
# Phase 4, T1: sharpness of the C5 and Petersen lemmas

At the uniform weights the upper bounds of phase 3 are attained:

  `β(C5, (1/5)·1, 1/2) = 1/50`        (`c5_sharp`),
  `β(Petersen, (1/10)·1, 1/2) = 1/50`  (`petersen_sharp`).

The upper bounds are `c5_lemma` and `petersen_lemma`. For the lower bounds we take a minimiser `y`
with at most one fractional coordinate (`beta_eq_cost_one_fractional`, note 177 T2). With uniform
weight `c`, every other coordinate is `0` or `c` (`uniform_one_frac`), and the mass equation pins the
fractional value:

* Petersen (`c = 1/10`, mass `1/2 = 5c`): no fractional coordinate is possible, so `y = (1/10)·1_S`
  with `|S| = 5`; `e(y) = e(S)/100`, and every 5-set spans at least 2 edges (`pet_count`).
* C5 (`c = 1/5`, mass `1/2 = 2.5c`): exactly one fractional coordinate, of value `1/10`; so
  `y = n/10` with `n ∈ {0,1,2}⁵`, `Σn = 5`, and `e(y) = Σ_{i} n_i n_{i+1} / 100 ≥ 2/100`
  (`c5_count`).

The two finite counts are checked by `decide +kernel` (kernel evaluation; no extra axiom), over
`Fin 2¹⁰` and `Fin 3⁵`. The edge lists in `cost_petersen`, `cost_c5` are derived from the graph
definitions by `simp` with `decide`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

section Uniform

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem two_valued_of_not_frac {c x : ℝ} (h0 : 0 ≤ x) (hc : x ≤ c) (hn : ¬ (0 < x ∧ x < c)) :
    x = 0 ∨ x = c := by
  by_contra h
  push Not at h
  exact hn ⟨lt_of_le_of_ne h0 (Ne.symm h.1), lt_of_le_of_ne hc h.2⟩

theorem sum_two_valued {c : ℝ} {y : V → ℝ} (X : Finset V) (h : ∀ u ∈ X, y u = 0 ∨ y u = c) :
    ∑ u ∈ X, y u = c * ((X.filter (fun u => y u = c)).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  split_ifs with hyc
  · rw [hyc]; simp
  · rcases h u hu with h0 | h1
    · rw [h0]
    · exact absurd h1 hyc

/-- **A minimiser with at most one fractional coordinate, uniform weights.** If `y` is a feasible
half for the constant weight `c` and mass `s`, with at most one coordinate in `(0, c)`, then
either all coordinates are `0` or `c` and `s = c·k`, or there is exactly one fractional coordinate
`v₀`, `y_{v₀} = s − c·k` for some `k ∈ ℕ`, and all other coordinates are `0` or `c`. -/
theorem uniform_one_frac {c s : ℝ} {y : V → ℝ} (hy : Feasible (fun _ => c) s y)
    (hone : ∀ a b, (0 < y a ∧ y a < c) → (0 < y b ∧ y b < c) → a = b) :
    ((∀ v, y v = 0 ∨ y v = c) ∧ ∃ k : ℕ, s = c * k) ∨
    ∃ v0, (0 < y v0 ∧ y v0 < c) ∧ (∃ k : ℕ, y v0 = s - c * k) ∧
      ∀ u, u ≠ v0 → (y u = 0 ∨ y u = c) := by
  by_cases h : ∃ v0, 0 < y v0 ∧ y v0 < c
  · obtain ⟨v0, hv0⟩ := h
    have hoth : ∀ u, u ≠ v0 → y u = 0 ∨ y u = c := fun u hu =>
      two_valued_of_not_frac (hy.nonneg u) (hy.le_w u) (fun hf => hu (hone u v0 hf hv0))
    right
    refine ⟨v0, hv0, ⟨((univ.erase v0).filter (fun u => y u = c)).card, ?_⟩, hoth⟩
    have hs := hy.sum_eq
    rw [← add_sum_erase _ _ (mem_univ v0),
      sum_two_valued _ (fun u hu => hoth u (ne_of_mem_erase hu))] at hs
    linarith
  · push Not at h
    have hall : ∀ v, y v = 0 ∨ y v = c := fun v =>
      two_valued_of_not_frac (hy.nonneg v) (hy.le_w v)
        (fun hf => absurd hf.2 (not_lt.2 (h v hf.1)))
    left
    refine ⟨hall, (univ.filter (fun u => y u = c)).card, ?_⟩
    rw [← hy.sum_eq, sum_two_valued _ (fun u _ => hall u)]

end Uniform

/-! ## The Petersen graph -/

/-- The 15 edges of the Petersen graph (vertices numbered as in `petSet`). -/
theorem cost_petersen (y : Fin 10 → ℝ) : cost Petersen y = y 0 * y 7 + y 0 * y 8 + y 0 * y 9
    + y 1 * y 5 + y 1 * y 6 + y 1 * y 9 + y 2 * y 4 + y 2 * y 6 + y 2 * y 8 + y 3 * y 4
    + y 3 * y 5 + y 3 * y 7 + y 4 * y 9 + y 5 * y 8 + y 6 * y 7 := by
  rw [cost_eq_half_sum]
  simp (config := {decide := true}) only [Fin.sum_univ_succ, Fin.sum_univ_zero, ite_true,
    ite_false, Fin.isValue, Fin.reduceSucc]
  ring

/-- **Every 5-set of the Petersen graph spans at least 2 edges** (0/1 form, checked by kernel
evaluation over all `2¹⁰` vectors). -/
theorem pet_count : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 2,
    a0.val + a1.val + a2.val + a3.val + a4.val + a5.val + a6.val + a7.val + a8.val + a9.val = 5 →
    2 ≤ a0.val * a7.val + a0.val * a8.val + a0.val * a9.val + a1.val * a5.val + a1.val * a6.val
      + a1.val * a9.val + a2.val * a4.val + a2.val * a6.val + a2.val * a8.val + a3.val * a4.val
      + a3.val * a5.val + a3.val * a7.val + a4.val * a9.val + a5.val * a8.val + a6.val * a7.val := by
  decide +kernel

/-- **T1, Petersen sharpness.** `β(Petersen, (1/10)·1, 1/2) = 1/50`. -/
theorem petersen_sharp : beta Petersen (fun _ => 1 / 10) (1 / 2) = 1 / 50 := by
  apply le_antisymm (petersen_lemma (fun _ => by norm_num) (by norm_num))
  obtain ⟨y, hy, hb, hone⟩ := beta_eq_cost_one_fractional Petersen (w := fun _ => (1 : ℝ) / 10)
    (s := 1 / 2) (fun _ => by norm_num) (by norm_num) (by norm_num)
  rw [hb]
  -- no fractional coordinate: `y ∈ {0, 1/10}¹⁰`
  have hval : ∀ v, y v = 0 ∨ y v = 1 / 10 := by
    rcases uniform_one_frac hy hone with ⟨h, -⟩ | ⟨v0, ⟨h0, h1⟩, ⟨k, hk⟩, -⟩
    · exact h
    · exfalso
      rw [hk] at h0 h1
      have hk1 : 4 < k := by exact_mod_cast (by linarith : (4 : ℝ) < k)
      have hk2 : k < 5 := by exact_mod_cast (by linarith : (k : ℝ) < 5)
      omega
  have hn : ∀ v, ∃ n : Fin 2, y v = (n.val : ℝ) / 10 := fun v => by
    rcases hval v with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  choose n hn using hn
  have hsum := hy.sum_eq
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.reduceSucc, hn] at hsum
  have hN : (n 0).val + (n 1).val + (n 2).val + (n 3).val + (n 4).val + (n 5).val + (n 6).val
      + (n 7).val + (n 8).val + (n 9).val = 5 := by
    have : (((n 0).val + (n 1).val + (n 2).val + (n 3).val + (n 4).val + (n 5).val + (n 6).val
      + (n 7).val + (n 8).val + (n 9).val : ℕ) : ℝ) = 5 := by push_cast; linarith
    exact_mod_cast this
  have key := pet_count (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) (n 9) hN
  have key' : (2 : ℝ) ≤ (((n 0).val * (n 7).val + (n 0).val * (n 8).val + (n 0).val * (n 9).val
      + (n 1).val * (n 5).val + (n 1).val * (n 6).val + (n 1).val * (n 9).val
      + (n 2).val * (n 4).val + (n 2).val * (n 6).val + (n 2).val * (n 8).val
      + (n 3).val * (n 4).val + (n 3).val * (n 5).val + (n 3).val * (n 7).val
      + (n 4).val * (n 9).val + (n 5).val * (n 8).val + (n 6).val * (n 7).val : ℕ) : ℝ) := by
    exact_mod_cast key
  push_cast at key'
  have hc : cost Petersen y = (((n 0).val : ℝ) * (n 7).val + (n 0).val * (n 8).val
      + (n 0).val * (n 9).val + (n 1).val * (n 5).val + (n 1).val * (n 6).val
      + (n 1).val * (n 9).val + (n 2).val * (n 4).val + (n 2).val * (n 6).val
      + (n 2).val * (n 8).val + (n 3).val * (n 4).val + (n 3).val * (n 5).val
      + (n 3).val * (n 7).val + (n 4).val * (n 9).val + (n 5).val * (n 8).val
      + (n 6).val * (n 7).val) / 100 := by
    rw [cost_petersen]; simp only [hn]; ring
  rw [hc]; linarith

/-! ## The 5-cycle -/

theorem cost_c5 (y : Fin 5 → ℝ) :
    cost C5 y = y 0 * y 1 + y 1 * y 2 + y 2 * y 3 + y 3 * y 4 + y 4 * y 0 := by
  rw [cost_eq_half_sum]
  simp (config := {decide := true}) only [Fin.sum_univ_succ, Fin.sum_univ_zero, ite_true,
    ite_false, Fin.isValue, Fin.reduceSucc]
  ring

/-- **The C5 count**: for `n ∈ {0,1,2}⁵` with `Σn = 5`, `Σ_i n_i n_{i+1} ≥ 2` (kernel evaluation
over all `3⁵` vectors). -/
theorem c5_count : ∀ a0 a1 a2 a3 a4 : Fin 3,
    a0.val + a1.val + a2.val + a3.val + a4.val = 5 →
    2 ≤ a0.val * a1.val + a1.val * a2.val + a2.val * a3.val + a3.val * a4.val + a4.val * a0.val := by
  decide +kernel

/-- **T1, C5 sharpness.** `β(C5, (1/5)·1, 1/2) = 1/50`. -/
theorem c5_sharp : beta C5 (fun _ => 1 / 5) (1 / 2) = 1 / 50 := by
  apply le_antisymm (c5_lemma (fun _ => by norm_num) (by norm_num))
  obtain ⟨y, hy, hb, hone⟩ := beta_eq_cost_one_fractional C5 (w := fun _ => (1 : ℝ) / 5)
    (s := 1 / 2) (fun _ => by norm_num) (by norm_num) (by norm_num)
  rw [hb]
  -- exactly one fractional coordinate, of value `1/10`: `y ∈ {0, 1/10, 1/5}⁵`
  have hval : ∀ v, y v = 0 ∨ y v = 1 / 10 ∨ y v = 1 / 5 := by
    rcases uniform_one_frac hy hone with ⟨-, k, hk⟩ | ⟨v0, ⟨h0, h1⟩, ⟨k, hk⟩, hoth⟩
    · exfalso
      have : k * 2 = 5 := by exact_mod_cast (by linarith : (k : ℝ) * 2 = 5)
      omega
    · intro v
      by_cases hv : v = v0
      · subst hv
        rw [hk] at h0 h1 ⊢
        have hk1 : 1 < k := by exact_mod_cast (by linarith : (1 : ℝ) < k)
        have hk2 : k < 3 := by exact_mod_cast (by linarith : (k : ℝ) < 3)
        obtain rfl : k = 2 := by omega
        right; left; norm_num
      · rcases hoth v hv with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  have hn : ∀ v, ∃ n : Fin 3, y v = (n.val : ℝ) / 10 := fun v => by
    rcases hval v with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  choose n hn using hn
  have hsum := hy.sum_eq
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.reduceSucc, hn] at hsum
  have hN : (n 0).val + (n 1).val + (n 2).val + (n 3).val + (n 4).val = 5 := by
    have : (((n 0).val + (n 1).val + (n 2).val + (n 3).val + (n 4).val : ℕ) : ℝ) = 5 := by
      push_cast; linarith
    exact_mod_cast this
  have key := c5_count (n 0) (n 1) (n 2) (n 3) (n 4) hN
  have key' : (2 : ℝ) ≤ (((n 0).val * (n 1).val + (n 1).val * (n 2).val + (n 2).val * (n 3).val
      + (n 3).val * (n 4).val + (n 4).val * (n 0).val : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at key'
  have hc : cost C5 y = (((n 0).val : ℝ) * (n 1).val + (n 1).val * (n 2).val
      + (n 2).val * (n 3).val + (n 3).val * (n 4).val + (n 4).val * (n 0).val) / 100 := by
    rw [cost_c5]; simp only [hn]; ring
  rw [hc]; linarith

end E128

#print axioms E128.uniform_one_frac
#print axioms E128.cost_petersen
#print axioms E128.pet_count
#print axioms E128.petersen_sharp
#print axioms E128.cost_c5
#print axioms E128.c5_count
#print axioms E128.c5_sharp
