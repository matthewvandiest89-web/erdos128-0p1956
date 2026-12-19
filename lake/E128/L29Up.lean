import E128.L29Fam

/-!
# Phase 29 (note 216L): upper side of the certificate polynomial

`exp_FqOf_nonpos`: in a counterexample with `D ≤ 0.1956` the expectation of `FqOf sq t` over nine
samples is `≤ 0`, for every list of squares `sq` passing `sqOK` and every `t ≥ 0`, provided the
block and product data pass `blkOK`/`prodOK` (kernel-checked in `L29Chk`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L29

noncomputable section

open E128.Seven (TmC)
open E128.L27 (D2Row muR muR_nonneg rows220b blk220b prods)

/-! ## The upper side -/

theorem rowAt_mem {i : ℕ} (h : i < rows220b.length) : rowAt i ∈ rows220b := by
  unfold rowAt
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

section Upper

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

include hw hw1 hβ htf in
/-- **Upper side of the certificate.** In a counterexample with `D ≤ 0.1956`, the expectation of
the certificate polynomial over nine samples is `≤ 0`. -/
theorem exp_FqOf_nonpos (hD : avgDeg G w ≤ 1956 / 10000) (hblk : blkOK = true)
    (hprod : prodOK = true) {sq : List (ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ)))}
    (hsq : sqOK sq = true) {t : ℚ} (ht : 0 ≤ t) :
    ∑ x : Fin 9 → V, muR w x * ((FqOf sq t (TmC G 9 x) : ℚ) : ℝ) ≤ 0 := by
  unfold FqOf
  simp only [Rat.cast_add, mul_add, sum_add_distrib]
  -- cut rows
  have h1 : ∑ x : Fin 9 → V, muR w x *
      (((cutRows.map fun q => cutT q (TmC G 9 x)).sum : ℚ) : ℝ) ≤ 0 := by
    rw [exp_list G w cutRows cutT]
    refine list_sum_nonpos _ _ fun q hq => ?_
    have hq' : q ∈ rows220b := (List.mem_filter.1 hq).1
    have hlt := (E128.L27.rows220b_mem hq').1
    have hlam : 0 ≤ q.2.p.lam := by
      have h := List.all_eq_true.1 E128.L27.rows220b_ok q hq'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    rw [exp_cutT G hw1 q (by omega)]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hlam)
      (E128.L27.cert220b_cut G hw hw1 hβ htf hD hq')
  -- blocks
  have h2 : ∑ x : Fin 9 → V, muR w x *
      (((blk220b.map fun b => locT (rowAt b.1) b.2 (TmC G 9 x)).sum : ℚ) : ℝ) ≤ 0 := by
    rw [exp_list G w blk220b (fun b => locT (rowAt b.1) b.2)]
    refine list_sum_nonpos _ _ fun b hb => ?_
    have h := List.all_eq_true.1 hblk b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [exp_locT G hw1 (rowAt b.1) b.2 (by omega)]
    exact E128.L27.cert220b_loc G hw hw1 hβ htf hD (rowAt_mem h.1) hb
  -- products
  have h3 : ∑ x : Fin 9 → V, muR w x *
      (((prods.map fun pr => prodT (rowAt pr.2.1).1 (rowAt pr.2.1).2 (rowAt pr.2.2).2 pr.1
        (TmC G 9 x)).sum : ℚ) : ℝ) ≤ 0 := by
    rw [exp_list G w prods (fun pr => prodT (rowAt pr.2.1).1 (rowAt pr.2.1).2 (rowAt pr.2.2).2 pr.1)]
    refine list_sum_nonpos _ _ fun pr hpr => ?_
    have h := List.all_eq_true.1 hprod pr hpr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hi, hj⟩, hR⟩, h5⟩, hk⟩, hmu⟩ := h
    rw [exp_prodT G hw1 _ _ _ _ (by omega)]
    have hX : ((rowAt pr.2.1).1, (rowAt pr.2.1).2) ∈ rows220b := by
      rw [Prod.mk.eta]; exact rowAt_mem hi
    have hY : ((rowAt pr.2.1).1, (rowAt pr.2.2).2) ∈ rows220b := by
      rw [hR, Prod.mk.eta]; exact rowAt_mem hj
    have := E128.L27.cert220b_prod G hw hw1 hβ htf hD hX hY hk
    have hmu' : (0 : ℝ) ≤ pr.1 := by exact_mod_cast hmu
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg hmu' this)
  -- squares
  have h4 : ∑ x : Fin 9 → V, muR w x *
      (((sq.map fun s => sqT s.1 s.2.1 s.2.2.1 s.2.2.2 (TmC G 9 x)).sum : ℚ) : ℝ) ≤ 0 := by
    rw [exp_list G w sq (fun s => sqT s.1 s.2.1 s.2.2.1 s.2.2.2)]
    refine list_sum_nonpos _ _ fun s hs => ?_
    have h := List.all_eq_true.1 hsq s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact exp_sqT_nonpos G hw1 hw _ _ _ _ h.2 h.1
  -- density
  have h5 : ∑ x : Fin 9 → V, muR w x * ((e01T t (TmC G 9 x) : ℚ) : ℝ) ≤ 0 := by
    rw [exp_e01T G hw1 t]
    have : avgDeg G w - ((489 / 2500 : ℚ) : ℝ) ≤ 0 := by
      rw [E128.L27.d0_220b_eq]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ht) this
  linarith

end Upper

end

end E128.L29
