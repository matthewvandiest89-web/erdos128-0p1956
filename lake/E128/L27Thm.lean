import E128.L27Data

/-!
# Phase 27: the row layer of the nine-label certificate of note 220b (`D ≤ 0.1956`)

`L27Data` contains every distinct cut row of `cert9_blk_0p1956.json` (on `R = 4, 5, 6, 7` roots;
11,748 rows) with covering witnesses and Bernstein chains, and every PSD block (450 blocks,
7,093 eigen-rows). Its kernel checks `rows220b_ok`, `blk220b_ok` give the side conditions; this
file turns them into the probabilistic statements used by the certificate (notes 218b, 219b, 220b):
for every weighted triangle-free graph with `β > 1/50` and `D ≤ 0.1956`,

* every cut row `X` of the certificate has `E[1_ρ(x) L_X(u, v)] ≤ 0` (`cert220b_cut`);
* every block row has `E[1_ρ(x) L_X(u, v) Z(c_u', c_v')] ≤ 0` (`cert220b_loc`);
* every product of two rows on the same root type has `E[1_ρ L_X L_Y] ≥ 0` (`cert220b_prod`).

What is **not** here: the exact evaluation of the certificate polynomial on the labelled
nine-vertex graphs and the orbit regrouping (η > 0), hence not the bound `D ≤ 0.1956 ⇒ β ≤ 1/50`
itself (note 214L).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L27

open E128.Seven (PairsCOK TmC)

theorem pairsCOK_lt8 : ∀ R, R < 8 → PairsCOK R := by decide

theorem rows220b_mem {q : ℕ × D2Row} (hq : q ∈ rows220b) :
    q.1 < 8 ∧ d2rowOK q.1 (489 / 2500) q.2 = true := by
  have h := List.all_eq_true.1 rows220b_ok q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem blk220b_mem {b : ℕ × List (ℚ × List (ℕ × ℚ))} (hb : b ∈ blk220b) : muOK b.2 = true :=
  List.all_eq_true.1 blk220b_ok b hb

theorem d0_220b : (((489 / 2500 : ℚ)) : ℝ) ≤ 1 / 5 := by norm_num

theorem d0_220b_eq : (((489 / 2500 : ℚ)) : ℝ) = 1956 / 10000 := by norm_num

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

include hw hw1 hβ htf in
/-- **Cut rows of the 220b certificate** (on 4, 5, 6 or 7 roots): `E[1_ρ L_X] ≤ 0`. -/
theorem cert220b_cut (hD : avgDeg G w ≤ 1956 / 10000) {q : ℕ × D2Row} (hq : q ∈ rows220b) :
    ∑ x : Fin q.1 → V, muR w x *
      (if TmC G q.1 x = q.2.rkey then lamX G w ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p
        else 0) ≤ 0 := by
  obtain ⟨hR, hok⟩ := rows220b_mem hq
  exact cutR_sound G hw hw1 hβ htf (pairsCOK_lt8 _ hR) (by rw [d0_220b_eq]; exact hD) d0_220b hok

include hw hw1 hβ htf in
/-- **Block rows of the 220b certificate** (220b Remark 1): for every row `X` and every block
`Z = Σ μ_j p_j p_jᵀ` of the certificate, `E[1_ρ L_X(u, v) Z(c_u', c_v')] ≤ 0`. -/
theorem cert220b_loc (hD : avgDeg G w ≤ 1956 / 10000) {q : ℕ × D2Row} (hq : q ∈ rows220b)
    {b : ℕ × List (ℚ × List (ℕ × ℚ))} (hb : b ∈ blk220b) :
    ∑ x : Fin q.1 → V, muR w x *
      (if TmC G q.1 x = q.2.rkey then
        ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
          (Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p u v *
            ((zval b.2 (cellR G x u') (cellR G x v') : ℚ) : ℝ))
      else 0) ≤ 0 := by
  obtain ⟨hR, hok⟩ := rows220b_mem hq
  exact locR_sound G hw hw1 hβ htf (pairsCOK_lt8 _ hR) (by rw [d0_220b_eq]; exact hD) d0_220b hok
    (blk220b_mem hb)

include hw hw1 hβ htf in
/-- **Product rows of the 220b certificate** (219b Proposition B(1)): for two rows `X`, `Y` of the
certificate on the same root type, `E[1_ρ L_X(u, v) L_Y(u', v')] ≥ 0`. -/
theorem cert220b_prod (hD : avgDeg G w ≤ 1956 / 10000) {R : ℕ} {X Y : D2Row}
    (hX : (R, X) ∈ rows220b) (hY : (R, Y) ∈ rows220b) (hXY : X.rkey = Y.rkey) :
    0 ≤ ∑ x : Fin R → V, muR w x *
      (if TmC G R x = X.rkey then
        ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
          (Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x X.cells) X.p u v *
            Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x Y.cells) Y.p u' v')
      else 0) := by
  obtain ⟨hR, hokX⟩ := rows220b_mem hX
  obtain ⟨-, hokY⟩ := rows220b_mem hY
  exact prodR_sound G hw hw1 hβ htf (pairsCOK_lt8 _ hR) (by rw [d0_220b_eq]; exact hD) d0_220b
    hokX hokY hXY

end E128.L27
