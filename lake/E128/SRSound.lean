import E128.SRDefs
import E128.SRRow
import E128.EightSound

/-!
# Phase 10: soundness of eight-label certificates with the strengthened cut rows of note 218b

`certSR_sound`: an eight-label certificate `C` (evaluated by the unchanged kernel computation
`run` of phase 6) whose rows are paired with parameters `P : List SRP` passing `globSR`, `rowsSR`
and `validAll` (in place of the cut-row check `convOK8` of phase 6) proves `D ≤ d₀ ⟹ β ≤ 1/50`.

* `bern_sound`, `chainOK_sound`: a Bernstein chain certifies a cubic `≥ 0` on an interval.
* `valid_sound`: the chains of `validOK` give `g_s(m; d₀) ≤ α + βm + γm²` on `[−1, 1]`.
* `cover_sound`: a witness triple of `coverOK` gives three roots whose neighbourhoods cover the
  cell set (`FlagH`); non-independent cells are skipped soundly since the cell of a vertex is
  independent in the root graph (triangle-freeness, `indep_cell`).
* `row_exp_SR`: every row has conditional expectation `≤ 0` (Lemmas 1, 2 and the row
  proposition of note 218b, `E128.SR.row_T_le`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.Eight

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt b2q b2q_cast tauQ)
open E128.Seven (idx3 TmC bnum cC)
open E128.SR (Rm1 baseF G2 G3 gB gfun cPNR b2r Tv LnR FlagH inner_SR row_T_le cPNR_one cPNR_neg
  cPNR_zero)

/-! ## Bernstein chains -/

/-- A cubic with rational coefficients evaluated at a real point. -/
noncomputable def evalQ (f : ℚ × ℚ × ℚ × ℚ) (x : ℝ) : ℝ :=
  (f.1 : ℝ) + (f.2.1 : ℝ) * x + (f.2.2.1 : ℝ) * x ^ 2 + (f.2.2.2 : ℝ) * x ^ 3

theorem bern_core (A0 A1 A2 A3 u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (B0 : 0 ≤ A0)
    (B1 : 0 ≤ A0 + A1 / 3) (B2 : 0 ≤ A0 + 2 * A1 / 3 + A2 / 3) (B3 : 0 ≤ A0 + A1 + A2 + A3) :
    0 ≤ A0 + A1 * u + A2 * u ^ 2 + A3 * u ^ 3 := by
  have h1 : 0 ≤ 1 - u := by linarith
  have key : A0 + A1 * u + A2 * u ^ 2 + A3 * u ^ 3 = A0 * (1 - u) ^ 3 +
      3 * ((A0 + A1 / 3) * (u * (1 - u) ^ 2)) + 3 * ((A0 + 2 * A1 / 3 + A2 / 3) * (u ^ 2 * (1 - u))) +
      (A0 + A1 + A2 + A3) * u ^ 3 := by ring
  rw [key]
  have t0 := mul_nonneg B0 (pow_nonneg h1 3)
  have t1 := mul_nonneg B1 (mul_nonneg hu0 (pow_nonneg h1 2))
  have t2 := mul_nonneg B2 (mul_nonneg (pow_nonneg hu0 2) h1)
  have t3 := mul_nonneg B3 (pow_nonneg hu0 3)
  linarith

theorem bern_sound {f : ℚ × ℚ × ℚ × ℚ} {l r : ℚ} (hlr : l < r) (h : bernOK f l r = true)
    (x : ℝ) (hx0 : (l : ℝ) ≤ x) (hx1 : x ≤ r) : 0 ≤ evalQ f x := by
  simp only [bernOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := h
  have r0 := (Rat.cast_nonneg (K := ℝ)).2 c0
  have r1 := (Rat.cast_nonneg (K := ℝ)).2 c1
  have r2 := (Rat.cast_nonneg (K := ℝ)).2 c2
  have r3 := (Rat.cast_nonneg (K := ℝ)).2 c3
  push_cast at r0 r1 r2 r3
  have hH : (0 : ℝ) < (r : ℝ) - l := by
    have : (l : ℝ) < r := by exact_mod_cast hlr
    linarith
  set H : ℝ := (r : ℝ) - l with hHdef
  set u : ℝ := (x - l) / H with hudef
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hH.le
  have hu1 : u ≤ 1 := (div_le_one hH).2 (by linarith)
  have hx : x = l + H * u := by
    have : H * u = x - l := by rw [hudef, mul_comm]; exact div_mul_cancel₀ _ hH.ne'
    linarith
  set F0 : ℝ := ((f.1 : ℚ) : ℝ)
  set F1 : ℝ := ((f.2.1 : ℚ) : ℝ)
  set F2 : ℝ := ((f.2.2.1 : ℚ) : ℝ)
  set F3 : ℝ := ((f.2.2.2 : ℚ) : ℝ)
  set L : ℝ := ((l : ℚ) : ℝ)
  have e : evalQ f x = (F0 + F1 * L + F2 * L ^ 2 + F3 * L ^ 3) +
      (H * (F1 + 2 * F2 * L + 3 * F3 * L ^ 2)) * u + (H ^ 2 * (F2 + 3 * F3 * L)) * u ^ 2 +
      (H ^ 3 * F3) * u ^ 3 := by
    unfold evalQ; rw [hx]; ring
  rw [e]
  refine bern_core _ _ _ _ u hu0 hu1 ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · linarith
  · linarith

theorem chk_sound {f : ℚ × ℚ × ℚ × ℚ} {hi : ℚ} :
    ∀ (ys : List ℚ) (x : ℚ), chk f hi x ys = true → ys ≠ [] →
      ∀ t : ℝ, (x : ℝ) ≤ t → t ≤ hi → 0 ≤ evalQ f t
  | [], _, _, hne => absurd rfl hne
  | y :: ys, x, h, _ => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hxy, hb⟩, hc⟩ := h
    intro t ht0 ht1
    by_cases hty : t ≤ (y : ℝ)
    · exact bern_sound hxy hb t ht0 hty
    · push Not at hty
      cases ys with
      | nil =>
        simp only [chk, decide_eq_true_eq] at hc
        have : (y : ℝ) = hi := by exact_mod_cast hc
        linarith
      | cons z zs => exact chk_sound (z :: zs) y hc (by simp) t hty.le ht1

theorem chainOK_sound {f : ℚ × ℚ × ℚ × ℚ} {lo hi : ℚ} {L : List ℚ} (h : chainOK f lo hi L = true)
    (t : ℝ) (ht0 : (lo : ℝ) ≤ t) (ht1 : t ≤ hi) : 0 ≤ evalQ f t := by
  cases L with
  | nil => simp [chainOK] at h
  | cons x ys =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨rfl, hne⟩, hc⟩ := h
    exact chk_sound ys x hc hne t ht0 ht1

/-! ## Validity of the quadratic -/

theorem poly1_eval (d al be ga c sg : ℚ) (hsg : sg = 1 ∨ sg = -1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ 3 / 34) :
    evalQ (poly1 d al be ga c sg) t = (1 / 2 - t) * ((al : ℝ) + be * (2 * sg * t) +
      ga * (2 * sg * t) ^ 2 - gB d c t) := by
  have hsg' : ((sg : ℝ)) ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hne : (1 / 4 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
  have hR : t ^ 2 / (1 / 4 - t ^ 2) * (1 / 4 - t ^ 2) = t ^ 2 := div_mul_cancel₀ _ hne
  simp only [evalQ, poly1, gB, baseF, G2, G3, Rm1, if_pos ht, tauQ]
  push_cast
  linear_combination (-(1 / 2 - t) * 4 * (ga : ℝ) * t ^ 2) * hsg' +
    (-(4 / 25) * (t + (c : ℝ) / 2)) * hR

theorem poly2_eval (d al be ga c sg : ℚ) (hsg : sg = 1 ∨ sg = -1) (t : ℝ) (ht : ¬ t ≤ 3 / 34) :
    evalQ (poly2 d al be ga c sg) t = (al : ℝ) + be * (2 * sg * t) + ga * (2 * sg * t) ^ 2 -
      gB d c t := by
  have hsg' : ((sg : ℝ)) ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  simp only [evalQ, poly2, gB, baseF, G2, G3, Rm1, if_neg ht, tauQ]
  push_cast
  linear_combination (-4 * (ga : ℝ) * t ^ 2) * hsg'

theorem side_valid {d al be ga c sg : ℚ} {L1 L2 : List ℚ} (hsg : sg = 1 ∨ sg = -1)
    (h1 : chainOK (poly1 d al be ga c sg) 0 (3 / 34) L1 = true)
    (h2 : chainOK (poly2 d al be ga c sg) (3 / 34) (1 / 2) L2 = true) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) :
    gB d c t ≤ (al : ℝ) + be * (2 * sg * t) + ga * (2 * sg * t) ^ 2 := by
  by_cases ht : t ≤ 3 / 34
  · have h := chainOK_sound h1 t (by simpa using ht0) (by push_cast; linarith)
    rw [poly1_eval d al be ga c sg hsg t ht0 ht] at h
    have hpos : (0 : ℝ) < 1 / 2 - t := by linarith
    have := (mul_nonneg_iff_of_pos_left hpos).1 h
    linarith
  · have h := chainOK_sound h2 t (by push_cast; linarith) (by push_cast; linarith)
    rw [poly2_eval d al be ga c sg hsg t ht] at h
    linarith

/-- **Validity**: the chains certify `g_s(m; d₀) ≤ α + βm + γm²` for `m ∈ [−1, 1]`. -/
theorem valid_sound {d0 : ℚ} {p : SRP} (h : validOK d0 p = true) (m : ℝ) (hm0 : -1 ≤ m)
    (hm1 : m ≤ 1) :
    gfun d0 ((cPN p.s (flagQ p.wA) (flagQ p.wC)).1 : ℝ) ((cPN p.s (flagQ p.wA) (flagQ p.wC)).2 : ℝ) m ≤
      (p.al : ℝ) + p.be * m + p.ga * m ^ 2 := by
  simp only [validOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold gfun
  split_ifs with hm
  · have := side_valid (sg := 1) (Or.inl rfl) h1 h2 (m / 2) (by linarith) (by linarith)
    push_cast at this
    rw [show 2 * 1 * (m / 2) = m by ring] at this
    exact this
  · have := side_valid (sg := -1) (Or.inr rfl) h3 h4 (-m / 2) (by linarith) (by linarith)
    push_cast at this
    rw [show 2 * -1 * (-m / 2) = m by ring] at this
    exact this

/-! ## Flags -/

theorem cPN_cast (s : ℤ) (uA uC : ℚ) :
    ((cPN s uA uC).1 : ℝ) = (cPNR s uA uC).1 ∧ ((cPN s uA uC).2 : ℝ) = (cPNR s uA uC).2 := by
  unfold cPN cPNR
  split_ifs <;> constructor <;> push_cast <;> rfl

theorem flagQ_cast (w : List ℕ) : ((flagQ w : ℚ) : ℝ) = b2r (!w.isEmpty) := by
  unfold flagQ b2r; cases w.isEmpty <;> simp

/-- Two consecutive extensions: the six-root part and the cell of the seventh vertex. -/
theorem indep_of_genD8 {M : ℕ} (hM : M ∈ genD 8) : indepB 6 (M % 2 ^ 15) (M / 2 ^ 15 % 64) = true := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, genD_succ] at hM
  obtain ⟨m7, hm7, hM'⟩ := List.mem_flatMap.1 hM
  obtain ⟨S7, _, rfl⟩ := List.mem_map.1 hM'
  rw [show (7 : ℕ) = 6 + 1 from rfl, genD_succ] at hm7
  obtain ⟨m6, hm6, h7⟩ := List.mem_flatMap.1 hm7
  obtain ⟨S6, hS6, rfl⟩ := List.mem_map.1 h7
  obtain ⟨hS6r, hind⟩ := List.mem_filter.1 hS6
  have hlt := genD_lt 6 m6 hm6
  have hS6l := List.mem_range.1 hS6r
  have hc6 : cC 6 = 15 := rfl
  have hc7 : cC 7 = 21 := rfl
  have e1 : ext 7 (ext 6 m6 S6) S7 % 2 ^ 15 = m6 := by
    simp only [ext, hc6, hc7] at hlt ⊢; norm_num at hlt hS6l ⊢; omega
  have e2 : ext 7 (ext 6 m6 S6) S7 / 2 ^ 15 % 64 = S6 := by
    simp only [ext, hc6, hc7] at hlt ⊢; norm_num at hlt hS6l ⊢; omega
  rw [e1, e2]; exact hind

section Cover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem indep_cell (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (a0 a1 a2 a3 a4 a5 v : V) :
    indepB 6 (rk6S G a0 a1 a2 a3 a4 a5) (cell6S G a0 a1 a2 a3 a4 a5 v) = true := by
  have h := indep_of_genD8 (TmC_mem_genD G htf 8 ![a0, a1, a2, a3, a4, a5, v, v])
  rwa [K1, K6] at h

theorem cell6S_lt (a0 a1 a2 a3 a4 a5 v : V) : cell6S G a0 a1 a2 a3 a4 a5 v < 64 := by
  have := bitsToNat_lt [decide (G.Adj a0 v), decide (G.Adj a1 v), decide (G.Adj a2 v),
    decide (G.Adj a3 v), decide (G.Adj a4 v), decide (G.Adj a5 v)]
  simpa [cell6S, bnum] using this

theorem cell6S_bit (a0 a1 a2 a3 a4 a5 v : V) (i : ℕ) (hi : i < 6) :
    (cell6S G a0 a1 a2 a3 a4 a5 v).testBit i = true →
      G.Adj ((![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ⟨i, hi⟩) v := by
  unfold cell6S bnum
  rw [testBit_bitsToNat]
  interval_cases i <;> simp

/-- **Covering witnesses**: three roots meet every cell of the (inside or outside) set. -/
theorem cover_sound (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {cells : ℕ}
    {inside : Bool} {W : List ℕ} (a0 a1 a2 a3 a4 a5 : V)
    (h : coverOK (rk6S G a0 a1 a2 a3 a4 a5) cells inside W = true) :
    FlagH G (univ.filter fun v => cells.testBit (cell6S G a0 a1 a2 a3 a4 a5 v) = inside) := by
  match W, h with
  | [i, j, k], h =>
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨hi, hj⟩, hk⟩, hall⟩ := h
    refine ⟨(![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ⟨i, hi⟩,
      (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ⟨j, hj⟩,
      (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ⟨k, hk⟩, fun v hv => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hv
    have hc := hall _ (cell6S_lt G a0 a1 a2 a3 a4 a5 v)
    rw [hv, indep_cell G htf] at hc
    simp only [bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with (h1 | h2) | h3
    · exact Or.inl (cell6S_bit G a0 a1 a2 a3 a4 a5 v i hi h1)
    · exact Or.inr (Or.inl (cell6S_bit G a0 a1 a2 a3 a4 a5 v j hj h2))
    · exact Or.inr (Or.inr (cell6S_bit G a0 a1 a2 a3 a4 a5 v k hk h3))

end Cover

/-! ## Rows -/

theorem LnQ_cast (d0 : ℚ) (s : ℤ) (al be ga U V e : ℚ) :
    ((LnQ d0 s al be ga U V e : ℚ) : ℝ) = LnR d0 s al be ga U V e := by
  simp only [LnQ, LnR]; push_cast; ring

theorem rowSR_parts {d0 Q : ℚ} {r : Row8} {p : SRP} (h : rowSR d0 Q r p = true) :
    0 ≤ p.lam ∧ (p.s = 1 ∨ p.s = -1 ∨ p.s = 0) ∧
      (p.wA.isEmpty = false → coverOK r.rkey r.cells true p.wA = true) ∧
      (p.wC.isEmpty = false → coverOK r.rkey r.cells false p.wC = true) ∧ valsOK d0 Q r p = true := by
  simp only [rowSR, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hl, hs⟩, hA⟩, hC⟩, hv⟩ := h
  refine ⟨hl, ?_, ?_, ?_, hv⟩
  · rcases hs with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro he; rcases hA with h | h
    · rw [he] at h; exact absurd h (by simp)
    · exact h
  · intro he; rcases hC with h | h
    · rw [he] at h; exact absurd h (by simp)
    · exact h

theorem row_bound_SR {d0 Q : ℚ} {r : Row8} {p : SRP} (h : rowSR d0 Q r p = true) (b1 b2 b3 : Bool) :
    (((r.vals.getD (idx3 b1 b2 b3) (0, 0)).1 : ℝ) - ((r.vals.getD (idx3 b1 b2 b3) (0, 0)).2 : ℝ)) ≤
      (Q : ℝ) * (p.lam : ℝ) * LnR d0 p.s p.al p.be p.ga (if b1 then 1 else 0) (if b2 then 1 else 0)
        (if b3 then 1 else 0) := by
  obtain ⟨-, -, -, -, hv⟩ := rowSR_parts h
  simp only [valsOK, List.all_eq_true, decide_eq_true_eq] at hv
  have h1 := hv b1 (by cases b1 <;> simp) b2 (by cases b2 <;> simp) b3 (by cases b3 <;> simp)
  have h' : ((((r.vals.getD (idx3 b1 b2 b3) (0, 0)).1 : ℚ) -
      ((r.vals.getD (idx3 b1 b2 b3) (0, 0)).2 : ℚ) : ℚ) : ℝ) ≤
      ((Q * p.lam * LnQ d0 p.s p.al p.be p.ga (b2q b1) (b2q b2) (b2q b3) : ℚ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h'
  rw [LnQ_cast, b2q_cast, b2q_cast, b2q_cast] at h'
  exact h'

section Exp

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Rows of note 218b have conditional expectation `≤ 0`.** -/
theorem row_exp_SR {C : Cert8} (hg : globSR C = true) {r : Row8} {p : SRP}
    (hrow : rowSR C.d0 C.Q r p = true) (hval : validOK C.d0 p = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2)) (hD : avgDeg G w ≤ C.d0) :
    ∑ x : Fin 8 → V, mu8 w x * rowZ r (TmC G 8 x) ≤ 0 := by
  simp only [globSR, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨_, hd5⟩, hQ⟩ := hg
  obtain ⟨hl, hs, hcA, hcC, _⟩ := rowSR_parts hrow
  have hd5' : (C.d0 : ℝ) ≤ 1 / 5 := by
    have : ((C.d0 : ℚ) : ℝ) < ((1 / 5 : ℚ) : ℝ) := by exact_mod_cast hd5
    push_cast at this; linarith
  have hQl : (0 : ℝ) ≤ (C.Q : ℝ) * (p.lam : ℝ) :=
    mul_nonneg (by exact_mod_cast hQ.le) (by exact_mod_cast hl)
  rw [sum8]
  refine sum_nonpos fun a0 _ => mul_nonpos_of_nonneg_of_nonpos (hw a0) ?_
  refine sum_nonpos fun a1 _ => mul_nonpos_of_nonneg_of_nonpos (hw a1) ?_
  refine sum_nonpos fun a2 _ => mul_nonpos_of_nonneg_of_nonpos (hw a2) ?_
  refine sum_nonpos fun a3 _ => mul_nonpos_of_nonneg_of_nonpos (hw a3) ?_
  refine sum_nonpos fun a4 _ => mul_nonpos_of_nonneg_of_nonpos (hw a4) ?_
  refine sum_nonpos fun a5 _ => mul_nonpos_of_nonneg_of_nonpos (hw a5) ?_
  by_cases hh : r.rkey = rk6S G a0 a1 a2 a3 a4 a5
  · set A := Acell6 G r.cells a0 a1 a2 a3 a4 a5 with hAdef
    have hfv : ∀ a6 a7, rowZ r (TmC G 8 ![a0, a1, a2, a3, a4, a5, a6, a7]) ≤
        (C.Q : ℝ) * (p.lam : ℝ) * LnR C.d0 p.s p.al p.be p.ga (if a6 ∈ A then 1 else 0)
          (if a7 ∈ A then 1 else 0) (adj G a6 a7) := by
      intro a6 a7
      unfold rowZ
      rw [K1, K6, K7, K8, if_pos hh]
      have hb := row_bound_SR hrow (r.cells.testBit (cell6S G a0 a1 a2 a3 a4 a5 a6))
        (r.cells.testBit (cell6S G a0 a1 a2 a3 a4 a5 a7)) (decide (G.Adj a6 a7))
      have he : (if decide (G.Adj a6 a7) = true then (1 : ℝ) else 0) = adj G a6 a7 := by
        simp [adj]
      simp only [A, Acell6, mem_filter, mem_univ, true_and, he] at hb ⊢
      exact hb
    have hle : ∑ a6, w a6 * ∑ a7, w a7 * rowZ r (TmC G 8 ![a0, a1, a2, a3, a4, a5, a6, a7]) ≤
        ∑ a6, w a6 * ∑ a7, w a7 * ((C.Q : ℝ) * (p.lam : ℝ) * LnR C.d0 p.s p.al p.be p.ga
          (if a6 ∈ A then 1 else 0) (if a7 ∈ A then 1 else 0) (adj G a6 a7)) :=
      sum_le_sum fun a6 _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a7 _ =>
        mul_le_mul_of_nonneg_left (hfv a6 a7) (hw a7)) (hw a6)
    have e : ∑ a6, w a6 * ∑ a7, w a7 * ((C.Q : ℝ) * (p.lam : ℝ) * LnR C.d0 p.s p.al p.be p.ga
        (if a6 ∈ A then 1 else 0) (if a7 ∈ A then 1 else 0) (adj G a6 a7)) =
        (C.Q : ℝ) * (p.lam : ℝ) * ∑ a6, w a6 * ∑ a7, w a7 * LnR C.d0 p.s p.al p.be p.ga
          (if a6 ∈ A then 1 else 0) (if a7 ∈ A then 1 else 0) (adj G a6 a7) := by
      rw [mul_sum]; refine sum_congr rfl fun a6 _ => ?_
      rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun a7 _ => ?_; ring
    rw [e, inner_SR G hw1 A] at hle
    -- the flags
    have hfA : (!p.wA.isEmpty) = true → FlagH G A := by
      intro hne
      have hc := hcA (by simpa using hne)
      rw [hh] at hc
      have := cover_sound G htf a0 a1 a2 a3 a4 a5 hc
      simpa [hAdef, Acell6] using this
    have hfC : (!p.wC.isEmpty) = true → FlagH G Aᶜ := by
      intro hne
      have hc := hcC (by simpa using hne)
      rw [hh] at hc
      have := cover_sound G htf a0 a1 a2 a3 a4 a5 hc
      have e2 : (univ.filter fun v => r.cells.testBit (cell6S G a0 a1 a2 a3 a4 a5 v) = false) = Aᶜ := by
        ext v; simp [hAdef, Acell6]
      rwa [e2] at this
    have hT := row_T_le G hw hw1 hβ htf hD hd5' A hs (!p.wA.isEmpty) (!p.wC.isEmpty) hfA hfC
    have ha0 : 0 ≤ ∑ v ∈ A, w v := sum_nonneg fun v _ => hw v
    have ha1 : ∑ v ∈ A, w v ≤ 1 := E128.SR.sum_le_one hw hw1 A
    have hV := valid_sound hval (2 * ∑ v ∈ A, w v - 1) (by linarith) (by linarith)
    obtain ⟨c1, c2⟩ := cPN_cast p.s (flagQ p.wA) (flagQ p.wC)
    rw [c1, c2, flagQ_cast, flagQ_cast] at hV
    have hneg : Tv p.s C.d0 (∑ v ∈ A, w v) (bil G (restrictW w A) w)
        (bil G (restrictW w A) (restrictW w A)) - ((p.al : ℝ) + p.be * (2 * ∑ v ∈ A, w v - 1) +
          p.ga * (2 * ∑ v ∈ A, w v - 1) ^ 2) ≤ 0 := by linarith
    exact hle.trans (mul_nonpos_of_nonneg_of_nonpos hQl hneg)
  · have hfv : ∀ a6 a7, rowZ r (TmC G 8 ![a0, a1, a2, a3, a4, a5, a6, a7]) = 0 := by
      intro a6 a7; unfold rowZ; rw [K1, if_neg hh]
    simp [hfv]

theorem rowsSR_mem {d0 Q : ℚ} : ∀ (rows : List Row8) (P : List SRP), rowsSR d0 Q rows P = true →
    ∀ r ∈ rows, ∃ p ∈ P, rowSR d0 Q r p = true
  | [], _, _ => by simp
  | r :: rs, [], h => by simp [rowsSR] at h
  | r :: rs, p :: ps, h => by
    simp only [rowsSR, Bool.and_eq_true] at h
    intro r' hr'
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact ⟨p, List.mem_cons_self .., h.1⟩
    · obtain ⟨q, hq, hq'⟩ := rowsSR_mem rs ps h.2 r' hr'
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

variable {w : V → ℝ}

/-- **The expectation of the certificate polynomial is at most `-1`** (rows of note 218b). -/
theorem exp_valM_le_SR {C : Cert8} {P : List SRP} (hg : globSR C = true)
    (hrows : rowsSR C.d0 C.Q C.rows P = true) (hvalid : validAll C.d0 P = true)
    (hdat : datOK C = true) (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
    (hD : avgDeg G w ≤ C.d0) :
    ∑ x : Fin 8 → V, mu8 w x * (valM C (TmC G 8 x) : ℝ) ≤ -1 := by
  simp only [valM_eq hdat, mul_sub, sum_sub_distrib, mul_one, sum_mu8 hw1]
  have hR : ∑ x : Fin 8 → V, mu8 w x * (C.rows.map fun r => rowZ r (TmC G 8 x)).sum ≤ 0 := by
    rw [exp_list8 w C.rows (fun r x => rowZ r (TmC G 8 x))]
    refine list_nonpos _ _ fun r hr => ?_
    obtain ⟨p, hp, hrp⟩ := rowsSR_mem C.rows P hrows r hr
    have hv : validOK C.d0 p = true := by
      simp only [validAll, List.all_eq_true] at hvalid; exact hvalid p hp
    exact row_exp_SR G hg hrp hv htf hw hw1 hβ hD
  have h6 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * (C.g6.map fun g => if g.key = TmC G 8 x % 2 ^ 15 then
      sqS C g.sqs (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21 % 64) else 0).sum := by
    rw [exp_list8 w C.g6 (fun g x => if g.key = TmC G 8 x % 2 ^ 15 then
      sqS C g.sqs (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21 % 64) else 0)]
    refine list_nonneg _ _ fun g _ => ?_
    simp only [sqS_ite]
    rw [exp_list8 w g.sqs]
    exact list_nonneg _ _ fun q _ => t6_nonneg G hw _ _ (Nat.cast_nonneg _) _
  have h4 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * (C.g4.map fun g => if g.key = TmC G 8 x % 2 ^ 15 % 64
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 64) (b4 (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21))
      else 0).sum := by
    rw [exp_list8 w C.g4 (fun g x => if g.key = TmC G 8 x % 2 ^ 15 % 64
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 64) (b4 (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21))
      else 0)]
    refine list_nonneg _ _ fun g _ => ?_
    simp only [sqS_ite]
    rw [exp_list8 w g.sqs]
    exact list_nonneg _ _ fun q _ => t4_nonneg G hw _ _ (Nat.cast_nonneg _) _
  have h2 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * (C.g2.map fun g => if g.key = TmC G 8 x % 2 ^ 15 % 2
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 2 % 512)
        (b2 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) else 0).sum := by
    rw [exp_list8 w C.g2 (fun g x => if g.key = TmC G 8 x % 2 ^ 15 % 2
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 2 % 512)
        (b2 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) else 0)]
    refine list_nonneg _ _ fun g _ => ?_
    simp only [sqS_ite]
    rw [exp_list8 w g.sqs]
    exact list_nonneg _ _ fun q _ => t2_nonneg G hw _ _ (Nat.cast_nonneg _) _
  have h0 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * sqS C C.g0 (TmC G 8 x % 2 ^ 15 % 64)
      (b0 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) := by
    unfold sqS
    rw [exp_list8 w C.g0]
    exact list_nonneg _ _ fun q _ => t0_nonneg G _ (Nat.cast_nonneg _) _
  linarith

end Exp

/-- **Certificate ⟹ theorem (eight labels, rows of note 218b).** For any certificate, row
parameters and orbit tables passing the finite checks, every finite triangle-free graph with a
probability weighting and `D ≤ d₀` has `β(G, w, 1/2) ≤ 1/50`. -/
theorem certSR_sound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Cert8} {P : List SRP} {T : Tab8} {PL : List (List (ℕ × ℕ × ℕ))}
    {AL : List (ℕ × ℕ)} (hg : globSR C = true) (hrows : rowsSR C.d0 C.Q C.rows P = true)
    (hvalid : validAll C.d0 P = true) (hdat : datOK C = true)
    (hgen : PL.flatten.map Prod.fst = genD 6) (hr6 : repsOK 6 T.R6 = true)
    (hr7 : repsOK 7 T.R7 = true) (hr8 : repsOK 8 T.R8 = true)
    (he6 : ∀ k6 < T.R6.length, e6OK T k6 = true) (he7 : ∀ k7 < T.R7.length, e7OK T k7 = true)
    (hruns : List.Forall₂ (fun p a => run C T p = some a) PL AL)
    (hfin : finOK8 T (AL.map Prod.fst).sum (AL.map Prod.snd).sum = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hD : avgDeg G w ≤ C.d0) : beta G w (1 / 2) ≤ 1 / 50 := by
  by_contra hβ
  push Not at hβ
  have h1 := avg8_ge G hgen hr6 hr7 hr8 he6 he7 hruns hfin htf hw
  have h2 := exp_valM_le_SR G hg hrows hvalid hdat htf hw hw1 hβ hD
  linarith

end E128.Eight
