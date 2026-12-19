import E128.SRSound

/-!
# Phase 27: the row types of note 220b on any number of roots (degree-2 rows, PSD blocks)

Note 220b (refereed in `80_verify_220b_referee.md`) proves `D ≤ 0.1956 ⇒ β < 1/50` with a
nine-label certificate. Besides the cut rows of note 218b (on six and seven roots) and squares,
it uses the **degree-2 rows** of note 219b (Proposition B) on `R = 4` and `R = 5` roots with four
test vertices `u, v, u', v'`:

* products `μ · L_X(u, v) · L_Y(u', v')`, `μ ≥ 0` (expectation `≥ 0`, used with sign `−`);
* localising rows `μ_j · L_X(u, v) · p_j(c_u') · p_j(c_v')`, `μ_j ≥ 0` (expectation `≤ 0`).

A PSD block `Loc_X ⪰ 0` of note 220b (Remark 1) enters the certificate as its eigen-rows
`(μ_j, p_j)` with `μ_j > 0`; the block row is `L_X(u, v) · Z(c_u', c_v')` with
`Z = Σ_j μ_j p_j p_jᵀ`, which is PSD by construction (referee report §1.1). The rows "with extra
curvature" (Remark 2) are rows whose quadratic has `γ + K`, `K ≥ 0`.

This file proves the soundness of all these row types **for an arbitrary number `R` of roots**,
pointwise in the root tuple and integrated over the root tuple with the root-type indicator:

* `lamX_nonpos`: the conditional value `λ_X` of a valid cut row (validity chain of phase 10,
  flags with three covering roots) is `≤ 0` in a counterexample;
* `sum4_factor`: given the roots the two test pairs are independent;
* `prod_row_nonneg`, `loc_row_nonpos`, `sq_factor_nonneg`: Proposition B of note 219b and the
  block form of note 220b, pointwise;
* `coverOKR`, `cover_soundR`: covering witnesses on `R` roots (kernel check, as `coverOK`);
* `cutR_sound`, `prodR_sound`, `locR_sound`, `sqR_sound`: the integrated statements
  `E[1_ρ L_X] ≤ 0`, `E[1_ρ L_X L_Y] ≥ 0`, `E[1_ρ L_X Z] ≤ 0`, `E[1_ρ (Σ u a)²] ≥ 0`;
* `lamX_curv`, `curv_valid`: Remark 2 (extra curvature).

The assembly into a nine-label certificate theorem (kernel evaluation of the rows on the
labelled nine-vertex graphs and the orbit regrouping) is **not** part of this file; see note 214L.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L27

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt)
open E128.Seven (pairsC cC maskC adjC PairsCOK testBit_maskC TmC bitsToNat_ofFn_testBit)
open E128.SR (LnR FlagH inner_SR row_T_le Tv gfun cPNR b2r)
open E128.Eight (SRP validOK valid_sound cPN flagQ cPN_cast flagQ_cast)

/-! ## Kernel-side definitions -/

/-- The cell `c` (a set of roots, bit `i` = root `i`) is independent in the root mask `rk`. -/
def indepR (R rk c : ℕ) : Bool :=
  (List.range R).all fun j => (List.range j).all fun i =>
    !(c.testBit i && c.testBit j && rk.testBit (cC j + i))

/-- Covering witnesses on `R` roots: the roots `i, j, k` meet every independent cell inside
(`inside = true`) or outside (`inside = false`) the cell list. -/
def coverOKR (R rk cells : ℕ) (inside : Bool) : List ℕ → Bool
  | [i, j, k] => decide (i < R) && decide (j < R) && decide (k < R) &&
      (List.range (2 ^ R)).all fun c => (cells.testBit c != inside) || !indepR R rk c ||
        c.testBit i || c.testBit j || c.testBit k
  | _ => false

/-- A cut row inside a degree-2 row: root key, cells (bit `c` = cell `c`), parameters. -/
structure D2Row where
  rkey : ℕ
  cells : ℕ
  p : SRP

/-- Side conditions of a cut row on `R` roots (the multiplier `λ` of `SRP` is not used). -/
def d2rowOK (R : ℕ) (d0 : ℚ) (X : D2Row) : Bool :=
  (decide (X.p.s = 1) || decide (X.p.s = -1) || decide (X.p.s = 0)) &&
    (X.p.wA.isEmpty || coverOKR R X.rkey X.cells true X.p.wA) &&
    (X.p.wC.isEmpty || coverOKR R X.rkey X.cells false X.p.wC) && validOK d0 X.p

/-- A sparse vector on cells. -/
def pval (v : List (ℕ × ℚ)) (c : ℕ) : ℚ := (v.map fun e => if e.1 = c then e.2 else 0).sum

/-- The block matrix `Z = Σ_j μ_j p_j p_jᵀ` of a list of eigen-rows `(μ_j, p_j)`. -/
def zval (L : List (ℚ × List (ℕ × ℚ))) (c c' : ℕ) : ℚ :=
  (L.map fun q => q.1 * (pval q.2 c * pval q.2 c')).sum

/-- All multipliers are `≥ 0` (this makes `Z` positive semidefinite). -/
def muOK (L : List (ℚ × List (ℕ × ℚ))) : Bool := L.all fun q => decide (0 ≤ q.1)

/-! ## Real-side definitions -/

section Real

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cell of `v` with respect to the roots `x`: bit `i` is set iff `x i ∼ v`. -/
def cellR {R : ℕ} (x : Fin R → V) (v : V) : ℕ :=
  bitsToNat ((List.finRange R).map fun i => decide (G.Adj (x i) v))

/-- The vertex set `A_X(x)` of a row: the union of its cells. -/
def AX {R : ℕ} (x : Fin R → V) (cells : ℕ) : Finset V :=
  univ.filter fun v => cells.testBit (cellR G x v) = true

/-- The row function of `p` at the test pair `(u, v)` for the set `A`. -/
noncomputable def Lrow (d0 : ℝ) (A : Finset V) (p : SRP) (u v : V) : ℝ :=
  LnR d0 p.s p.al p.be p.ga (if u ∈ A then 1 else 0) (if v ∈ A then 1 else 0) (adj G u v)

/-- The conditional value `λ_X = E[L_X(u, v) | roots]`. -/
noncomputable def lamX (w : V → ℝ) (d0 : ℝ) (A : Finset V) (p : SRP) : ℝ :=
  ∑ u, w u * ∑ v, w v * Lrow G d0 A p u v

/-- Weight of a root tuple. -/
noncomputable def muR (w : V → ℝ) {R : ℕ} (x : Fin R → V) : ℝ := ∏ i, w (x i)

theorem muR_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {R : ℕ} (x : Fin R → V) : 0 ≤ muR w x :=
  prod_nonneg fun i _ => hw (x i)

/-! ## Covering witnesses on `R` roots -/

theorem cellR_lt {R : ℕ} (x : Fin R → V) (v : V) : cellR G x v < 2 ^ R := by
  have := bitsToNat_lt ((List.finRange R).map fun i => decide (G.Adj (x i) v))
  simpa [cellR] using this

theorem cellR_bit {R : ℕ} (x : Fin R → V) (v : V) (i : Fin R) :
    (cellR G x v).testBit i = decide (G.Adj (x i) v) :=
  bitsToNat_ofFn_testBit (fun i => decide (G.Adj (x i) v)) i

/-- The cell of a vertex is independent in the root graph (triangle-freeness). -/
theorem indep_cellR {R : ℕ} (hR : PairsCOK R) (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (x : Fin R → V) (v : V) : indepR R (TmC G R x) (cellR G x v) = true := by
  unfold indepR
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
  intro j hj i hi
  have hij : (⟨i, by omega⟩ : Fin R) < ⟨j, hj⟩ := Fin.mk_lt_mk.2 hi
  have e1 := cellR_bit G x v ⟨i, by omega⟩
  have e2 := cellR_bit G x v ⟨j, hj⟩
  have e3 : (TmC G R x).testBit (cC j + i) = decide (G.Adj (x ⟨i, by omega⟩) (x ⟨j, hj⟩)) :=
    testBit_maskC hR (fun a b => decide (G.Adj (x a) (x b))) hij
  simp only [Fin.val_mk] at e1 e2
  rw [e1, e2, e3]
  by_cases h1 : G.Adj (x ⟨i, by omega⟩) v
  · by_cases h2 : G.Adj (x ⟨j, hj⟩) v
    · right
      have h3 : ¬ G.Adj (x ⟨i, by omega⟩) (x ⟨j, hj⟩) := fun h => htf _ _ _ h h2 h1
      simp [h3]
    · left; right; simp [h2]
  · left; left; simp [h1]

/-- **Covering witnesses on `R` roots** give the flag hypothesis `FlagH` of Lemma 2. -/
theorem cover_soundR {R : ℕ} (hR : PairsCOK R) (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {cells : ℕ} {inside : Bool} {W : List ℕ} (x : Fin R → V)
    (h : coverOKR R (TmC G R x) cells inside W = true) :
    FlagH G (univ.filter fun v => cells.testBit (cellR G x v) = inside) := by
  match W, h with
  | [i, j, k], h =>
    simp only [coverOKR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨hi, hj⟩, hk⟩, hall⟩ := h
    refine ⟨x ⟨i, hi⟩, x ⟨j, hj⟩, x ⟨k, hk⟩, fun v hv => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hv
    have hc := hall _ (cellR_lt G x v)
    rw [hv, indep_cellR G hR htf] at hc
    simp only [bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hc
    rcases hc with (h1 | h2) | h3
    · left; have := cellR_bit G x v ⟨i, hi⟩; simp only [Fin.val_mk] at this
      rw [this] at h1; simpa using h1
    · right; left; have := cellR_bit G x v ⟨j, hj⟩; simp only [Fin.val_mk] at this
      rw [this] at h2; simpa using h2
    · right; right; have := cellR_bit G x v ⟨k, hk⟩; simp only [Fin.val_mk] at this
      rw [this] at h3; simpa using h3

/-! ## The conditional value of a cut row -/

section Counterexample

variable {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

include hw hw1 hβ htf in
/-- **A valid row of note 218b has `λ_X ≤ 0`** for every set `A` backed by its flags
(the row proposition `row_T_le` and the validity chains `valid_sound` of phase 10). -/
theorem lamX_nonpos {d0 : ℚ} (hD : avgDeg G w ≤ d0) (hd5 : (d0 : ℝ) ≤ 1 / 5) (A : Finset V)
    {p : SRP} (hs : p.s = 1 ∨ p.s = -1 ∨ p.s = 0) (hval : validOK d0 p = true)
    (hfA : (!p.wA.isEmpty) = true → FlagH G A) (hfC : (!p.wC.isEmpty) = true → FlagH G Aᶜ) :
    lamX G w d0 A p ≤ 0 := by
  unfold lamX Lrow
  rw [inner_SR G hw1 A]
  have hT := row_T_le G hw hw1 hβ htf hD hd5 A hs (!p.wA.isEmpty) (!p.wC.isEmpty) hfA hfC
  have ha0 : 0 ≤ ∑ v ∈ A, w v := sum_nonneg fun v _ => hw v
  have ha1 : ∑ v ∈ A, w v ≤ 1 := E128.SR.sum_le_one hw hw1 A
  have hV := valid_sound hval (2 * ∑ v ∈ A, w v - 1) (by linarith) (by linarith)
  obtain ⟨c1, c2⟩ := cPN_cast p.s (flagQ p.wA) (flagQ p.wC)
  rw [c1, c2, flagQ_cast, flagQ_cast] at hV
  linarith

end Counterexample

/-! ## Remark 2 of note 220b: extra curvature -/

/-- Raising `γ` by `K ≥ 0` keeps a quadratic above any function it dominates on `[−1, 1]`. -/
theorem curv_valid {g al be ga K m : ℝ} (hK : 0 ≤ K) (h : g ≤ al + be * m + ga * m ^ 2) :
    g ≤ al + be * m + (ga + K) * m ^ 2 := by
  nlinarith [sq_nonneg m, mul_nonneg hK (sq_nonneg m)]

/-- The row with extra curvature `K` has `λ_X^K = λ_X − K m²` (`m = 2w(A) − 1`). -/
theorem lamX_curv {w : V → ℝ} (hw1 : ∑ v, w v = 1) (d0 : ℝ) (A : Finset V) (p : SRP) (K : ℚ) :
    lamX G w d0 A { p with ga := p.ga + K } =
      lamX G w d0 A p - (K : ℝ) * (2 * ∑ v ∈ A, w v - 1) ^ 2 := by
  unfold lamX Lrow
  rw [inner_SR G hw1 A, inner_SR G hw1 A]
  push_cast; ring

/-! ## Proposition B of note 219b and the block rows of note 220b (pointwise in the roots) -/

/-- Given the roots, the two test pairs are independent. -/
theorem sum4_factor (w : V → ℝ) (f g : V → V → ℝ) :
    ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' * (f u v * g u' v') =
      (∑ u, w u * ∑ v, w v * f u v) * (∑ u', w u' * ∑ v', w v' * g u' v') := by
  have h2 : ∀ c : ℝ, ∑ u', w u' * ∑ v', w v' * (c * g u' v') =
      c * ∑ u', w u' * ∑ v', w v' * g u' v' := by
    intro c
    simp only [mul_sum]
    exact sum_congr rfl fun u' _ => sum_congr rfl fun v' _ => by ring
  simp only [h2]
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc]
  congr 1
  rw [sum_mul]
  exact sum_congr rfl fun v _ => by ring

/-- **The block factor is a sum of squares**: `E[Z(c_u', c_v') | roots] = Σ_j μ_j (E p_j)² ≥ 0`
for `Z = Σ_j μ_j p_j p_jᵀ`, `μ_j ≥ 0`, and any cell function `c`. -/
theorem sq_factor_nonneg (w : V → ℝ) (c : V → ℕ) :
    ∀ (L : List (ℚ × List (ℕ × ℚ))), muOK L = true →
      0 ≤ ∑ u', w u' * ∑ v', w v' * ((zval L (c u') (c v') : ℚ) : ℝ)
  | [], _ => by simp [zval]
  | q :: L, h => by
    simp only [muOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, hL⟩ := h
    have ih := sq_factor_nonneg w c L hL
    have e : ∀ a b : ℕ, ((zval (q :: L) a b : ℚ) : ℝ) =
        (q.1 : ℝ) * ((pval q.2 a : ℝ) * (pval q.2 b : ℝ)) + ((zval L a b : ℚ) : ℝ) := by
      intro a b; simp [zval]
    simp only [e, mul_add, sum_add_distrib]
    have e2 : ∑ u', w u' * ∑ v', w v' *
        ((q.1 : ℝ) * ((pval q.2 (c u') : ℝ) * (pval q.2 (c v') : ℝ))) =
        (q.1 : ℝ) * (∑ u', w u' * (pval q.2 (c u') : ℝ)) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      simp only [mul_sum]
      refine sum_congr rfl fun v' _ => ?_
      ring
    rw [e2]
    have hq' : (0 : ℝ) ≤ q.1 := by exact_mod_cast hq
    have := mul_nonneg hq' (sq_nonneg (∑ u', w u' * (pval q.2 (c u') : ℝ)))
    linarith

section Counterexample2

variable {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

/-- **Product rows** (219b Proposition B(1)): `E[L_X(u, v) L_Y(u', v') | roots] = λ_X λ_Y ≥ 0`. -/
theorem prod_row_nonneg {d0 : ℝ} (A B : Finset V) (p q : SRP) (hX : lamX G w d0 A p ≤ 0)
    (hY : lamX G w d0 B q ≤ 0) :
    0 ≤ ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
      (Lrow G d0 A p u v * Lrow G d0 B q u' v') := by
  rw [sum4_factor]
  exact mul_nonneg_of_nonpos_of_nonpos hX hY

/-- **Localising / block rows** (219b Proposition B(2), 220b Remark 1):
`E[L_X(u, v) Z(c_u', c_v') | roots] = λ_X · Σ_j μ_j (E p_j)² ≤ 0`. -/
theorem loc_row_nonpos {d0 : ℝ} (A : Finset V) (p : SRP) (hX : lamX G w d0 A p ≤ 0)
    (c : V → ℕ) (L : List (ℚ × List (ℕ × ℚ))) (hL : muOK L = true) :
    ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
      (Lrow G d0 A p u v * ((zval L (c u') (c v') : ℚ) : ℝ)) ≤ 0 := by
  rw [sum4_factor (g := fun u' v' => ((zval L (c u') (c v') : ℚ) : ℝ))]
  exact mul_nonpos_of_nonpos_of_nonneg hX (sq_factor_nonneg w c L hL)

/-! ## Integrated over the roots, with the root-type indicator -/

include hw hw1 hβ htf in
/-- `λ_X ≤ 0` for every root tuple of the row's type, from the kernel-checkable `d2rowOK`. -/
theorem lam_row_nonpos {R : ℕ} (hR : PairsCOK R) {d0 : ℚ} (hD : avgDeg G w ≤ d0)
    (hd5 : (d0 : ℝ) ≤ 1 / 5) {X : D2Row} (hX : d2rowOK R d0 X = true) (x : Fin R → V)
    (hx : TmC G R x = X.rkey) : lamX G w d0 (AX G x X.cells) X.p ≤ 0 := by
  simp only [d2rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hX
  obtain ⟨⟨⟨hs, hA⟩, hC⟩, hval⟩ := hX
  have hs' : X.p.s = 1 ∨ X.p.s = -1 ∨ X.p.s = 0 := by
    rcases hs with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine lamX_nonpos G hw hw1 hβ htf hD hd5 _ hs' hval ?_ ?_
  · intro hne
    rcases hA with h | h
    · simp [h] at hne
    · rw [← hx] at h
      exact cover_soundR G hR htf x h
  · intro hne
    rcases hC with h | h
    · simp [h] at hne
    · rw [← hx] at h
      have := cover_soundR G hR htf x h
      have e2 : (univ.filter fun v => X.cells.testBit (cellR G x v) = false) =
          (AX G x X.cells)ᶜ := by
        ext v; simp [AX]
      rwa [e2] at this

include hw hw1 hβ htf in
/-- **Cut rows on `R` roots**: `E[1_ρ(x) L_X(u, v)] ≤ 0` (the sum runs over all root tuples). -/
theorem cutR_sound {R : ℕ} (hR : PairsCOK R) {d0 : ℚ} (hD : avgDeg G w ≤ d0)
    (hd5 : (d0 : ℝ) ≤ 1 / 5) {X : D2Row} (hX : d2rowOK R d0 X = true) :
    ∑ x : Fin R → V, muR w x *
      (if TmC G R x = X.rkey then lamX G w d0 (AX G x X.cells) X.p else 0) ≤ 0 := by
  refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (muR_nonneg hw x) ?_
  split_ifs with hx
  · exact lam_row_nonpos G hw hw1 hβ htf hR hD hd5 hX x hx
  · exact le_refl 0

include hw hw1 hβ htf in
/-- **Product rows on `R` roots** (219b B(1)): `E[1_ρ(x) L_X(u, v) L_Y(u', v')] ≥ 0` for two
valid rows on the same root type. -/
theorem prodR_sound {R : ℕ} (hR : PairsCOK R) {d0 : ℚ} (hD : avgDeg G w ≤ d0)
    (hd5 : (d0 : ℝ) ≤ 1 / 5) {X Y : D2Row} (hX : d2rowOK R d0 X = true)
    (hY : d2rowOK R d0 Y = true) (hXY : X.rkey = Y.rkey) :
    0 ≤ ∑ x : Fin R → V, muR w x *
      (if TmC G R x = X.rkey then
        ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
          (Lrow G d0 (AX G x X.cells) X.p u v * Lrow G d0 (AX G x Y.cells) Y.p u' v')
      else 0) := by
  refine sum_nonneg fun x _ => mul_nonneg (muR_nonneg hw x) ?_
  split_ifs with hx
  · exact prod_row_nonneg G _ _ _ _ (lam_row_nonpos G hw hw1 hβ htf hR hD hd5 hX x hx)
      (lam_row_nonpos G hw hw1 hβ htf hR hD hd5 hY x (hx.trans hXY))
  · exact le_refl 0

include hw hw1 hβ htf in
/-- **Localising rows and PSD blocks on `R` roots** (219b B(2), 220b Remark 1):
`E[1_ρ(x) L_X(u, v) Z(c_u', c_v')] ≤ 0` for `Z = Σ_j μ_j p_j p_jᵀ` with all `μ_j ≥ 0`, where
the cells are those of the test vertices with respect to the roots `x`. -/
theorem locR_sound {R : ℕ} (hR : PairsCOK R) {d0 : ℚ} (hD : avgDeg G w ≤ d0)
    (hd5 : (d0 : ℝ) ≤ 1 / 5) {X : D2Row} (hX : d2rowOK R d0 X = true)
    {L : List (ℚ × List (ℕ × ℚ))} (hL : muOK L = true) :
    ∑ x : Fin R → V, muR w x *
      (if TmC G R x = X.rkey then
        ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
          (Lrow G d0 (AX G x X.cells) X.p u v * ((zval L (cellR G x u') (cellR G x v') : ℚ) : ℝ))
      else 0) ≤ 0 := by
  refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (muR_nonneg hw x) ?_
  split_ifs with hx
  · exact loc_row_nonpos G _ _ (lam_row_nonpos G hw hw1 hβ htf hR hD hd5 hX x hx) _ L hL
  · exact le_refl 0

end Counterexample2

/-- **Squares on `R` roots**: `E[1_ρ(x) Z(c_u, c_v)] ≥ 0` for `Z = Σ_j μ_j p_j p_jᵀ`, `μ_j ≥ 0`
(true for every weighted graph). -/
theorem sqR_sound {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {R : ℕ} (rho : ℕ)
    {L : List (ℚ × List (ℕ × ℚ))} (hL : muOK L = true) :
    0 ≤ ∑ x : Fin R → V, muR w x *
      (if TmC G R x = rho then
        ∑ u, w u * ∑ v, w v * ((zval L (cellR G x u) (cellR G x v) : ℚ) : ℝ) else 0) := by
  refine sum_nonneg fun x _ => mul_nonneg (muR_nonneg hw x) ?_
  split_ifs
  · exact sq_factor_nonneg w (cellR G x) L hL
  · exact le_refl 0

end Real

/-! ## Instances of the side condition `PairsCOK` used by note 220b -/

theorem pairsCOK4 : PairsCOK 4 := by decide
theorem pairsCOK5 : PairsCOK 5 := by decide
theorem pairsCOK6' : PairsCOK 6 := by decide
theorem pairsCOK7' : PairsCOK 7 := by decide

end E128.L27
