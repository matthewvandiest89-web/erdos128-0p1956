import E128.L27Thm
import E128.L28Prob
import E128.L28Sym

/-!
# Phase 29 (note 216L): the certificate polynomial of note 220b as one function on nine-label masks

`Fq : ℕ → ℚ` is the certificate of `cert9_blk_0p1956.json` (note 220b, `D ≤ 0.1956`) written as a
kernel-computable function of a colex mask `m` on nine labels (`E128.Seven.TmC`):

* cut rows (`R = 6, 7` roots, labels `0..R−1`; test pair `R, R+1`): `λ · L_X`;
* PSD blocks (`R = 4, 5`; tests `R..R+3`): `L_X(R, R+1) · Z(c_{R+2}, c_{R+3})`;
* products (`R = 4, 5`): `−μ · L_X(R, R+1) · L_Y(R+2, R+3)`;
* squares (`r` roots, two halves of `k` labels): `−Z(code₁, code₂)` with the colex masks of the two
  `(r+k)`-label sub-graphs as codes;
* density: `t · (adj(0, 1) − d₀)`.

The rows and blocks are those of phase 27 (`rows220b`, `blk220b`, `prods`), the squares and `t` are
new data (`L29SqData`). This file proves the **upper side**: in a counterexample (`β > 1/50`,
`D ≤ 0.1956`) the expectation of `Fq` over nine samples is `≤ 0` (`exp_Fq_nonpos`), by expressing
the expectation of every term as the corresponding phase-27 statement (`cert220b_cut/_loc/_prod`)
or as a square (`zsq_nonneg`). The data side conditions used here (block rows on `≤ 5` roots,
the two rows of a product on the same root key, squares inside nine labels) are the kernel checks
of `L29Chk`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L29

noncomputable section

open E128.Six (bitsToNat b2q)
open E128.Seven (cC adjC TmC maskC)
open E128.Eight (SRP)
open E128.SR (LnR b2r)
open E128.L27 (D2Row zval pval muOK cellR AX Lrow lamX muR muR_nonneg rows220b blk220b prods)
open E128.L28 (subMask marg sum_muR adjC_TmC TmC_mod subMask_TmC)

/-! ## Kernel-side definitions -/

/-- The cell of label `a` with respect to the roots `0, …, R−1` of the mask `m`. -/
def cellM (R a m : ℕ) : ℕ := bitsToNat ((List.finRange R).map fun i => adjC m i.val a)

/-- The row function of `X` at the test labels `a, b` of `m` (`d₀ = 489/2500`). -/
def rowV (R : ℕ) (X : D2Row) (a b m : ℕ) : ℚ :=
  E128.Eight.LnQ (489 / 2500) X.p.s X.p.al X.p.be X.p.ga (b2q (X.cells.testBit (cellM R a m)))
    (b2q (X.cells.testBit (cellM R b m))) (b2q (adjC m a b))

/-- A cut row on `q.1` roots with multiplier `λ`. -/
def cutT (q : ℕ × D2Row) (m : ℕ) : ℚ :=
  if m % 2 ^ cC q.1 = q.2.rkey then q.2.p.lam * rowV q.1 q.2 q.1 (q.1 + 1) m else 0

/-- A PSD block row `L_X(u, v) Z(c_u', c_v')`. -/
def locT (q : ℕ × D2Row) (L : List (ℚ × List (ℕ × ℚ))) (m : ℕ) : ℚ :=
  if m % 2 ^ cC q.1 = q.2.rkey then
    rowV q.1 q.2 q.1 (q.1 + 1) m * zval L (cellM q.1 (q.1 + 2) m) (cellM q.1 (q.1 + 3) m)
  else 0

/-- A product row, entering with the sign `−`. -/
def prodT (R : ℕ) (X Y : D2Row) (mu : ℚ) (m : ℕ) : ℚ :=
  if m % 2 ^ cC R = X.rkey then -(mu * (rowV R X R (R + 1) m * rowV R Y (R + 2) (R + 3) m))
  else 0

/-- The second half of a square: roots `0..r−1`, then the labels `r+k .. r+2k−1`. -/
def half2 (r k : ℕ) (a : Fin (r + k)) : ℕ := if a.val < r then a.val else a.val + k

/-- A square on `r` roots with halves of `k` labels, entering with the sign `−`. -/
def sqT (r k rho : ℕ) (L : List (ℚ × List (ℕ × ℚ))) (m : ℕ) : ℚ :=
  if m % 2 ^ cC r = rho then
    -zval L (subMask (r + k) (fun a => a.val) m) (subMask (r + k) (half2 r k) m)
  else 0

/-- The density term `t (adj(0, 1) − d₀)`. -/
def e01T (t : ℚ) (m : ℕ) : ℚ := t * (b2q (adjC m 0 1) - 489 / 2500)

/-- Default row (never used for the certificate: all indices are checked to be in range). -/
def dflt : ℕ × D2Row :=
  (0, { rkey := 0, cells := 0,
        p := { s := 0, al := 0, be := 0, ga := 0, lam := 0, wA := [], wC := [], bP1 := [], bP2 := [],
               bN1 := [], bN2 := [] } })

/-- The row with index `i` of `rows220b`. -/
def rowAt (i : ℕ) : ℕ × D2Row := rows220b.getD i dflt

/-- The cut rows of the certificate: the rows on six (base) and seven (top) roots. -/
def cutRows : List (ℕ × D2Row) := rows220b.filter fun q => decide (6 ≤ q.1)

/-- **The certificate polynomial** of note 220b on nine-label masks, given the squares `sq` and the
density multiplier `t`. -/
def FqOf (sq : List (ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ)))) (t : ℚ) (m : ℕ) : ℚ :=
  (cutRows.map fun q => cutT q m).sum +
  (blk220b.map fun b => locT (rowAt b.1) b.2 m).sum +
  (prods.map fun pr => prodT (rowAt pr.2.1).1 (rowAt pr.2.1).2 (rowAt pr.2.2).2 pr.1 m).sum +
  (sq.map fun s => sqT s.1 s.2.1 s.2.2.1 s.2.2.2 m).sum +
  e01T t m

/-- Side conditions of the block, product and square data (kernel-checked in `L29Chk`). -/
def blkOK : Bool :=
  blk220b.all fun b => decide (b.1 < rows220b.length) && decide ((rowAt b.1).1 ≤ 5)

def prodOK : Bool :=
  prods.all fun pr => decide (pr.2.1 < rows220b.length) && decide (pr.2.2 < rows220b.length) &&
    decide ((rowAt pr.2.1).1 = (rowAt pr.2.2).1) && decide ((rowAt pr.2.1).1 ≤ 5) &&
    decide ((rowAt pr.2.1).2.rkey = (rowAt pr.2.2).2.rkey) && decide (0 ≤ pr.1)

def sqOK (sq : List (ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ)))) : Bool :=
  sq.all fun s => decide (s.1 + (s.2.1 + s.2.1) ≤ 9) && muOK s.2.2.2

/-! ## Casts -/

theorem b2q_cast (b : Bool) : ((b2q b : ℚ) : ℝ) = b2r b := by
  cases b <;> simp [b2q, b2r]

theorem LnQ_cast (d0 : ℚ) (s : ℤ) (al be ga U V e : ℚ) :
    ((E128.Eight.LnQ d0 s al be ga U V e : ℚ) : ℝ) =
      LnR (d0 : ℝ) s (al : ℝ) (be : ℝ) (ga : ℝ) (U : ℝ) (V : ℝ) (e : ℝ) := by
  unfold E128.Eight.LnQ LnR; push_cast; ring

/-! ## Reading a sampled mask -/

section Read

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cellM_TmC {n R : ℕ} (x : Fin n → V) (hR : R ≤ n) (a : ℕ) (ha : a < n) (hRa : R ≤ a) :
    cellM R a (TmC G n x) = cellR G (fun i : Fin R => x (Fin.castLE hR i)) (x ⟨a, ha⟩) := by
  unfold cellM cellR
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hne : Fin.castLE hR i ≠ ⟨a, ha⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  exact adjC_TmC G x hne

theorem adjC_TmC' {n : ℕ} (x : Fin n → V) (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    adjC (TmC G n x) a b = decide (G.Adj (x ⟨a, ha⟩) (x ⟨b, hb⟩)) := by
  have := adjC_TmC G x (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (by simp [Fin.ext_iff, hab])
  simpa using this

theorem b2r_adj (u v : V) : b2r (decide (G.Adj u v)) = E128.adj G u v := by
  by_cases h : G.Adj u v <;> simp [b2r, E128.adj, h]

theorem b2r_mem {R : ℕ} (x : Fin R → V) (cells : ℕ) (v : V) :
    b2r (cells.testBit (cellR G x v)) = if v ∈ AX G x cells then 1 else 0 := by
  unfold AX b2r; simp

/-- The row value read off the sampled mask is the row function `Lrow` of phase 27. -/
theorem rowV_TmC {n R : ℕ} (x : Fin n → V) (hR : R ≤ n) (X : D2Row) (a b : ℕ) (ha : a < n)
    (hb : b < n) (hRa : R ≤ a) (hRb : R ≤ b) (hab : a ≠ b) :
    ((rowV R X a b (TmC G n x) : ℚ) : ℝ) =
      Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G (fun i : Fin R => x (Fin.castLE hR i)) X.cells) X.p
        (x ⟨a, ha⟩) (x ⟨b, hb⟩) := by
  unfold rowV Lrow
  rw [LnQ_cast, b2q_cast, b2q_cast, b2q_cast, cellM_TmC G x hR a ha hRa, cellM_TmC G x hR b hb hRb,
    b2r_mem, b2r_mem, adjC_TmC' G x a b ha hb hab, b2r_adj]

end Read

/-! ## Splitting the samples: roots and test vertices -/

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem muR_append (w : V → ℝ) {R j : ℕ} (x : Fin R → V) (t : Fin j → V) :
    muR w (Fin.append x t) = muR w x * muR w t := by
  unfold muR
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sum_append (w : V → ℝ) {R j : ℕ} (f : (Fin (R + j) → V) → ℝ) :
    ∑ y : Fin (R + j) → V, muR w y * f y =
      ∑ x : Fin R → V, muR w x * ∑ t : Fin j → V, muR w t * f (Fin.append x t) := by
  rw [← (Fin.appendEquiv R j).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have e : (Fin.appendEquiv R j) (x, t) = Fin.append x t := rfl
  rw [e, muR_append]
  ring

theorem sum_cons (w : V → ℝ) {n : ℕ} (f : (Fin (n + 1) → V) → ℝ) :
    ∑ t : Fin (n + 1) → V, muR w t * f t =
      ∑ u, w u * ∑ s : Fin n → V, muR w s * f (Fin.cons u s) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fin.consEquiv_apply, muR, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem sum_fin0 (w : V → ℝ) (c : ℝ) : ∑ t : Fin 0 → V, muR w t * c = c := by
  simp [muR]

theorem sum_fin2 (w : V → ℝ) (g : V → V → ℝ) :
    ∑ t : Fin 2 → V, muR w t * g (t 0) (t 1) = ∑ u, w u * ∑ v, w v * g u v := by
  rw [sum_cons]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  rw [sum_cons]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  exact sum_fin0 w _

theorem sum_fin4 (w : V → ℝ) (g : V → V → V → V → ℝ) :
    ∑ t : Fin 4 → V, muR w t * g (t 0) (t 1) (t 2) (t 3) =
      ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' * g u v u' v' := by
  rw [sum_cons]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  rw [sum_cons]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  rw [sum_cons]
  refine sum_congr rfl fun u' _ => ?_
  congr 1
  rw [sum_cons]
  refine sum_congr rfl fun v' _ => ?_
  congr 1
  exact sum_fin0 w _

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Expectation of a statistic of roots and test vertices.** If the statistic `g` of the
nine-label mask is a function `Φ` of the first `R` samples (roots) and the next `j` (tests),
its expectation is the iterated expectation. -/
theorem exp_split {w : V → ℝ} (hw1 : ∑ v, w v = 1) {R j : ℕ} (h : R + j ≤ 9) (g : ℕ → ℝ)
    (Φ : (Fin R → V) → (Fin j → V) → ℝ)
    (hg : ∀ x9 : Fin 9 → V, g (TmC G 9 x9) =
      Φ (fun i => x9 (Fin.castLE (by omega) i)) (fun b => x9 ⟨R + b.val, by omega⟩)) :
    ∑ x9 : Fin 9 → V, muR w x9 * g (TmC G 9 x9) =
      ∑ x : Fin R → V, muR w x * ∑ t : Fin j → V, muR w t * Φ x t := by
  have hι : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  let Ψ : (Fin (R + j) → V) → ℝ := fun y => Φ (fun i => y (Fin.castAdd j i)) (fun b => y (Fin.natAdd R b))
  have e : ∀ x9 : Fin 9 → V, muR w x9 * g (TmC G 9 x9) = muR w x9 * Ψ (x9 ∘ Fin.castLE h) := by
    intro x9; rw [hg]; rfl
  rw [sum_congr rfl fun x9 _ => e x9, marg hw1 (Fin.castLE h) hι Ψ, sum_append]
  simp only [Ψ, Fin.append_left, Fin.append_right]

end Split

/-! ## Squares are nonnegative (any index set, any weights) -/

theorem zsq_nonneg {ι : Type*} [Fintype ι] (W : ι → ℝ) (c : ι → ℕ) :
    ∀ (L : List (ℚ × List (ℕ × ℚ))), muOK L = true →
      0 ≤ ∑ i, W i * ∑ i', W i' * ((zval L (c i) (c i') : ℚ) : ℝ)
  | [], _ => by simp [zval]
  | q :: L, h => by
    simp only [muOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, hL⟩ := h
    have ih := zsq_nonneg W c L hL
    have e : ∀ a b : ℕ, ((zval (q :: L) a b : ℚ) : ℝ) =
        (q.1 : ℝ) * ((pval q.2 a : ℝ) * (pval q.2 b : ℝ)) + ((zval L a b : ℚ) : ℝ) := by
      intro a b; simp [zval]
    simp only [e, mul_add, sum_add_distrib]
    have e2 : ∑ i, W i * ∑ i', W i' * ((q.1 : ℝ) * ((pval q.2 (c i) : ℝ) * (pval q.2 (c i') : ℝ))) =
        (q.1 : ℝ) * (∑ i, W i * (pval q.2 (c i) : ℝ)) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_sum]
      refine sum_congr rfl fun i' _ => ?_
      ring
    rw [e2]
    have hq' : (0 : ℝ) ≤ q.1 := by exact_mod_cast hq
    have := mul_nonneg hq' (sq_nonneg (∑ i, W i * (pval q.2 (c i) : ℝ)))
    linarith

/-! ## The expectation of every term -/

section Terms

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {w : V → ℝ} (hw1 : ∑ v, w v = 1)

include hw1 in
/-- Cut rows: `E[cutT] = λ · E[1_ρ λ_X]` (the expression of `cert220b_cut`). -/
theorem exp_cutT (q : ℕ × D2Row) (hR : q.1 + 2 ≤ 9) :
    ∑ x9 : Fin 9 → V, muR w x9 * ((cutT q (TmC G 9 x9) : ℚ) : ℝ) =
      (q.2.p.lam : ℝ) * ∑ x : Fin q.1 → V, muR w x *
        (if TmC G q.1 x = q.2.rkey then
          lamX G w ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p else 0) := by
  rw [exp_split G hw1 hR (fun m => ((cutT q m : ℚ) : ℝ)) (fun x t => if TmC G q.1 x = q.2.rkey then
      (q.2.p.lam : ℝ) * Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p (t 0) (t 1) else 0)]
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have := sum_fin2 w (fun u v => (q.2.p.lam : ℝ) * Lrow G ((489 / 2500 : ℚ) : ℝ)
        (AX G x q.2.cells) q.2.p u v)
      rw [this, lamX]
      simp only [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      refine sum_congr rfl fun v _ => ?_
      ring
    · simp
  · intro x9
    unfold cutT
    rw [TmC_mod G (n := 9) (k := q.1) (by omega) x9]
    split_ifs with hx
    · rw [Rat.cast_mul, rowV_TmC G x9 (by omega) q.2 q.1 (q.1 + 1) (by omega) (by omega) (le_refl _)
        (by omega) (by omega)]
      rfl
    · simp

include hw1 in
/-- Block rows: `E[locT]` is the expression of `cert220b_loc`. -/
theorem exp_locT (q : ℕ × D2Row) (L : List (ℚ × List (ℕ × ℚ))) (hR : q.1 + 4 ≤ 9) :
    ∑ x9 : Fin 9 → V, muR w x9 * ((locT q L (TmC G 9 x9) : ℚ) : ℝ) =
      ∑ x : Fin q.1 → V, muR w x *
        (if TmC G q.1 x = q.2.rkey then
          ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
            (Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p u v *
              ((zval L (cellR G x u') (cellR G x v') : ℚ) : ℝ))
        else 0) := by
  rw [exp_split G hw1 hR (fun m => ((locT q L m : ℚ) : ℝ)) (fun x t => if TmC G q.1 x = q.2.rkey then
      Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p (t 0) (t 1) *
        ((zval L (cellR G x (t 2)) (cellR G x (t 3)) : ℚ) : ℝ) else 0)]
  · refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · congr 1
      exact sum_fin4 w (fun u v u' v' => Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x q.2.cells) q.2.p u v *
        ((zval L (cellR G x u') (cellR G x v') : ℚ) : ℝ))
    · simp
  · intro x9
    unfold locT
    rw [TmC_mod G (n := 9) (k := q.1) (by omega) x9]
    split_ifs with hx
    · rw [Rat.cast_mul, rowV_TmC G x9 (by omega) q.2 q.1 (q.1 + 1) (by omega) (by omega) (le_refl _)
        (by omega) (by omega)]
      rw [cellM_TmC G x9 (by omega) (q.1 + 2) (by omega) (by omega),
        cellM_TmC G x9 (by omega) (q.1 + 3) (by omega) (by omega)]
      rfl
    · simp

include hw1 in
/-- Products: `E[prodT] = −μ ·` (the expression of `cert220b_prod`). -/
theorem exp_prodT (R : ℕ) (X Y : D2Row) (mu : ℚ) (hR : R + 4 ≤ 9) :
    ∑ x9 : Fin 9 → V, muR w x9 * ((prodT R X Y mu (TmC G 9 x9) : ℚ) : ℝ) =
      -(mu : ℝ) * ∑ x : Fin R → V, muR w x *
        (if TmC G R x = X.rkey then
          ∑ u, w u * ∑ v, w v * ∑ u', w u' * ∑ v', w v' *
            (Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x X.cells) X.p u v *
              Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x Y.cells) Y.p u' v')
        else 0) := by
  rw [exp_split G hw1 hR (fun m => ((prodT R X Y mu m : ℚ) : ℝ)) (fun x t => if TmC G R x = X.rkey then
      -(mu : ℝ) * (Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x X.cells) X.p (t 0) (t 1) *
        Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x Y.cells) Y.p (t 2) (t 3)) else 0)]
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have := sum_fin4 w (fun u v u' v' => -(mu : ℝ) *
        (Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x X.cells) X.p u v *
          Lrow G ((489 / 2500 : ℚ) : ℝ) (AX G x Y.cells) Y.p u' v'))
      rw [this]
      simp only [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      refine sum_congr rfl fun v _ => ?_
      refine sum_congr rfl fun u' _ => ?_
      refine sum_congr rfl fun v' _ => ?_
      ring
    · simp
  · intro x9
    unfold prodT
    rw [TmC_mod G (n := 9) (k := R) (by omega) x9]
    split_ifs with hx
    · rw [Rat.cast_neg, Rat.cast_mul, Rat.cast_mul,
        rowV_TmC G x9 (by omega) X R (R + 1) (by omega) (by omega) (le_refl _) (by omega) (by omega),
        rowV_TmC G x9 (by omega) Y (R + 2) (R + 3) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [neg_mul]
      rfl
    · simp

theorem half2_lt {r k : ℕ} (h : r + (k + k) ≤ 9) (a : Fin (r + k)) : half2 r k a < 9 := by
  unfold half2; split_ifs <;> omega

/-- The two halves of a square, as sub-tuples. -/
theorem sq_codes {r k : ℕ} (h : r + (k + k) ≤ 9) (x9 : Fin 9 → V) :
    subMask (r + k) (fun a => a.val) (TmC G 9 x9) =
      TmC G (r + k) (Fin.append (fun i : Fin r => x9 (Fin.castLE (by omega) i))
        (fun b : Fin k => x9 ⟨r + b.val, by omega⟩)) ∧
    subMask (r + k) (half2 r k) (TmC G 9 x9) =
      TmC G (r + k) (Fin.append (fun i : Fin r => x9 (Fin.castLE (by omega) i))
        (fun b : Fin k => x9 ⟨r + (k + b.val), by omega⟩)) := by
  constructor
  · have hι : Function.Injective (Fin.castLE (show r + k ≤ 9 by omega)) := Fin.castLE_injective _
    have := subMask_TmC G x9 (Fin.castLE (show r + k ≤ 9 by omega)) hι
    simp only [Fin.coe_castLE] at this
    rw [this]
    congr 1
    funext a
    refine Fin.addCases (fun i => ?_) (fun b => ?_) a
    · simp only [Function.comp, Fin.append_left]; rfl
    · simp only [Function.comp, Fin.append_right]; rfl
  · let ι : Fin (r + k) → Fin 9 := fun a => ⟨half2 r k a, half2_lt h a⟩
    have hι : Function.Injective ι := by
      intro a b hab
      have := congrArg Fin.val hab
      simp only [ι, half2] at this
      apply Fin.ext
      split_ifs at this <;> omega
    have := subMask_TmC G x9 ι hι
    simp only [ι] at this
    rw [this]
    congr 1
    funext a
    refine Fin.addCases (fun i => ?_) (fun b => ?_) a
    · simp only [Function.comp, Fin.append_left]
      congr 1; apply Fin.ext; simp [half2]
    · simp only [Function.comp, Fin.append_right]
      congr 1; apply Fin.ext; simp [half2]; omega

include hw1 in
/-- Squares: `E[sqT] ≤ 0` (the expectation is minus a sum of squares). -/
theorem exp_sqT_nonpos (hw : ∀ v, 0 ≤ w v) (r k rho : ℕ) (L : List (ℚ × List (ℕ × ℚ)))
    (hL : muOK L = true) (h : r + (k + k) ≤ 9) :
    ∑ x9 : Fin 9 → V, muR w x9 * ((sqT r k rho L (TmC G 9 x9) : ℚ) : ℝ) ≤ 0 := by
  rw [exp_split G hw1 h (fun m => ((sqT r k rho L m : ℚ) : ℝ)) (fun x t => if TmC G r x = rho then
      -((zval L (TmC G (r + k) (Fin.append x (fun b : Fin k => t (Fin.castAdd k b))))
          (TmC G (r + k) (Fin.append x (fun b : Fin k => t (Fin.natAdd k b)))) : ℚ) : ℝ) else 0)]
  · refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (muR_nonneg hw x) ?_
    split_ifs with hx
    · rw [sum_append w (R := k) (j := k)]
      simp only [Fin.append_left, Fin.append_right, mul_neg, sum_neg_distrib, neg_nonpos]
      exact zsq_nonneg (fun h1 : Fin k → V => muR w h1)
        (fun h1 => TmC G (r + k) (Fin.append x h1)) L hL
    · simp
  · intro x9
    unfold sqT
    rw [TmC_mod G (n := 9) (k := r) (by omega) x9]
    obtain ⟨c1, c2⟩ := sq_codes G h x9
    split_ifs with hx
    · rw [c1, c2, Rat.cast_neg]; rfl
    · simp

include hw1 in
/-- The density term: `E[e01T] = t (D − d₀)`. -/
theorem exp_e01T (t : ℚ) :
    ∑ x9 : Fin 9 → V, muR w x9 * ((e01T t (TmC G 9 x9) : ℚ) : ℝ) =
      (t : ℝ) * (avgDeg G w - ((489 / 2500 : ℚ) : ℝ)) := by
  rw [exp_split G hw1 (R := 2) (j := 0) (by norm_num) (fun m => ((e01T t m : ℚ) : ℝ))
      (fun x _ => (t : ℝ) * (E128.adj G (x 0) (x 1) - ((489 / 2500 : ℚ) : ℝ)))]
  · simp only [sum_fin0]
    have := sum_fin2 w (fun u v => (t : ℝ) * (E128.adj G u v - ((489 / 2500 : ℚ) : ℝ)))
    rw [this, avgDeg, E128.bil]
    have e : ∀ u v, w u * (w v * ((t : ℝ) * (E128.adj G u v - ((489 / 2500 : ℚ) : ℝ)))) =
        (t : ℝ) * (E128.adj G u v * w u * w v) -
          ((t : ℝ) * ((489 / 2500 : ℚ) : ℝ)) * (w u * w v) := by intro u v; ring
    simp only [mul_sum, e, sum_sub_distrib]
    simp only [← mul_sum]
    rw [hw1]
    simp only [mul_one, hw1]
    ring
  · intro x9
    unfold e01T
    rw [Rat.cast_mul, Rat.cast_sub, b2q_cast, adjC_TmC' G x9 0 1 (by norm_num) (by norm_num) (by norm_num),
      b2r_adj]
    rfl

end Terms

/-! ## Lists of terms -/

section Lists

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exp_list {α : Type*} (w : V → ℝ) (L : List α) (f : α → ℕ → ℚ) :
    ∑ x : Fin 9 → V, muR w x * (((L.map fun a => f a (TmC G 9 x)).sum : ℚ) : ℝ) =
      (L.map fun a => ∑ x : Fin 9 → V, muR w x * ((f a (TmC G 9 x) : ℚ) : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add, sum_add_distrib, ih]

theorem list_sum_nonpos {α : Type*} (L : List α) (g : α → ℝ) (h : ∀ a ∈ L, g a ≤ 0) :
    (L.map g).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    linarith

end Lists

end

end E128.L29
