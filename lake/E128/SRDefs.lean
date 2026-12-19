import E128.EightChecks

/-!
# Phase 10: strengthened cut rows of note 218b — kernel-side definitions and checks

A certificate of note 218b is an eight-label certificate `C : Cert8` (rows, squares; evaluated
by the unchanged kernel computation `run` of phase 6) together with a list `P : List SRP` of
row parameters, aligned with `C.rows`. For a row with parameters
`(s, α, β, γ, λ)` the row function is

`L(U, V, e) = U(1−V)e + s(d₀U − Ue) − α − β(U + V − 1) − γ(2U − 1)(2V − 1)`,

and the stored values must satisfy `p − n ≤ Q·λ·L(U, V, e)`. The flags `uA`, `uC` of note 218b
are given by witness triples of roots (`wA`, `wC`); the validity of the quadratic
`α + βm + γm²` against the bound function `g_s(m; d₀)` is certified by Bernstein subdivision
(breakpoint lists `bP1`, `bP2`, `bN1`, `bN2`, see `SRSound`).
-/

set_option linter.unusedSectionVars false

namespace E128.Eight

open E128.Six (tauQ b2q)
open E128.Seven (idx3)

/-- Row parameters of note 218b. -/
structure SRP where
  s : ℤ
  al : ℚ
  be : ℚ
  ga : ℚ
  lam : ℚ
  wA : List ℕ
  wC : List ℕ
  bP1 : List ℚ
  bP2 : List ℚ
  bN1 : List ℚ
  bN2 : List ℚ

/-- The row function of note 218b. -/
def LnQ (d0 : ℚ) (s : ℤ) (al be ga U V e : ℚ) : ℚ :=
  U * (1 - V) * e + (s : ℚ) * (d0 * U - U * e) - al - be * (U + V - 1) - ga * ((2 * U - 1) * (2 * V - 1))

/-- The roots `i, j, k` meet every cell (independent in `rk`) that lies inside (`inside = true`) or
outside (`inside = false`) the cell list. -/
def coverOK (rk cells : ℕ) (inside : Bool) : List ℕ → Bool
  | [i, j, k] => decide (i < 6) && decide (j < 6) && decide (k < 6) &&
      (List.range 64).all fun c => (cells.testBit c != inside) || !indepB 6 rk c ||
        c.testBit i || c.testBit j || c.testBit k
  | _ => false

/-- The flag value: `1` if a witness is given. -/
def flagQ (w : List ℕ) : ℚ := if w.isEmpty then 0 else 1

/-- The weights `(c_P, c_N)` of the gain `G2` (note 218b §2). -/
def cPN (s : ℤ) (uA uC : ℚ) : ℚ × ℚ :=
  if s = 1 then (1, uC) else if s = -1 then (uA, 1) else ((1 + uA) / 2, (1 + uC) / 2)

/-- Piece I (`0 ≤ t ≤ 3/34`), side `sg` (`m = 2·sg·t`), multiplied by `1/2 − t`: coefficients in `t`. -/
def poly1 (d0 al be ga c sg : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let e0 := al - (d0 / 2 - tauQ / 4)
  let e1 := 2 * sg * be - (d0 - tauQ)
  let e2 := 4 * ga + tauQ
  (e0 / 2, e1 / 2 - e0, e2 / 2 - e1 + tauQ * c / 2, tauQ - e2)

/-- Piece II (`3/34 ≤ t ≤ 1/2`). -/
def poly2 (d0 al be ga c sg : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let e0 := al - (d0 / 2 - tauQ / 4)
  let e1 := 2 * sg * be - (d0 - tauQ)
  let e2 := 4 * ga + tauQ
  (e0 + 9 * tauQ * c / 1120, e1 + 9 * tauQ * (c + 1) / 560, e2 + 9 * tauQ / 280, 0)

/-- The four Bernstein coefficients of a cubic on `[l, r]` are `≥ 0`. -/
def bernOK (f : ℚ × ℚ × ℚ × ℚ) (l r : ℚ) : Bool :=
  let h := r - l
  let a0 := f.1 + f.2.1 * l + f.2.2.1 * l * l + f.2.2.2 * l * l * l
  let a1 := h * (f.2.1 + 2 * f.2.2.1 * l + 3 * f.2.2.2 * l * l)
  let a2 := h * h * (f.2.2.1 + 3 * f.2.2.2 * l)
  let a3 := h * h * h * f.2.2.2
  decide (0 ≤ a0) && decide (0 ≤ a0 + a1 / 3) && decide (0 ≤ a0 + 2 * a1 / 3 + a2 / 3) &&
    decide (0 ≤ a0 + a1 + a2 + a3)

/-- A chain of breakpoints from `x` to `hi` with nonnegative Bernstein coefficients on every step. -/
def chk (f : ℚ × ℚ × ℚ × ℚ) (hi : ℚ) : ℚ → List ℚ → Bool
  | x, [] => decide (x = hi)
  | x, y :: ys => decide (x < y) && bernOK f x y && chk f hi y ys

def chainOK (f : ℚ × ℚ × ℚ × ℚ) (lo hi : ℚ) : List ℚ → Bool
  | [] => false
  | x :: ys => decide (x = lo) && !ys.isEmpty && chk f hi x ys

/-- The quadratic of the row dominates the bound function (four chains). -/
def validOK (d0 : ℚ) (p : SRP) : Bool :=
  let c := cPN p.s (flagQ p.wA) (flagQ p.wC)
  chainOK (poly1 d0 p.al p.be p.ga c.1 1) 0 (3 / 34) p.bP1 &&
    chainOK (poly2 d0 p.al p.be p.ga c.1 1) (3 / 34) (1 / 2) p.bP2 &&
    chainOK (poly1 d0 p.al p.be p.ga c.2 (-1)) 0 (3 / 34) p.bN1 &&
    chainOK (poly2 d0 p.al p.be p.ga c.2 (-1)) (3 / 34) (1 / 2) p.bN2

/-- Values of a row against `Q·λ·L`. -/
def valsOK (d0 Q : ℚ) (r : Row8) (p : SRP) : Bool :=
  [false, true].all fun b1 => [false, true].all fun b2 => [false, true].all fun b3 =>
    decide ((((r.vals.getD (idx3 b1 b2 b3) (0, 0)).1 : ℚ) -
        ((r.vals.getD (idx3 b1 b2 b3) (0, 0)).2 : ℚ)) ≤
      Q * p.lam * LnQ d0 p.s p.al p.be p.ga (b2q b1) (b2q b2) (b2q b3))

/-- Side conditions of one row (without the validity chains). -/
def rowSR (d0 Q : ℚ) (r : Row8) (p : SRP) : Bool :=
  decide (0 ≤ p.lam) && (decide (p.s = 1) || decide (p.s = -1) || decide (p.s = 0)) &&
    (p.wA.isEmpty || coverOK r.rkey r.cells true p.wA) &&
    (p.wC.isEmpty || coverOK r.rkey r.cells false p.wC) && valsOK d0 Q r p

/-- All rows paired with their parameters. -/
def rowsSR (d0 Q : ℚ) : List Row8 → List SRP → Bool
  | [], [] => true
  | r :: rs, p :: ps => rowSR d0 Q r p && rowsSR d0 Q rs ps
  | _, _ => false

/-- All validity chains. -/
def validAll (d0 : ℚ) (P : List SRP) : Bool := P.all (validOK d0)

/-- Global conditions. -/
def globSR (C : Cert8) : Bool := decide (tauQ < C.d0) && decide (C.d0 < 1 / 5) && decide (0 < C.Q)

end E128.Eight
