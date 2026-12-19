import E128.EightLabel

/-!
# Phase 6: the finite checks on the tables and the certificate

Kept apart from `EightLabel.lean` (the kernel computation of the orbit sums), so that the piece
lemmas do not depend on this file.
-/

set_option linter.unusedSectionVars false

namespace E128.Eight

open E128.Six (lowQ b2q tauQ)
open E128.Seven (idx3)

/-! ## Table and certificate checks -/

/-- Representatives are normalised. -/
def repsOK (n : ℕ) (L : List ℕ) : Bool := L.all fun R => permN n R (fun i => i) == R

/-- Extension table of level 6, orbit `k₆`: for every independent `S`, the code `e` gives
`ext 6 R₆[k₆] S = τ·R₇[e % 128]` with `τ` coded in row `e / 128` of `TC`, and row `e / 128` of
`IM` is the image table of `τ`. -/
def e6OK (T : Tab8) (k6 : ℕ) : Bool :=
  let R := T.R6.getD k6 0
  let e6 := slot (Nat.mul T.W6 64) T.E6 k6
  (List.range 64).all fun S => !indepB 6 R S ||
    (let e := slot T.W6 e6 S
     let c := slot 20 T.TC (Nat.div e 128)
     let im := slot 896 T.IM (Nat.div e 128)
     decide (Nat.mod e 128 < T.R7.length) && permOKN 7 c &&
       permN 7 (T.R7.getD (Nat.mod e 128) 0) (decodeP 7 c) == ext 6 R S &&
       (List.range 128).all fun Y => slot 7 im Y == imgc 7 c Y)

/-- Extension table of level 7, orbit `k₇`. -/
def e7OK (T : Tab8) (k7 : ℕ) : Bool :=
  let R := T.R7.getD k7 0
  let e7 := slot 1152 T.E7 k7
  (List.range 128).all fun S => !indepB 7 R S ||
    (let k8 := slot 9 e7 S
     let c := slot 24 T.T8 (128 * k7 + S)
     decide (k8 < T.R8.length) && permOKN 8 c &&
       permN 8 (T.R8.getD k8 0) (decodeP 8 c) == ext 7 R S)

/-- A group of squares: the packing has no overflow. -/
def grpOK (C : Cert8) (g : List (ℕ × ℕ)) : Bool :=
  decide ((g.map Prod.fst).sum * 2 ^ (2 * C.WY) ≤ 2 ^ C.WG) &&
    g.all fun q => decide (q.2 < 2 ^ (C.WG * 512)) &&
      (List.range 512).all fun b => decide (slot C.WG q.2 b < 2 ^ C.WY)

def datOK (C : Cert8) : Bool :=
  decide (C.OU ≤ 2 ^ C.WY) && grpOK C C.g0 && C.g2.all (fun g => grpOK C g.sqs) &&
    C.g4.all (fun g => grpOK C g.sqs) && C.g6.all (fun g => grpOK C g.sqs)

/-- Row values are at most `Q·λ·L`; `τ ≤ d₀`, `Q > 0`, `λ ≥ 0`, `z > 0`. -/
def convOK8 (C : Cert8) : Bool :=
  decide (tauQ ≤ C.d0) && decide (0 < C.Q) &&
    C.rows.all fun r => decide (0 ≤ r.lam) && decide (0 < r.z) &&
      [false, true].all fun b1 => [false, true].all fun b2 => [false, true].all fun b3 =>
        decide ((((r.vals.getD (idx3 b1 b2 b3) (0, 0)).1 : ℚ) -
            ((r.vals.getD (idx3 b1 b2 b3) (0, 0)).2 : ℚ)) ≤
          C.Q * r.lam * lowQ C.d0 r.z r.pos (b2q b1) (b2q b2) (b2q b3))

/-- The totals: every orbit sum of `Q·Φ − 1` is `≥ 0`, and the slots cannot overflow. -/
def finOK8 (T : Tab8) (TP TN : ℕ) : Bool :=
  decide (0 < T.B) && decide (T.B * 2 ^ 28 ≤ 2 ^ T.WA) &&
    (List.range T.R8.length).all fun k => decide (slot T.WA TN k ≤ slot T.WA TP k)

end E128.Eight
