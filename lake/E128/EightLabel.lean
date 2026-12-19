import E128.SevenLabel

/-!
# Phase 6: eight-label certificates (six roots, two test vertices; note 210b)

Labels `0, …, 5` are roots, `6` and `7` test vertices. A labelled graph on eight labels is the
triple `(m6, S6, S7)`: `m6` the colexicographic mask on the roots, `S6` the neighbourhood of `x₆`
among `x₀, …, x₅`, `S7` that of `x₇` among `x₀, …, x₆`; its mask is
`ext 7 (ext 6 m6 S6) S7`.

**Kernel design.** The checks of phase 5 cost one permutation check per labelled graph; here
orbit indices are *propagated*: every 6-label mask comes with a code `(k₆, σ₆)`,
`m6 = σ₆·R₆[k₆]`, and two extension tables give the orbit of every extension. Only the orbit
index of each of the 4,682,270 labelled graphs is computed, by table lookups. A value is a pair
of natural numbers `(X, Y)` standing for `X − Y`; they are accumulated per orbit in two packed
natural numbers.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.Eight

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt lowQ lowR lowQ_cast b2q b2q_cast tauQ
  Lval inner_flag Lval_neg sum_cons_split sq_two sq_four sq_six sum_list_swap list_sum_ind
  list_regroup list_sum_nonpos list_sum_nonneg)
open E128.Seven (pairsC cC maskC adjC pairMask idx3 TmC)

/-! ## Kernel-side definitions -/

/-- Extension of an `n`-label mask by vertex `n` with neighbourhood `S`. -/
def ext (n m S : ℕ) : ℕ := m + 2 ^ cC n * S

/-- `S` is independent in the `n`-label mask `m`. -/
def indepB (n m S : ℕ) : Bool := m &&& pairMask n S == 0

/-- Depth-first generation of the triangle-free labelled graphs. -/
def genD : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (genD n).flatMap fun m => ((List.range (2 ^ n)).filter (indepB n m)).map (ext n m)

/-- A map `Fin n → Fin n` coded in base `n`. -/
def decodeP (n c : ℕ) (i : Fin n) : Fin n := ⟨c / n ^ i.val % n, Nat.mod_lt _ i.pos⟩

def permOKN (n c : ℕ) : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b =>
    a == b || decodeP n c a != decodeP n c b

/-- Relabelling: `σ·m` has `i ∼ j` iff `σ i ∼ σ j` in `m`. -/
def permN (n m : ℕ) (σ : Fin n → Fin n) : ℕ := maskC n fun i j => adjC m (σ i) (σ j)

/-- Image of the set `S` under the map with code `c`. -/
def imgc (n c S : ℕ) : ℕ :=
  ((List.range n).map fun i => if S.testBit i then 2 ^ (c / n ^ i % n) else 0).foldr (· ||| ·) 0

/-- Slot `k` of width `w` of a packed number. -/
def slot (w P k : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul w k)) (Nat.pow 2 w)

/-- Evaluates `x` (to a numeral in the kernel) before passing it on. -/
def force {α : Sort*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Sort*} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

/-- Two-level slot lookup (the row `b / 32` is shared between lookups). -/
def slot2 (w P b : ℕ) : ℕ :=
  force (Nat.div b 32) fun j => slot w (slot (Nat.mul w 32) P j) (Nat.mod b 32)

/-! ### List combinators by plain recursors (cheap kernel reduction) -/

def lmap {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ r => f x :: r) l

def lfilter {α : Type} (p : α → Bool) (l : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun x _ r => cond (p x) (x :: r) r) l

def lapp {α : Type} (l1 l2 : List α) : List α :=
  List.rec (motive := fun _ => List α) l2 (fun x _ r => x :: r) l1

def lflat {α β : Type} (f : α → List β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ r => lapp (f x) r) l

/-! ## Certificates -/

/-- A cut row: root mask `rkey` (colex, six labels), cells, orientation, `z`, `λ`, and eight
pairs `(p, n)` with `p − n ≤ Q·λ·L(U, V, e)`, at index `4U + 2V + e`. -/
structure Row8 where
  rkey : ℕ
  cells : ℕ
  pos : Bool
  z : ℚ
  lam : ℚ
  vals : List (ℕ × ℕ)

/-- A group of squares with the same root key: pairs `(c, U)`, `U` the packed vector `u + OU`
(slot width `WG`, 512 slots). -/
structure Grp8 where
  key : ℕ
  sqs : List (ℕ × ℕ)

structure Cert8 where
  d0 : ℚ
  Q : ℚ
  WG : ℕ
  WY : ℕ
  OU : ℕ
  rows : List Row8
  g0 : List (ℕ × ℕ)
  g2 : List Grp8
  g4 : List Grp8
  g6 : List Grp8

/-- Orbit tables (packed) and accumulator parameters. -/
structure Tab8 where
  R6 : List ℕ
  R7 : List ℕ
  R8 : List ℕ
  W6 : ℕ
  E6 : ℕ
  TC : ℕ
  IM : ℕ
  E7 : ℕ
  T8 : ℕ
  WA : ℕ
  B : ℕ

def psum (L : List (ℕ × ℕ)) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0) (fun x _ r => (Nat.add x.1 r.1, Nat.add x.2 r.2)) L

/-- For a fixed first key `a`: `(Σ⁺ t·U, Σ⁻ t·U, Σ⁺ t, Σ⁻ t)`, `t = c·|u(a)|`, split by the sign
of `u(a) = slot U a − OU`. -/
def growA (W OU a : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | [], P, N, sP, sN => (P, N, sP, sN)
  | q :: g, P, N, sP, sN =>
    cond (Nat.ble OU (slot W q.2 a))
      (force (Nat.mul q.1 (Nat.sub (slot W q.2 a) OU)) fun t =>
        force (Nat.add P (Nat.mul t q.2)) fun P' => force (Nat.add sP t) fun sP' =>
          growA W OU a g P' N sP' sN)
      (force (Nat.mul q.1 (Nat.sub OU (slot W q.2 a))) fun t =>
        force (Nat.add N (Nat.mul t q.2)) fun N' => force (Nat.add sN t) fun sN' =>
          growA W OU a g P N' sP sN')

/-- `Σ c·u(a)·u(b)` over a group, as a pair `(X, Y)` with `X − Y` the value. -/
def gq (C : Cert8) (g : List (ℕ × ℕ)) (a b : ℕ) : ℕ × ℕ :=
  let t := growA C.WG C.OU a g 0 0 0 0
  (Nat.add (slot2 C.WG t.1 b) (Nat.mul C.OU t.2.2.2),
    Nat.add (slot2 C.WG t.2.1 b) (Nat.mul C.OU t.2.2.1))

def gsq (C : Cert8) (G : List Grp8) (k a b : ℕ) : ℕ × ℕ :=
  psum (lmap (fun g => gq C g.sqs a b) (lfilter (fun g => Nat.beq g.key k) G))

def rowsV (C : Cert8) (m6 S6 S7 : ℕ) : ℕ × ℕ :=
  psum (lmap (fun r =>
    r.vals.getD (idx3 (r.cells.testBit S6) (r.cells.testBit (Nat.mod S7 64)) (S7.testBit 6)) (0, 0))
    (lfilter (fun r => Nat.beq r.rkey m6) C.rows))

/-- Block keys (see the key lemmas). -/
def b4 (S6 S7 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mod S6 16) (Nat.mul 16 (Nat.mod S7 16))) (Nat.mul 256 (Nat.div S7 64))
def b2 (m6 S6 S7 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.mod (Nat.div m6 1024) 4) (Nat.mul 4 (Nat.mod S6 4)))
    (Nat.mul 16 (Nat.div S6 32))) (Nat.mul 32 (Nat.mod S7 4))) (Nat.mul 128 (Nat.div S7 32))
def b0 (m6 S6 S7 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mod (Nat.div m6 16384) 2) (Nat.mul 2 (Nat.div S6 16)))
    (Nat.mul 8 (Nat.div S7 16))

/-- `Q·Φ − 1` on the labelled graph `(m6, S6, S7)`, as a pair `(X, Y)` meaning `X − Y`. -/
def val (C : Cert8) (m6 S6 S7 : ℕ) : ℕ × ℕ :=
  let r := rowsV C m6 S6 S7
  let q6 := gsq C C.g6 m6 S6 (Nat.mod S7 64)
  let q4 := gsq C C.g4 (Nat.mod m6 64) (Nat.div m6 64) (b4 S6 S7)
  let q2 := gsq C C.g2 (Nat.mod m6 2) (Nat.mod (Nat.div m6 2) 512) (b2 m6 S6 S7)
  let q0 := gq C C.g0 (Nat.mod m6 64) (b0 m6 S6 S7)
  (Nat.add (Nat.add (Nat.add (Nat.add r.1 q6.2) q4.2) q2.2) q0.2,
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add r.2 q6.1) q4.1) q2.1) q0.1) 1)

/-- The labelled graphs below a state `(m6, k₆, σ₆)`: (mask, orbit, value). -/
def leaves (C : Cert8) (T : Tab8) (st : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let J6 := lmap (fun S => (S, imgc 6 st.2.2 S)) (lfilter (indepB 6 st.1) (List.range 64))
  let e6 := slot (Nat.mul T.W6 64) T.E6 st.2.1
  lflat (fun p =>
    let e := slot T.W6 e6 p.2
    let im := slot 896 T.IM (Nat.div e 128)
    let e7 := slot 1152 T.E7 (Nat.mod e 128)
    lapp (lmap (fun q => (ext 7 (ext 6 st.1 p.1) q.1, slot 9 e7 (slot 7 im q.2),
        val C st.1 p.1 q.1)) J6)
      (lmap (fun q => (ext 7 (ext 6 st.1 p.1) (q.1 + 64),
        slot 9 e7 (slot 7 im (Nat.add q.2 64)), val C st.1 p.1 (Nat.add q.1 64)))
        (lfilter (fun q => Nat.beq (Nat.land q.1 p.1) 0) J6))) J6

/-- Packed accumulation, orbit `k` at slot `k` (width `W`); every value below `B`. -/
def accum (W B : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → Option (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ → Option (ℕ × ℕ)) (fun a b => some (a, b))
    (fun e _ r a b => cond (Nat.blt e.2.2.1 B && Nat.blt e.2.2.2 B)
      (force (Nat.add a (Nat.shiftLeft e.2.2.1 (Nat.mul W e.2.1))) fun a' =>
        force (Nat.add b (Nat.shiftLeft e.2.2.2 (Nat.mul W e.2.1))) fun b' => r a' b')
      none) L

/-- A state `(m6, k₆, σ₆)` is valid: `m6 = σ₆·R₆[k₆]`. -/
def stOK (T : Tab8) (st : ℕ × ℕ × ℕ) : Bool :=
  decide (st.2.1 < T.R6.length) && permOKN 6 st.2.2 &&
    permN 6 (T.R6.getD st.2.1 0) (decodeP 6 st.2.2) == st.1

def run (C : Cert8) (T : Tab8) (sts : List (ℕ × ℕ × ℕ)) : Option (ℕ × ℕ) :=
  cond (sts.all (stOK T)) (accum T.WA T.B (lflat (leaves C T) sts) 0 0) none

end E128.Eight
