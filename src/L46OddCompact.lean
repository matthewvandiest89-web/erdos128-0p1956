import L46OddMatrix
import L46OddCuts
import L36TopCover

/- Compress cut columns using the same index as the Gram matrix.
   Only the admissible columns need cached values. -/
namespace E128.L46Odd
open E128.L27 E128.L33Top E128.L36Top E128.L42Cut
open E128.L41Base (H6 K6 L6)
open E128.L41Base.Pack (readRow)
open E128.L38Top (H7 bitZ)
open E128.Eight (I7 mem_I7)
open E128.Six (bitsToNat)
open E128.Seven (bitsToNat_ofFn_testBit)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def short (n : ℕ) (u : List ℕ) (v : Entry) : Entry :=
  {v with cells := bitsToNat ((List.finRange n).map fun i =>
    v.cells.testBit (u.getD i.val 0))}

theorem bit_short {n : ℕ} (u : List ℕ) (v : Entry) {i : ℕ} (hi : i < n) :
    (short n u v).cells.testBit i = v.cells.testBit (u.getD i 0) :=
  bitsToNat_ofFn_testBit (fun j : Fin n => v.cells.testBit (u.getD j.val 0)) ⟨i,hi⟩

theorem short_eq {n : ℕ} (u : List ℕ) (v : Entry) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : Bool) :
    evalZ i j e (short n u v) = evalZ (u.getD i 0) (u.getD j 0) e v := by
  let w := short n u v
  change K6 * (main v (w.cells.testBit i) (w.cells.testBit j) + L6 * bitZ e *
    slope v (w.cells.testBit i) (w.cells.testBit j)) = _
  unfold w
  rw [bit_short u v hi,bit_short u v hj]
  rfl

structure Block7 where
  matrix : Matrix7
  cells : List ℕ
  words : List (List ℤ)

def load7 (d : Block7) (i j : ℕ) (e : Bool) :=
  ((d.words.getD i []).map fun w => recover e (readRow d.matrix.width w j)).sum
def scaled7 (d : Block7) (k a b : ℕ) (e : Bool) :=
  load7 d (col7 k d.matrix a) (col7 k d.matrix b) e + get7 k d.matrix a b
def score7 (d : Block7) (s : Sig) :=
  scaled7 d s.1 s.2.1 s.2.2.1 s.2.2.2 / multiplier

def back7 (k : ℕ) (d : Block7) (a : ℕ) :=
  let i := col7 k d.matrix a
  decide (i < d.matrix.width) && decide (d.cells.getD i 0 = a)
def matched7 (d : Block7) (p : List (List Entry)) :=
  (List.range d.matrix.width).all fun i =>
    decide (d.words.getD i [] = p.map (row d.matrix.width i))

structure Ready7 (z : List Entry) (k : ℕ) (d : Block7) (p : List (List Entry)) : Prop where
  gram : Represents7 k d.matrix
  inverse : (I7 k).all (back7 k d) = true
  decoded : p.flatten = (selected k z).map (short d.matrix.width d.cells)
  bounded : p.all envelope = true
  cached : matched7 d p = true

theorem back_ok {k : ℕ} {d : Block7} (h : (I7 k).all (back7 k d) = true)
    {a : ℕ} (ha : a ∈ I7 k) :
    col7 k d.matrix a < d.matrix.width ∧ d.cells.getD (col7 k d.matrix a) 0 = a := by
  have he := List.all_eq_true.mp h a ha
  simpa only [back7,Bool.and_eq_true,decide_eq_true_eq] using he

attribute [local irreducible] rows220b project7 selected short evalZ H6 H7 multiplier
  I7 gram7 blocks cuts value row get7

theorem exact7 {z : List Entry} (hz : project7 rows220b = z.map restore)
    {k : ℕ} {d : Block7} {p : List (List Entry)} (h : Ready7 z k d p)
    {a b : ℕ} (ha : a ∈ I7 k) (hb : b ∈ I7 k) (e : Bool) :
    (scaled7 d k a b e : ℚ) = (H6 : ℚ) * value (k,a,b,e) := by
  obtain ⟨hi,hi'⟩ := back_ok h.inverse ha
  obtain ⟨hj,hj'⟩ := back_ok h.inverse hb
  have hw : d.words.getD (col7 k d.matrix a) [] =
      p.map (row d.matrix.width (col7 k d.matrix a)) :=
    of_decide_eq_true (List.all_eq_true.mp h.cached _ (List.mem_range.mpr hi))
  have hl : load7 d (col7 k d.matrix a) (col7 k d.matrix b) e =
      cutParts7 d.matrix.width (col7 k d.matrix a) (col7 k d.matrix b) e p := by
    rw [load7,hw,List.map_map]
    rfl
  have he : (p.flatten.map (evalZ (col7 k d.matrix a) (col7 k d.matrix b) e)).sum =
      ((selected k z).map (evalZ a b e)).sum := by
    rw [h.decoded,List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun v _ => ?_
    rw [Function.comp_apply,short_eq d.cells v hi hj e,hi',hj']
  have hg := h.gram a b (mem_I7 ha).1 (mem_I7 hb).1
  rw [scaled7,hl,batches7 _ _ _ _ _ h.bounded hj,he,Int.cast_add,projected,← hz,hg]
  unfold project7
  rw [stripped,← mul_add]
  unfold value cuts gram7 E128.L29.cutRows
  rfl

def Active7 (k : ℕ) (d : Block7) : Prop :=
  ∀ a ∈ I7 k, ∀ b ∈ I7 k, ∀ e : Bool,
    (score7 d (k,a,b,e) : ℚ) ≤ (H7 : ℚ)*value (k,a,b,e)

theorem active7 {z : List Entry} (hz : project7 rows220b = z.map restore)
    {k : ℕ} {d : Block7} {p : List (List Entry)} (h : Ready7 z k d p) :
    Active7 k d := fun _ ha _ hb e => downscale (exact7 hz h ha hb e)

#print axioms short_eq
#print axioms exact7
#print axioms active7
end
end E128.L46Odd
