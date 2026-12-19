import L43BaseProject
import L42BaseLine
import L40BaseJoint

/- A per-root compressed table and the remaining 410 integer inequalities.
   Sparse cached rows may be omitted. An uncached row is evaluated exactly,
   never assigned a value on the basis of an assumed graph classification. -/
namespace E128.L43Base
open E128.L29 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L40Base E128.L41Base E128.L42Cut
open E128.L41Base.Pack (readRow)
open E128.L42Base (Data Represents)
open E128.Six (bitsToNat_lt)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

structure Block where
  matrix : Data
  cuts : List (Option ℤ)

def load (q : Block) (k a : ℕ) :=
  match q.cuts.getD a none with
  | none => row 64 a (selected k entries)
  | some w => w

def agrees (q : Block) (k a : ℕ) :=
  match q.cuts.getD a none with
  | none => true
  | some w => decide (w = row 64 a (selected k entries))

structure Ready (k : ℕ) (q : Block) : Prop where
  gram : Represents k q.matrix
  bounded : envelope (selected k entries) = true
  cached : (List.range 64).all (agrees q k) = true

attribute [local irreducible] entries selected row channels E128.L42Base.value

theorem load_eq {q : Block} {k a : ℕ} (h : Ready k q) (ha : a < 64) :
    load q k a = row 64 a (selected k entries) := by
  have he := List.all_eq_true.mp h.cached a (List.mem_range.mpr ha)
  unfold load
  unfold agrees at he
  cases hw : q.cuts.getD a none with
  | none => rfl
  | some w =>
    rw [hw] at he
    exact of_decide_eq_true he

def atSig (q : Block) (k a b : ℕ) (e : Bool) :=
  recover e (readRow 64 (load q k a) b) + E128.L42Base.value k q.matrix a b

theorem block_exact {q : Block} {k a b : ℕ} (h : Ready k q)
    (ha : a < 64) (hb : b < 64) (e : Bool) :
    (atSig q k a b e : ℚ) = (H6 : ℚ)*channels (k,a,b,e) := by
  rw [atSig,load_eq h ha,read_row a e h.bounded hb]
  exact integer_channel h.gram ha hb e

def score (data : ℕ → Block) (m : ℕ) :=
  let s := rawSig m
  atSig (data s.1) s.1 s.2.1 s.2.2.1 s.2.2.2

theorem small_cell (a m : ℕ) : cellM 6 a m < 64 := by
  have h := bitsToNat_lt ((List.finRange 6).map fun i => adjC m i.val a)
  rw [List.length_map,List.length_finRange] at h
  exact h

attribute [local irreducible] pool roots6 table6 amount total H6

theorem score_eq (data : ℕ → Block) (h : ∀ k ∈ roots6, Ready k (data k))
    {m : ℕ} (hm : m ∈ pool) :
    (score data m : ℚ) = (H6 : ℚ) * channels (rawSig m) := by
  have hs : (rawSig m).1 ∈ roots6 := ((pool_exact m).mp hm).2
  have ha : (rawSig m).2.1 < 64 := lt_of_le_of_lt (min_le_left _ _) (small_cell 6 m)
  have hb : (rawSig m).2.2.1 < 64 := max_lt (small_cell 6 m) (small_cell 7 m)
  exact block_exact (h _ hs) ha hb (rawSig m).2.2.2

theorem h6_of_blocks (data : ℕ → Block) (h : ∀ k ∈ roots6, Ready k (data k))
    (ht : ∀ r ∈ T8.toList,
      2*H6*table6.read r*amount r ≤ 100000000000000*40320*total (score data) r) :
    Need table6 sixTerm :=
  h6_of_integers H6 scales.2.2.1 (score data)
    (fun _ hm _ => le_of_eq (score_eq data h hm)) ht

#print axioms load_eq
#print axioms block_exact
#print axioms score_eq
#print axioms h6_of_blocks
end
end E128.L43Base
