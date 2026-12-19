import L46OddGram

/- A compact Gram matrix. All missing coordinates are identified with
   one additional zero coordinate. Each stored row has one or two words. -/
namespace E128.L46Odd
open E128.L38Base (IntFamily decode)
open E128.L38Top (F7 V7)
open E128.L41Base (H6)
open E128.L41Base.Pack (readRow)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

structure Matrix7 where
  width : ℕ
  idx : List ℕ
  words : List (List ℤ)

def support7 (k : ℕ) := (List.range 128).map (fun a => k + 2^21*a)
def index7 (v : List ℕ) (m : ℕ) := v.getD (m/2097152) 128
def col7 (k : ℕ) (d : Matrix7) (a : ℕ) := index7 d.idx (k + 2^21*a)
def colsOK7 (k : ℕ) (d : Matrix7) :=
  (List.range 128).all fun a => decide (col7 k d a < d.width)
def wordsOK7 (d : Matrix7) (l : List IntFamily) :=
  (List.range d.width).all fun i => decide (d.words.getD i [] = l.map (row7 d.width i))
def get7 (k : ℕ) (d : Matrix7) (a b : ℕ) :=
  multiplier * ((d.words.getD (col7 k d a) []).map
    (fun w => readRow d.width w (col7 k d b))).sum

structure Certified7 (k : ℕ) (d : Matrix7) (l : List IntFamily) : Prop where
  restored : source7 k = decode (support7 k) (index7 d.idx) F7 V7 l.flatten
  bounded : l.all admissible = true
  columns : colsOK7 k d = true
  packed : wordsOK7 d l = true

def Represents7 (k : ℕ) (d : Matrix7) : Prop :=
  ∀ a b, a < 128 → b < 128 → (get7 k d a b : ℚ) = (H6 : ℚ)*gram7 k a b

theorem support7_nodup (k : ℕ) : (support7 k).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h
  change k + 2097152*i = k + 2097152*j at h
  omega

theorem supported7 (k a : ℕ) (ha : a < 128) : k + 2^21*a ∈ support7 k :=
  List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩

theorem column_lt {k : ℕ} {d : Matrix7} (h : colsOK7 k d = true)
    {a : ℕ} (ha : a < 128) : col7 k d a < d.width :=
  of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))

attribute [local irreducible] source7 gram7 support7 row7 H6 F7 V7 multiplier
theorem represents7 {k : ℕ} {d : Matrix7} {l : List IntFamily}
    (h : Certified7 k d l) : Represents7 k d := by
  intro a b ha hb
  have hi := column_lt h.columns ha
  have hj := column_lt h.columns hb
  have he : d.words.getD (col7 k d a) [] = l.map (row7 d.width (col7 k d a)) :=
    of_decide_eq_true (List.all_eq_true.mp h.packed _ (List.mem_range.mpr hi))
  rw [get7,he,List.map_map]
  exact gram_scaled k a b _ (support7_nodup k) _ l h.bounded h.restored
    (supported7 _ _ ha) (supported7 _ _ hb) d.width hj

#print axioms support7_nodup
#print axioms represents7
end
end E128.L46Odd
