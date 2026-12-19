import L41BasePack

/- Exact class-local matrix in 512-bit signed digits. The final index
   represents every missing cell by one zero column and one zero row. -/
namespace E128.L42Base
open E128.L38Base (IntFamily decode)
open E128.L41Base E128.L41Base.Pack
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 100000

structure Data where
  width : ℕ
  idx : List ℕ
  words : List ℤ

def col (k : ℕ) (d : Data) (a : ℕ) := index d.idx (k + 2^15*a)
def value (k : ℕ) (d : Data) (a b : ℕ) :=
  readRow d.width (d.words.getD (col k d a) 0) (col k d b)
def columnsOK (k : ℕ) (d : Data) :=
  (List.range 64).all fun a => decide (col k d a < d.width)
def wordsOK (d : Data) (L : IntFamily) :=
  (List.range d.width).all fun i => decide (d.words.getD i 0 = packRow d.width i L)

structure Correct (k : ℕ) (d : Data) (L : IntFamily) : Prop where
  restored : source k = decode (support k) (index d.idx) F6 V6 L
  envelope : within L = true
  columns : columnsOK k d = true
  packed : wordsOK d L = true

theorem col_lt {k : ℕ} {d : Data} (h : columnsOK k d = true)
    {a : ℕ} (ha : a < 64) : col k d a < d.width :=
  of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))

theorem exact_value {k : ℕ} {d : Data} {L : IntFamily}
    (h : Correct k d L) {a b : ℕ} (ha : a < 64) (hb : b < 64) :
    (value k d a b : ℚ) = (H6 : ℚ) * gram k a b := by
  have hi := col_lt h.columns ha
  have hj := col_lt h.columns hb
  have he : d.words.getD (col k d a) 0 = packRow d.width (col k d a) L :=
    of_decide_eq_true (List.all_eq_true.mp h.packed _ (List.mem_range.mpr hi))
  rw [value,he,read_exact _ _ _ h.envelope _ hj]
  exact gram_scaled k d.idx L h.restored ha hb

def Represents (k : ℕ) (d : Data) : Prop :=
  ∀ a b, a < 64 → b < 64 → (value k d a b : ℚ) = (H6 : ℚ) * gram k a b

theorem represents {k : ℕ} {d : Data} {L : IntFamily} (h : Correct k d L) :
    Represents k d := fun _ _ ha hb => exact_value h ha hb

#print axioms exact_value
#print axioms represents
end
end E128.L42Base
