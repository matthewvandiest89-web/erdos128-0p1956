import L42BaseCut
import L41BasePack

/- One signed digit encodes both edge choices.
   The main cut sum is the low half and the edge slope is the high half.
   The constants K6 and L6 are applied only after unpacking. -/
namespace E128.L42Cut
open E128.L41Base E128.L41Base.Pack
open E128.L38Top (mainZ edgeZ bitZ cutZ)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def gap : ℤ := 2^256
def bias : ℤ := 2^255

def main (v : Entry) (x y : Bool) := mainZ D6 (coeffs v) v.s (bitZ x) (bitZ y)
def slope (v : Entry) (x y : Bool) := edgeZ (coeffs v) v.s (bitZ x) (bitZ y)
def both (v : Entry) (x y : Bool) := main v x y + gap * slope v x y

def test (v : Entry) (x y : Bool) :=
  decide (|main v x y| ≤ (2:ℤ)^240 ∧ |both v x y| ≤ (2:ℤ)^480)
def checked (v : Entry) :=
  (test v false false && test v false true) && (test v true false && test v true true)
def envelope (z : List Entry) := decide (z.length ≤ 128) && z.all checked

theorem pointwise {v : Entry} (h : checked v = true) (x y : Bool) :
    |main v x y| ≤ (2:ℤ)^240 ∧ |both v x y| ≤ (2:ℤ)^480 := by
  simp only [checked,Bool.and_eq_true] at h
  have he : test v x y = true := by
    cases x <;> cases y
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  exact of_decide_eq_true he

def atPair (f : Entry → Bool → Bool → ℤ) (a b : ℕ) (v : Entry) :=
  f v (v.cells.testBit a) (v.cells.testBit b)
def sumAt (f : Entry → Bool → Bool → ℤ) (z : List Entry) (a b : ℕ) :=
  (z.map (atPair f a b)).sum

theorem sum_bound (f : Entry → Bool → Bool → ℤ) (c : ℤ)
    (h : ∀ v, checked v = true → ∀ x y, |f v x y| ≤ c)
    {z : List Entry} (hz : z.all checked = true) (a b : ℕ) :
    |sumAt f z a b| ≤ (z.length : ℤ)*c := by
  induction z with
  | nil => simp [sumAt]
  | cons v z ih =>
    rw [List.all_cons,Bool.and_eq_true] at hz
    have he : sumAt f (v::z) a b = atPair f a b v + sumAt f z a b := by
      simp only [sumAt,List.map_cons,List.sum_cons]
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm
      ((z.length : ℤ)*c)]
    exact (abs_add_le _ _).trans (add_le_add (h v hz.1 _ _) (ih hz.2))

theorem safe_sums {z : List Entry} (hz : envelope z = true) (a b : ℕ) :
    (0 ≤ sumAt main z a b + bias ∧ sumAt main z a b + bias < gap) ∧
    (0 ≤ sumAt both z a b + half ∧ sumAt both z a b + half < radix) := by
  rw [envelope,Bool.and_eq_true,decide_eq_true_eq] at hz
  have hm := sum_bound main ((2:ℤ)^240) (fun _ h x y => (pointwise h x y).1) hz.2 a b
  have hb := sum_bound both ((2:ℤ)^480) (fun _ h x y => (pointwise h x y).2) hz.2 a b
  have hl : (z.length : ℤ) ≤ 128 := by exact_mod_cast hz.1
  norm_num [abs_le] at hm hb
  norm_num [bias,gap,half,radix]
  omega

def recover (e : Bool) (x : ℤ) :=
  K6 * ((x+bias)%gap - bias + L6 * bitZ e * ((x+bias)/gap))

private theorem recover_pair {m : ℤ} (hm : 0 ≤ m+bias ∧ m+bias < gap)
    (e : Bool) (s : ℤ) :
    recover e (m + gap*s) = K6 * (m + L6 * bitZ e * s) := by
  have h : m + gap*s + bias = m+bias + gap*s := by ring
  have hr : (m + gap*s + bias) % gap = m+bias := by
    rw [h,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hm.1 hm.2]
  have hd : (m + gap*s + bias) / gap = s := by
    have hx := Int.emod_add_mul_ediv (m + gap*s + bias) gap
    rw [hr] at hx
    have hn : gap ≠ 0 := by norm_num [gap]
    exact mul_left_cancel₀ hn (add_left_cancel (hx.trans h))
  rw [recover,hr,hd,add_sub_cancel_right]

private theorem sums (z : List Entry) (a b : ℕ) (e : Bool) :
    sumAt both z a b = sumAt main z a b + gap * sumAt slope z a b ∧
    (z.map (evalZ a b e)).sum =
      K6 * (sumAt main z a b + L6 * bitZ e * sumAt slope z a b) := by
  induction z with
  | nil => simp [sumAt]
  | cons v z ih =>
    have hv : evalZ a b e v =
        K6 * (atPair main a b v + L6 * bitZ e * atPair slope a b v) := by rfl
    have hj : atPair both a b v = atPair main a b v + gap * atPair slope a b v := rfl
    have hc (f : Entry → Bool → Bool → ℤ) :
        sumAt f (v::z) a b = atPair f a b v + sumAt f z a b := by
      simp only [sumAt,List.map_cons,List.sum_cons]
    rw [hc,hc,hc,List.map_cons,List.sum_cons,hj,hv,ih.1,ih.2]
    constructor <;> ring

def mask (n : ℕ) (v : Entry) := encode n (fun j => bitZ (v.cells.testBit j))
def unitCode (n : ℕ) := encode n (fun _ => 1)
def line (n a : ℕ) (v : Entry) :=
  let f := both v (v.cells.testBit a)
  f false * unitCode n + (f true - f false) * mask n v

theorem line_eq (n a : ℕ) (v : Entry) :
    line n a v = encode n (fun j => atPair both a j v) := by
  simp only [line,unitCode,mask,encode_mul,encode_plus]
  congr 1
  funext j
  unfold atPair
  cases v.cells.testBit j <;> simp [bitZ] <;> ring

def row (n a : ℕ) (z : List Entry) := (z.map (line n a)).sum
theorem row_eq (n a : ℕ) (z : List Entry) :
    row n a z = encode n (fun j => sumAt both z a j) := by
  induction z with
  | nil => simp [row,sumAt,encode_zero]
  | cons v z ih =>
    have he : row n a (v::z) = line n a v + row n a z := by
      simp only [row,List.map_cons,List.sum_cons]
    rw [he,line_eq,ih,encode_plus]
    simp only [sumAt,List.map_cons,List.sum_cons]

theorem read_row {n b : ℕ} (a : ℕ) (e : Bool) {z : List Entry} (hz : envelope z = true)
    (hb : b < n) :
    recover e (readRow n (row n a z) b) = (z.map (evalZ a b e)).sum := by
  rw [readRow,row_eq,pad,encode_plus]
  rw [digit_encode n _ (fun j _ => (safe_sums hz a j).2) b hb,add_sub_cancel_right]
  rw [(sums z a b e).1,(sums z a b e).2,recover_pair (safe_sums hz a b).1]

#print axioms safe_sums
#print axioms row_eq
#print axioms read_row
end
end E128.L42Cut
