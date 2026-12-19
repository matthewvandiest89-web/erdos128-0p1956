import L41BaseScale
import L38BaseOuter

/- Signed exact Gram rows. Split the scaling from the data checks, and
   pack 512 bits per column. The sign offset is applied only once per row. -/
namespace E128.L41Base.Pack
open E128.L38Base (IntFamily dotZ)
open E128.L38Outer (code_add)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def radix : ℤ := 2^512
def half : ℤ := 2^511
def qBound : ℤ := 10^27
def vBound : ℤ := 10^58

def safe (q : ℤ × List ℤ) : Bool :=
  decide (|q.1| ≤ qBound) && q.2.all (fun a => decide (|a| ≤ vBound))
def within (L : IntFamily) := decide (L.length ≤ 64) && L.all safe

theorem coordinate (v : List ℤ) (h : v.all (fun a => decide (|a| ≤ vBound)) = true)
    (j : ℕ) : |v.getD j 0| ≤ vBound := by
  induction v generalizing j with
  | nil => simp [List.getD,vBound]
  | cons a v ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [List.getD_cons_zero]
      exact of_decide_eq_true h.1
    | succ j =>
      rw [List.getD_cons_succ]
      exact ih h.2 j

theorem entry_bound (L : IntFamily) (h : L.all safe = true) (i j : ℕ) :
    |dotZ L i j| ≤ L.length * (qBound * (vBound * vBound)) := by
  induction L with
  | nil => simp [dotZ]
  | cons q L ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hh := h.1
    rw [safe,Bool.and_eq_true,decide_eq_true_eq] at hh
    have hu := coordinate q.2 hh.2 i
    have hv := coordinate q.2 hh.2 j
    have hq : |q.1 * (q.2.getD i 0 * q.2.getD j 0)| ≤ qBound * (vBound*vBound) := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul hh.1
        (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hh.1)
    have ht := ih h.2
    have he : dotZ (q::L) i j = q.1*(q.2.getD i 0*q.2.getD j 0) + dotZ L i j := by
      simp only [dotZ,List.map_cons,List.sum_cons]
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm
      ((L.length : ℤ)*(qBound*(vBound*vBound)))]
    exact (abs_add_le _ _).trans (add_le_add hq ht)

theorem signed_bound (L : IntFamily) (h : within L = true) (i j : ℕ) :
    0 ≤ -2*dotZ L i j + half ∧ -2*dotZ L i j + half < radix := by
  rw [within,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc : (L.length : ℤ) ≤ 64 := by exact_mod_cast h.1
  have hb := entry_bound L h.2 i j
  rw [abs_le] at hb
  norm_num [qBound,vBound] at hb
  norm_num [half,radix]
  omega

def encode (n : ℕ) (f : ℕ → ℤ) := E128.L38Outer.code radix n f
def pad (n : ℕ) := encode n (fun _ => half)
def packVec (n : ℕ) (v : List ℤ) := encode n (fun j => v.getD j 0)

def packRow (n i : ℕ) (L : IntFamily) :=
  (L.map fun q => (-2*q.1*q.2.getD i 0) * packVec n q.2).sum

theorem encode_zero (n : ℕ) : encode n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + radix * encode n (fun _ => 0) = 0
    rw [ih,mul_zero,add_zero]

theorem encode_mul (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    c * encode n f = encode n (fun j => c * f j) := by
  induction n generalizing f with
  | zero => exact mul_zero c
  | succ n ih =>
    change c*(f 0 + radix*encode n (fun j => f (j+1))) =
      c*f 0 + radix*encode n (fun j => c * f (j+1))
    rw [← ih (fun j => f (j+1))]
    ring

theorem encode_plus (n : ℕ) (f g : ℕ → ℤ) :
    encode n f + encode n g = encode n (fun j => f j + g j) :=
  (code_add radix n f g).symm

theorem row_identity (n i : ℕ) (L : IntFamily) :
    packRow n i L = encode n (fun j => -2*dotZ L i j) := by
  induction L with
  | nil => simp [packRow,dotZ,encode_zero]
  | cons q L ih =>
    have he : packRow n i (q::L) =
        (-2*q.1*q.2.getD i 0) * packVec n q.2 + packRow n i L := by
      simp only [packRow,List.map_cons,List.sum_cons]
    rw [he,ih,packVec,encode_mul,encode_plus]
    congr 1
    funext j
    simp only [dotZ,List.map_cons,List.sum_cons]
    ring

def digit : ℕ → ℤ → ℤ
  | 0, w => w % radix
  | j+1, w => digit j (w / radix)

def readRow (n : ℕ) (w : ℤ) (j : ℕ) := digit j (w + pad n) - half

theorem digit_encode (n : ℕ) (f : ℕ → ℤ) (h : ∀ i < n, 0 ≤ f i ∧ f i < radix)
    (j : ℕ) (hj : j < n) : digit j (encode n f) = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    have he : encode (n+1) f = f 0 + radix * encode n (fun i => f (i+1)) := rfl
    have hr : encode (n+1) f % radix = f 0 := by
      rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h0.1 h0.2]
    cases j with
    | zero => exact hr
    | succ j =>
      have hd : encode (n+1) f / radix = encode n (fun i => f (i+1)) := by
        have hx := Int.emod_add_mul_ediv (encode (n+1) f) radix
        rw [hr] at hx
        have hn : radix ≠ 0 := by norm_num [radix]
        exact mul_left_cancel₀ hn (add_left_cancel (hx.trans he))
      rw [digit,hd]
      exact ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega)) j (by omega)

theorem read_exact (n i : ℕ) (L : IntFamily) (h : within L = true)
    (j : ℕ) (hj : j < n) :
    readRow n (packRow n i L) j = -2 * dotZ L i j := by
  rw [readRow,row_identity,pad,encode_plus]
  rw [digit_encode n _ (fun u _ => signed_bound L h i u) j hj,add_sub_cancel_right]

#print axioms signed_bound
#print axioms row_identity
#print axioms digit_encode
#print axioms read_exact
end
end E128.L41Base.Pack
