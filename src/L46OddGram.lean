import L41BasePack
import L42BaseLine

/- The original Gram coefficients remain in the decoding certificate.
   A factor 10^6 is moved to the two coordinates only in the packed
   multiplication. Batches of length at most 64 use the six-root bound. -/
namespace E128.L46Odd
open E128.L27 E128.L29 E128.L30 E128.L33Top
open E128.L38Base (IntFamily Family decode dotZ)
open E128.L38Top (F7 V7 H7)
open E128.L41Base (H6)
open E128.L41Base.Pack
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def multiplier : ℤ := 4*10^14
theorem enlarge : H6 = multiplier*H7 := by norm_num [H6,H7,multiplier]

def normalize (q : ℤ × List ℤ) :=
  let f := q.1 / 1000000
  if f*1000000 = q.1 then (f,q.2.map (fun v => 1000*v)) else q

private theorem scale_get (v : List ℤ) (i : ℕ) :
    (v.map (fun x => 1000*x)).getD i 0 = 1000 * v.getD i 0 := by
  induction v generalizing i with
  | nil => simp [List.getD]
  | cons a v ih =>
    cases i with
    | zero => rw [List.map_cons,List.getD_cons_zero,List.getD_cons_zero]
    | succ i => rw [List.map_cons,List.getD_cons_succ,List.getD_cons_succ,ih]

theorem same_dot (L : IntFamily) (i j : ℕ) :
    dotZ (L.map normalize) i j = dotZ L i j := by
  unfold dotZ
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply,normalize]
  split
  · rename_i h
    simp only [scale_get]
    have he := congrArg (fun x : ℤ => x*(q.2.getD i 0*q.2.getD j 0)) h
    change q.1 / 1000000 * 1000000 * (q.2.getD i 0*q.2.getD j 0) =
      q.1 * (q.2.getD i 0*q.2.getD j 0) at he
    rw [← he]
    ring
  · rfl

def admissible (L : IntFamily) := within (L.map normalize)
def row7 (n i : ℕ) (L : IntFamily) := packRow n i (L.map normalize)
def entry7 (n i j : ℕ) (l : List IntFamily) :=
  (l.map fun L => readRow n (row7 n i L) j).sum

theorem batches (n i j : ℕ) (l : List IntFamily) (h : l.all admissible = true)
    (hj : j < n) :
    entry7 n i j l = -2 * dotZ l.flatten i j := by
  induction l with
  | nil => simp [entry7,dotZ]
  | cons L l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hc : entry7 n i j (L::l) = readRow n (row7 n i L) j + entry7 n i j l := by
      simp only [entry7,List.map_cons,List.sum_cons]
    rw [hc,row7,read_exact n i _ h.1 j hj,same_dot,ih h.2,List.flatten_cons]
    simp only [dotZ,List.map_append,List.sum_append,mul_add]

def source7 (k : ℕ) : Family := (blocks k).flatMap fun t => t.2.2.2
def gram7 (k a b : ℕ) := ((blocks k).map (blockPair k a b)).sum

attribute [local irreducible] blocks cuts H6 H7 multiplier

theorem gram7_eq (k a b : ℕ) :
    gram7 k a b = blockPair k a b (7,1,k,source7 k) := by
  unfold gram7 source7
  generalize blocks k = l
  induction l with
  | nil => simp [blockPair,zval]
  | cons t l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,ih,blockPair,zval,
      List.map_append,List.sum_append,mul_add]

theorem gram_scaled (k a b : ℕ) (s : List ℕ) (hs : s.Nodup) (idx : ℕ → ℕ)
    (l : List IntFamily) (h : l.all admissible = true)
    (hd : source7 k = decode s idx F7 V7 l.flatten)
    (ha : k + 2^21*a ∈ s) (hb : k + 2^21*b ∈ s)
    (n : ℕ) (hj : idx (k + 2^21*b) < n) :
    ((multiplier * entry7 n (idx (k + 2^21*a)) (idx (k + 2^21*b)) l : ℤ) : ℚ) =
      (H6 : ℚ) * gram7 k a b := by
  have he := E128.L38Top.block_scaled s hs idx F7 V7 H7 E128.L38Top.scales.2.1
    E128.L38Top.scales.2.2.1 l.flatten (7,1,k,source7 k) hd ha hb
  rw [batches _ _ _ l h hj,Int.cast_mul,he,gram7_eq,enlarge,Int.cast_mul,mul_assoc]

#print axioms same_dot
#print axioms batches
#print axioms gram_scaled
end
end E128.L46Odd
