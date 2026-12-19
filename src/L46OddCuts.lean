import L46OddGram

/- The cut polynomial is independent of the number of roots. Project
   the actual seven-root rows and reuse the normalized line reader for
   each batch. Division by the positive multiplier can only lower the
   resulting bound on the integer scale of the final column. -/
namespace E128.L46Odd
open E128.L27 E128.L29 E128.L33Top E128.L42Cut
open E128.L41Base (H6)
open E128.L38Top (H7)
open E128.L41Base.Pack (readRow)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def project7 (l : List Item) :=
  ((l.filter (fun q => decide (6 ≤ q.1))).filter (fun q => q.1 == 7)).map strip

theorem append7 (l r : List Item) : project7 (l ++ r) = project7 l ++ project7 r := by
  simp only [project7,List.filter_append,List.map_append]

def cutParts7 (n a b : ℕ) (e : Bool) (z : List (List Entry)) :=
  (z.map fun part => recover e (readRow n (row n a part) b)).sum

theorem batches7 (n a b : ℕ) (e : Bool) (z : List (List Entry))
    (h : z.all envelope = true) (hb : b < n) :
    cutParts7 n a b e z = (z.flatten.map (evalZ a b e)).sum := by
  induction z with
  | nil => simp [cutParts7]
  | cons p z ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hc : cutParts7 n a b e (p::z) =
        recover e (readRow n (row n a p) b) + cutParts7 n a b e z := by
      simp only [cutParts7,List.map_cons,List.sum_cons]
    rw [hc,read_row a e h.1 hb,ih h.2,List.flatten_cons,List.map_append,List.sum_append]

attribute [local irreducible] rows220b cutRows blocks cuts gram7 H6 H7 multiplier

theorem all7 (z : List Entry) (hz : project7 rows220b = z.map restore)
    (k a b : ℕ) (e : Bool) (parts : List (List Entry)) (hp : parts.flatten = selected k z)
    (n : ℕ) (hb : b < n) (hen : parts.all envelope = true)
    (g : ℤ) (hg : (g : ℚ) = (H6 : ℚ) * gram7 k a b) :
    ((cutParts7 n a b e parts + g : ℤ) : ℚ) = (H6 : ℚ) * value (k,a,b,e) := by
  rw [batches7 _ _ _ _ _ hen hb,hp,Int.cast_add,projected,← hz,hg]
  unfold project7
  rw [stripped,← mul_add]
  unfold value cuts gram7 cutRows
  rfl

theorem downscale {x : ℤ} {q : ℚ} (h : (x : ℚ) = (H6 : ℚ)*q) :
    ((x / multiplier : ℤ) : ℚ) ≤ (H7 : ℚ)*q := by
  have hp : (0 : ℤ) < multiplier := by norm_num [multiplier]
  have hq : (0 : ℚ) < (multiplier : ℚ) := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ hq
  rw [← mul_assoc,← Int.cast_mul multiplier H7,← enlarge,← h,← Int.cast_mul]
  have hx : multiplier * (x / multiplier) ≤ x := by
    rw [mul_comm]
    exact Int.ediv_mul_le _ hp.ne'
  exact_mod_cast hx

#print axioms batches7
#print axioms all7
#print axioms downscale
end
end E128.L46Odd
