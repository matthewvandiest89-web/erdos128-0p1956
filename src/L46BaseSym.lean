import L46BaseRaw

/- A test pair and its reversal contribute their summed coordinate.
   The four Gram products thus compress to one. Swapping the two pairs
   gives the same product a second time. -/
namespace E128.L46Base
open E128.L27 E128.L29
open E128.L30 (Sq)
open E128.L33Five (quad dot tableBl tablePr sorted)
open E128.L38Base (Vec Family)
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def summed (v : Vec) (k : ℕ) (p : Test) :=
  pval v (flag k p) + pval v (flag k (rev p))
def mixed (l : Family) (k : ℕ) (p q : Test) :=
  (l.map fun v => v.1 * (summed v.2 k p * summed v.2 k q)).sum
def gated (t : Sq) (s : State) :=
  if s.1 = t.2.2.1 then mixed t.2.2.2 s.1 s.2.1 s.2.2 else 0
def directed (s : State) :=
  dot blocks4 tableBl (sorted s) + dot products4 tablePr (sorted s)
def kernel4 (s : State) :=
  directed s + directed (switch s) - 2*dot squares4 gated s

theorem mixed_comm (l : Family) (k : ℕ) (p q : Test) :
    mixed l k p q = mixed l k q p := by
  unfold mixed
  apply congrArg List.sum
  refine List.map_congr_left fun v _ => ?_
  rw [mul_comm (summed v.2 k p)]

theorem expanded_mixed (l : Family) (k : ℕ) (p q : Test) :
    mixed l k p q =
      zval l (flag k p) (flag k q) + zval l (flag k (rev p)) (flag k q) +
      (zval l (flag k p) (flag k (rev q)) + zval l (flag k (rev p)) (flag k (rev q))) := by
  induction l with
  | nil => simp [mixed,zval]
  | cons v l ih =>
    simp only [mixed,summed,zval,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem quad_square (t : Sq) (s : State) : quad (square t) s = -gated t s := by
  change square t s + square t (leftFlip s) +
    (square t (rightFlip s) + square t (leftFlip (rightFlip s))) = _
  by_cases h : s.1 = t.2.2.1
  · simp only [gated,square,leftFlip,rightFlip,h,ite_true,expanded_mixed]
    ring
  · simp [gated,square,leftFlip,rightFlip,h]

theorem quad_squares (l : List Sq) (s : State) :
    quad (dot l square) s = -dot l gated s := by
  induction l with
  | nil => simp [dot,quad]
  | cons t l ih =>
    have h : quad (dot (t::l) square) s =
        quad (square t) s + quad (dot l square) s := by
      simp only [quad,dot,List.map_cons,List.sum_cons]
      ring
    rw [h,quad_square,ih]
    simp only [dot,List.map_cons,List.sum_cons]
    ring

theorem switched_squares (l : List Sq) (s : State) :
    dot l gated (switch s) = dot l gated s := by
  unfold dot
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  by_cases he : s.1 = t.2.2.1
  · simp only [gated,switch,he,ite_true]
    exact mixed_comm _ _ _ _
  · simp [gated,switch,he]

attribute [local irreducible] blocks4 products4 squares4
theorem kernel_eq (s : State) : average original s = kernel4 s := by
  rw [average,quad_terms,quad_terms,quad_squares,quad_squares,switched_squares]
  unfold kernel4 directed
  ring

theorem kernel_model : Model kernel4 := by
  rw [← funext kernel_eq]
  exact actual_model

#print axioms expanded_mixed
#print axioms kernel_eq
#print axioms kernel_model
end
end E128.L46Base
