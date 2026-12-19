import L52BaseSupport

/- The seven root masks contribute to each class with both signs.
   Add the seven signed codes before testing their digits. -/
namespace E128.L52Base
open E128.L29 E128.Seven E128.Eight E128.L36Base E128.L38Join E128.L38Six
open E128.L38Cubes E128.L40Base E128.L46Base E128.L38FourQuick
open E128.L41Base.Pack (half radix)
open Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

abbrev KeyMatrix := Test → Test → ℤ
def slice4 (k : ℕ) := pool4.filter fun m => first4 m = k
def pick (z : ℕ → KeyMatrix) (m : ℕ) := score (z (first4 m)) m
def track (b : Bool) (z : ℕ → ℤ) (m : ℕ) :=
  if b then delta4 z m * radix^(E128.L44Base.slot (owner8 m)) else |delta4 z m|
def subtotal (k : ℕ) (z : KeyMatrix) : ℤ × ℤ :=
  ((∑ m ∈ slice4 k,track false (score z) m), (∑ m ∈ slice4 k,track true (score z) m))

attribute [local irreducible] owner8 pool4 roots4 E128.L44Base.slot table4 weight4 count4 kernel4

theorem split_by_key (b : Bool) (z : ℕ → KeyMatrix) :
    (∑ k ∈ roots4.toFinset, ∑ m ∈ slice4 k, track b (score (z k)) m) =
      ∑ m ∈ pool4,track b (pick z) m := by
  simp only [slice4,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := List.mem_toFinset.mpr (retained hm).1
  rw [Finset.sum_ite_eq,ite_eq_left h]
  simp only [track,delta4,pick]

theorem h4_totals (z : ℕ → KeyMatrix) (t : ℕ → ℤ × ℤ) (w : ℕ → ℤ)
    (hz : ∀ k ∈ roots4, ExactAt k (z k))
    (ht : ∀ k ∈ roots4, subtotal k (z k) = t k)
    (ha : (∑ k ∈ roots4.toFinset,(t k).1) < half)
    (he : (∑ k ∈ roots4.toFinset,(t k).2) = E128.L38Outer.code radix 410 w)
    (hw : ∀ i < 410, 0 ≤ w i ∧ w i < half) : Need table4 fourTerm := by
  apply h4_packed kernel_model (pick z) w
  · intro m hm
    exact le_of_eq (exact_at (hz _ (retained hm).1) hm rfl)
  · change (∑ m ∈ pool4,track false (pick z) m) < half
    rw [← split_by_key]
    exact lt_of_eq_of_lt (Finset.sum_congr rfl fun k hk =>
      congrArg Prod.fst (ht k (List.mem_toFinset.mp hk))) ha
  · exact hw
  · change (∑ m ∈ pool4,track true (pick z) m) = _
    rw [← split_by_key,← he]
    exact Finset.sum_congr rfl fun k hk =>
      congrArg Prod.snd (ht k (List.mem_toFinset.mp hk))

#print axioms split_by_key
#print axioms h4_totals
end
end E128.L52Base
