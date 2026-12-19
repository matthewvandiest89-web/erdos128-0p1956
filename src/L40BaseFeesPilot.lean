import L40BaseKey

/- One unsigned digit per six-point class. Bound all multiplicities by 2^15. -/
namespace E128.L40Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Outer
open Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

def label (i : ℕ) := (roots6[i]?).getD 0
def oneAt (k i : ℕ) : ℤ := if k = label i then 1 else 0
def charge (m : ℕ) := code 65536 38 (oneAt (owner6 m))
def subtotal (k : ℕ) := (((children 4 k).flatMap (children 5)).map charge).sum

theorem subtotal00 : subtotal 0 = 47634102724162323390906560580257519057658752913230071818370336820340569437923749702659924586425307735759963298907352419912581298004114866177 := by decide +kernel

theorem sum_flat (l : List ℕ) (g : ℕ → List ℕ) (v : ℕ → ℤ) :
    ((l.flatMap g).map v).sum = (l.map fun k => ((g k).map v).sum).sum := by
  induction l with
  | nil => simp
  | cons k t ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem factor : ((genD 6).map charge).sum = ((genD 4).map subtotal).sum := by
  rw [genD_succ 5,genD_succ 4]
  change ((((genD 4).flatMap (children 4)).flatMap (children 5)).map charge).sum = _
  rw [List.flatMap_assoc,sum_flat] <;> rfl

theorem pack_count (S : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → ℤ) :
    code 65536 n (fun i => ∑ j ∈ S, v j i) = ∑ j ∈ S, code 65536 n (v j) := by
  induction n generalizing v with
  | zero => simp [E128.L38Outer.code]
  | succ n ih =>
    simp only [E128.L38Outer.code]
    rw [ih (fun j i => v j (i+1)),mul_sum,← sum_add_distrib]

#print axioms subtotal00
#print axioms factor
#print axioms pack_count
end
end E128.L40Base
