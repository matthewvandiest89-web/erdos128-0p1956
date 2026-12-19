import L38BaseAssign
/- Reassemble the ordered two-root inequalities into the precise Need table2 goal. -/
namespace E128.L38Project
open E128.L29 E128.L30 E128.L28 E128.Eight E128.Seven
open E128.L36Base E128.L38Base E128.L38Join Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

abbrev Rule := Bool → ℕ → ℕ → ℤ
def turn (q : Fin 144) := decide (72 ≤ q.val)
def paired (F : Rule) (a b : ℕ) : ℤ := 2 * (F false a b + F true a b)
def origL (m : ℕ) (p : Fin 280) := subMask 5 (left p) m
def origR (m : ℕ) (p : Fin 280) := subMask 5 (right p) m
def localScore (F : Rule) (m : ℕ) (u : Choice8) :=
  F (turn u.2) (origL m u.1) (origR m u.1)

theorem left_count : (∑ q : Fin 144, if turn q then (0 : ℤ) else 1) = 72 := by decide +kernel
theorem right_count : (∑ q : Fin 144, if turn q then (1 : ℤ) else 0) = 72 := by decide +kernel

theorem turn_sum (f : Bool → ℤ) :
    (∑ q : Fin 144, f (turn q)) = 72 * (f false + f true) := by
  calc
    _ = ∑ q : Fin 144, ((if turn q then (0 : ℤ) else 1) * f false +
        (if turn q then (1 : ℤ) else 0) * f true) := by
      refine sum_congr rfl fun q _ => ?_
      cases h : turn q <;> simp
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,left_count,right_count,mul_add]

theorem proj_sum (F : Rule) (m : ℕ) :
    sumProj (paired F) m = ∑ p : Fin 280, paired F (origL m p) (origR m p) := by
  have hn : (List.finRange 280).Nodup := by decide +kernel
  have hu : (List.finRange 280).toFinset = univ := by ext i; simp
  rw [sum_eq,← List.sum_toFinset _ hn,hu] <;> rfl

theorem local_sum (F : Rule) (m : ℕ) :
    (∑ u : Choice8, localScore F m u) = 36 * sumProj (paired F) m := by
  rw [Fintype.sum_prod_type,proj_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change (∑ q : Fin 144, F (turn q) (origL m p) (origR m p)) =
    36 * paired F (origL m p) (origR m p)
  rw [turn_sum (fun b => F b (origL m p) (origR m p)),paired]
  ring

def Pointwise (F : Rule) : Prop := ∀ m (u : Choice8),
    (localScore F m u : ℚ) ≤ scaled (permN 8 m (perm8 u))

def Totals (F : Rule) : Prop := ∀ m ∈ T8.toList,
    table2.read m ≤ sumProj (paired F) m

attribute [local irreducible] table2 twoTerm perm8 sumProj
theorem need_of_local (F : Rule) (h : Pointwise F) (e : Totals F) :
    Need table2 twoTerm := by
  intro m hm
  have hs : (∑ u : Choice8, (localScore F m u : ℚ)) ≤
      ∑ u : Choice8, 36*100000000000000 * twoTerm (permN 8 m (perm8 u)) :=
    sum_le_sum (fun u _ => h m u)
  have he : (∑ u : Choice8, twoTerm (permN 8 m (perm8 u))) =
      ∑ σ : P8, twoTerm (permN 8 m σ) :=
    Fintype.sum_bijective perm8 perm8_bij
      (fun u => twoTerm (permN 8 m (perm8 u))) (fun σ => twoTerm (permN 8 m σ)) (fun _ => rfl)
  rw [← Int.cast_sum,local_sum,Int.cast_mul,Int.cast_ofNat,← mul_sum,he] at hs
  have ht : (table2.read m : ℚ) ≤ (sumProj (paired F) m : ℚ) := by exact_mod_cast e m hm
  linarith only [hs,ht]

#print axioms local_sum
#print axioms need_of_local
end
end E128.L38Project
