import L36BaseSplit
import L33BaseData

/- Pointwise zero-root Gram lower bounds, then the actual contribution to Bounds8. -/
namespace E128.L36Base
open E128.L30 E128.L29 E128.L28 E128.L27 E128.Seven E128.Eight Finset
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 100000

def side (m : ℕ) (p : Fin 70) (s : Fin 4 → Fin 8) :=
  subMask 4 (fun i => (slot p (s i)).val) m

def entry (m : ℕ) (p : Fin 70) : ℤ :=
  lower (classOf (side m p leftPos)) (classOf (side m p rightPos))

def twiceFloor (m : ℕ) := add8 70 fun n => entry m ⟨n%70,Nat.mod_lt _ (by decide)⟩

attribute [local irreducible] slot order4 classOf lower zeroTerm sq220b base total8
  rows220b prods blk220b cutRows

theorem relabel (m : ℕ) (p : Fin 70) (s : Fin 4 → Fin 8) (a : Fin 24) :
    classOf (subMask 4 (fun i => (slot p (s (order4 a i))).val) m) =
      classOf (side m p s) := by
  have ha : Function.Injective (order4 a) := fun i j h => order_inj a i j h
  have h := class_perm ⟨side m p s,mask4_lt _ _⟩ a
  change classOf (permN 4 (side m p s) (order4 a)) = _ at h
  unfold side subMask at h
  rw [permN_maskC_all (fun i j => adjC m (slot p (s i)) (slot p (s j)))
    (fun i j => adjC_comm m _ _) (order4 a) ha] at h
  exact h

theorem entry_bound (m : ℕ) (p : Fin 70) (a b : Fin 24) :
    (entry m p : ℚ) ≤ 1152*100000000000000 * zeroTerm (permN 8 m (assemble (p,a,b))) := by
  have f : first (permN 8 m (assemble (p,a,b))) =
      subMask 4 (fun i => (slot p (leftPos (order4 a i))).val) m := by
    have e := subMask_permN m (assemble (p,a,b)) leftPos
      (show Function.Injective leftPos from Fin.castAdd_injective 4 4)
    apply e.trans
    have v (i : Fin 4) : assemble (p,a,b) (leftPos i) = slot p (leftPos (order4 a i)) :=
      congrArg (slot p) (mix_left a b i)
    simp only [v]
  have g : last4 (permN 8 m (assemble (p,a,b))) =
      subMask 4 (fun i => (slot p (rightPos (order4 b i))).val) m := by
    have e := subMask_permN m (assemble (p,a,b)) rightPos
      (show Function.Injective rightPos from natAdd_inj 4 4)
    unfold last4
    have eq : half2 0 4 = fun i => (rightPos i).val := by funext i; fin_cases i <;> decide
    rw [eq]
    apply e.trans
    have v (i : Fin 4) : assemble (p,a,b) (rightPos i) = slot p (rightPos (order4 b i)) :=
      congrArg (slot p) (mix_right a b i)
    simp only [v]
  have h := zero_bound (permN 8 m (assemble (p,a,b)))
  rw [f,g,relabel m p leftPos a,relabel m p rightPos b] at h
  exact h

def zeroSum (m : ℕ) := ∑ σ : P8, zeroTerm (permN 8 m σ)

theorem twiceFloor_cast (m : ℕ) :
    (twiceFloor m : ℚ) = ∑ p : Fin 70, (entry m p : ℚ) := by
  rw [twiceFloor,add8_cast]
  refine sum_congr rfl fun p _ => ?_
  have eq : (⟨p.val%70,Nat.mod_lt _ (by decide)⟩ : Fin 70) = p :=
    Fin.ext (Nat.mod_eq_of_lt p.isLt)
  rw [eq]

theorem zeroSum_bound (m : ℕ) :
    (twiceFloor m : ℚ) ≤ 2*100000000000000 * zeroSum m := by
  have h : (∑ u : Assign, (entry m u.1 : ℚ)) ≤
      ∑ u : Assign, 1152*100000000000000 * zeroTerm (permN 8 m (assemble u)) :=
    sum_le_sum (fun u _ => entry_bound m u.1 u.2.1 u.2.2)
  have he : (∑ u : Assign, zeroTerm (permN 8 m (assemble u))) = zeroSum m :=
    Fintype.sum_bijective assemble assemble_bij
      (fun u => zeroTerm (permN 8 m (assemble u))) (fun σ => zeroTerm (permN 8 m σ)) (fun _ => rfl)
  rw [← mul_sum,he] at h
  have hL : (∑ u : Assign, (entry m u.1 : ℚ)) = 576*(twiceFloor m : ℚ) := by
    rw [twiceFloor_cast,mul_sum]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    change (∑ _y : Fin 24 × Fin 24, (entry m p : ℚ)) = 576 * (entry m p : ℚ)
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  rw [hL] at h
  linarith only [h]

def rest (m : ℕ) :=
  part cutRows (fun x => !(x.1 == 7)) cutT m +
  part blk220b (fun x => !((rowAt x.1).1 == 5)) evBl m +
  part prods (fun x => !((rowAt x.2.1).1 == 5)) evPr m +
  part (sq220b.filter fun s => !(s.1 == 7)) (fun s => !(s.1 == 0)) evSq m

theorem split_zero (m : ℕ) : base m = zeroTerm m + rest m := by
  unfold base rest zeroTerm
  have e := part_split (sq220b.filter fun s => !(s.1 == 7)) (fun s => s.1 == 0) evSq m
  unfold part at e ⊢
  rw [e]
  ring

def restSum (m : ℕ) := ∑ σ : P8, rest (permN 8 m σ)

theorem total8_split (m : ℕ) : total8 m = zeroSum m + restSum m := by
  unfold total8 zeroSum restSum
  simp only [split_zero,sum_add_distrib]

def Remains : Prop := ∀ m ∈ T8.toList,
    2*362880*(low8.read m : ℚ) - (twiceFloor m : ℚ) ≤ 2*100000000000000*restSum m

theorem bounds_of_rest (h : Remains) : Bounds8 := by
  intro m hm
  rw [total8_split,scale]
  linarith only [h m hm,zeroSum_bound m]

#print axioms entry_bound
#print axioms zeroSum_bound
#print axioms bounds_of_rest
end
end E128.L36Base
