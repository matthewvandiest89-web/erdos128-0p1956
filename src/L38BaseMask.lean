import L38BaseRoute
import L38BasePacked

namespace E128.L38Project
open E128.L29 E128.L30 E128.L28 E128.Eight E128.Seven
open E128.L36Base E128.L38Base E128.L38Join
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def pos (s : Bool) (i : Fin 5) : Fin 8 := if s then
  ⟨half2 2 3 i,by unfold half2; split <;> omega⟩ else ⟨i.val,by omega⟩
def order (r : Fin 12) (i : Fin 5) : Fin 5 :=
  ⟨(([2930,2430,2830,1830,2230,1730,2926,2426,2826,1826,2226,1726] : List ℕ).getD r.val 0 / 5^i.val)%5,Nat.mod_lt _ (by decide)⟩
def selectOrd (q : Fin 144) (s : Bool) : Fin 12 :=
  ⟨q.val/72*6 + (if s then q.val%6 else q.val/6%6),by split <;> omega⟩
def moved (q : Fin 144) (s : Bool) := if q.val / 36 % 2 = 1 then !s else s
def reversed (r : Fin 12) := decide (6 ≤ r.val)

theorem pos_inj : ∀ s i j, pos s i = pos s j → i=j := by decide +kernel
theorem order_inj : ∀ r i j, order r i = order r j → i=j := by decide +kernel
theorem moved_ok : ∀ q s i,
    mix8 q (pos s i) = pos (moved q s) (order (selectOrd q s) i) := by decide +kernel
theorem reverse_ok : ∀ q s, reversed (selectOrd q s) = turn q := by decide +kernel
theorem move_opposite : ∀ q, moved q true = !(moved q false) := by decide +kernel

def arm (m : ℕ) (s : Bool) := subMask 5 (fun i => (pos s i).val) m
def original (m : ℕ) (p : Fin 280) (s : Bool) :=
  subMask 5 (fun i => (slot8 p (pos s i)).val) m

theorem arm_left (m : ℕ) : arm m false = lMask m := rfl
theorem arm_right (m : ℕ) : arm m true = rMask m := rfl
theorem orig_left (m : ℕ) (p : Fin 280) : original m p false = origL m p := rfl
theorem orig_right (m : ℕ) (p : Fin 280) : original m p true = origR m p := rfl

theorem sub_lt (m : ℕ) (f : Fin 5 → ℕ) : subMask 5 f m < 1024 := by
  have h := E128.Six.bitsToNat_lt ((pairsC 5).map fun p => adjC m (f p.1) (f p.2))
  rw [List.length_map,length_pairsC] at h
  exact h

theorem low_eq {a b : ℕ} (h : a.testBit 0 = b.testBit 0) : a%2=b%2 := by
  change a%2^1=b%2^1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  cases i <;> simp [h]

theorem arm_root (m : ℕ) (s : Bool) : arm m s % 2 = m % 2 := by
  apply low_eq
  have h := testBit_maskC_all (fun i j : Fin 5 => adjC m (pos s i) (pos s j))
    (show (0 : Fin 5) < 1 by decide)
  change (arm m s).testBit 0 = adjC m (pos s 0) (pos s 1) at h
  rw [h]
  cases s <;> rfl

theorem orig_same (m : ℕ) (p : Fin 280) : origL m p % 2 = origR m p % 2 := by
  apply low_eq
  have h := testBit_maskC_all (fun i j : Fin 5 => adjC m (left p i) (left p j))
    (show (0 : Fin 5) < 1 by decide)
  have k := testBit_maskC_all (fun i j : Fin 5 => adjC m (right p i) (right p j))
    (show (0 : Fin 5) < 1 by decide)
  change (origL m p).testBit 0 = adjC m (left p 0) (left p 1) at h
  change (origR m p).testBit 0 = adjC m (right p 0) (right p 1) at k
  rw [h,k] <;> rfl

attribute [local irreducible] mix8 slot8 order

theorem arm_relabel (m : ℕ) (p : Fin 280) (q : Fin 144) (s : Bool) :
    arm (permN 8 m (perm8 (p,q))) s =
      permN 5 (original m p (moved q s)) (order (selectOrd q s)) := by
  have e := subMask_permN m (perm8 (p,q)) (pos s)
    (show Function.Injective (pos s) from fun i j h => pos_inj s i j h)
  unfold arm
  rw [e]
  have v (i : Fin 5) : perm8 (p,q) (pos s i) =
      slot8 p (pos (moved q s) (order (selectOrd q s) i)) :=
    congrArg (slot8 p) (moved_ok q s i)
  unfold original subMask
  rw [permN_maskC_all (fun i j => adjC m (slot8 p (pos (moved q s) i))
      (slot8 p (pos (moved q s) j))) (fun i j => adjC_comm m _ _)
      (order (selectOrd q s)) (fun i j h => order_inj _ i j h)]
  simp only [v]

#print axioms arm_relabel
#print axioms arm_root
#print axioms orig_same
end
end E128.L38Project
