import L36TopRoute
import L37Roots
/-! Close all zero targets in the actual 1897-row Top column.
    Each active seven-root graph contains at least five edges.
    Deleting any two vertices from a zero-target graph leaves at most four. -/
namespace E128.L36Top
open E128.L29 E128.L30 E128.L33 E128.L33Top E128.L35 E128.L28 E128.Seven Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def retained (m : ℕ) (a b i j : Fin 9) :=
  if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else E128.L35.bit m i j

def after (m : ℕ) (a b : Fin 9) :=
  sum9 fun i => sum9 fun j => retained m a b i j

def sparse (m : ℕ) : Bool :=
  decide (∀ a b : Fin 9, a ≠ b → after m a b < 10)

def zeroRows := table.filter fun x => x.a == 0

theorem zero_count : zeroRows.length = 22 := by decide +kernel

theorem roots_dense : roots.all (fun k => decide (10 ≤ after k 7 8)) = true := by
  decide +kernel

theorem zeros_sparse : zeroRows.all (fun x => sparse x.mask) = true := by
  decide +kernel

attribute [local irreducible] table roots zeroRows maskC adjC root signature active value

theorem root_bit (m : ℕ) (σ : P) (i j : Fin 9) (hi : i.val < 7) (hj : j.val < 7) :
    E128.L35.bit (root m σ) i j = E128.L35.bit m (σ i) (σ j) := by
  unfold E128.L35.bit
  rw [← root_eq,adjC_mod hi hj]
  exact bit_perm m σ i j

theorem retained_perm (m : ℕ) (σ : P) (i j : Fin 9) :
    retained (root m σ) 7 8 i j = retained m (σ 7) (σ 8) (σ i) (σ j) := by
  unfold retained
  simp only [σ.injective.eq_iff]
  split
  · rfl
  · exact root_bit m σ i j (by omega) (by omega)

theorem after_perm (m : ℕ) (σ : P) :
    after (root m σ) 7 8 = after m (σ 7) (σ 8) := by
  unfold after
  apply sum9_congr σ
  intro i
  exact sum9_congr σ (retained_perm m σ i)

theorem sparse_inactive {m : ℕ} (hm : sparse m = true) (σ : P) :
    active (signature m σ).1 = false := by
  unfold signature
  change active (root m σ) = false
  apply Bool.eq_false_iff.mpr
  intro ha
  have hh : 10 ≤ after (root m σ) 7 8 :=
    of_decide_eq_true (List.all_eq_true.mp roots_dense _ (active_root ha))
  rw [after_perm] at hh
  unfold sparse at hm
  exact (not_lt_of_ge hh) (of_decide_eq_true hm (σ 7) (σ 8) (σ.injective.ne (by decide)))

theorem zero_sparse {x : Row} (hx : x ∈ table) (hz : x.a = 0) : sparse x.mask = true := by
  have h : x ∈ zeroRows := by
    unfold zeroRows
    exact List.mem_filter.mpr ⟨hx,by simp [hz]⟩
  exact List.all_eq_true.mp zeros_sparse x h

def zero_cert (x : Row) (hx : x ∈ table) (hz : x.a = 0) : TopCert x where
  keys := ∅
  n := fun _ => 0
  lo := fun _ => 0
  den := 1
  pos := Nat.zero_lt_one
  counts := by simp
  localBound := by simp
  omitted := by
    intro σ _ _
    exact le_of_eq (inactive _ (sparse_inactive (zero_sparse hx hz) σ)).symm
  check := by simp [hz,E128.L33.score]

theorem zero_top (x : Row) (hx : x ∈ table) (hz : x.a = 0) : TopBound x :=
  fromTop (zero_cert x hx hz)

#print axioms zero_count
#print axioms roots_dense
#print axioms zeros_sparse
#print axioms zero_top
#check zero_top
end
end E128.L36Top
