import L40BaseKey

/- Compute the size of an eight-point orbit on the exact same extension pool
   as the score. The sole extra weight depends on a six-point mask. -/
namespace E128.L40Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open Finset
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def first6 (m : ℕ) := m % 2^cC 6
def hits (r k : ℕ) : ℚ := ∑ m ∈ orbit8 r, if first6 m = k then 1 else 0
def fee (k : ℕ) := ((genD 6).toFinset.filter fun x => owner6 x = k).card

theorem first6_mem {r m : ℕ} (hr : r ∈ T8.toList) (hm : m ∈ orbit8 r) :
    first6 m ∈ genD 6 := by
  obtain ⟨x,hx,h⟩ := gen_step.mp (orbit_mem hr hm)
  obtain ⟨k,hk,h'⟩ := gen_step.mp hx
  unfold first6
  rw [(double_prefix hk h' h).2]
  exact hk

theorem lift_root (m : ℕ) (u : P6) :
    first6 (move8 m (liftP 2 u)) = permN 6 (first6 m) u :=
  permN_liftP_mod (j:=2) m u

attribute [local irreducible] T8 roots6 genD owner6 permN orbit8 move8 first6

theorem hits_le (r k : ℕ) (u : P6) : hits r k ≤ hits r (permN 6 k u) := by
  let f : ℕ → ℚ := fun m => if first6 m = permN 6 k u then 1 else 0
  change hits r k ≤ ∑ m ∈ orbit8 r, f m
  rw [← orbit_shift r (liftP 2 u) f]
  unfold hits
  refine sum_le_sum fun m _ => ?_
  unfold f
  rw [lift_root]
  by_cases h : first6 m = k
  · simp [h]
  · rw [ite_eq_right h]
    split <;> norm_num

theorem hits_owner {k : ℕ} (r : ℕ) (hk : k ∈ genD 6) :
    hits r k = hits r (owner6 k) := by
  obtain ⟨ho,u,he⟩ := route6 hk
  have hn := List.all_eq_true.mp roots_valid (owner6 k) ho
  rw [rootValid,Bool.and_eq_true] at hn
  have hnorm : permN 6 (owner6 k) (fun i => i) = owner6 k := eq_of_beq hn.2
  have hcomp : permN 6 (permN 6 (owner6 k) u) (u⁻¹ : P6) =
      permN 6 (owner6 k) (u*(u⁻¹ : P6) : P6) := permN_permN_all _ u (u⁻¹ : P6) ((u⁻¹ : P6)).injective
  rw [he,mul_inv_cancel] at hcomp
  have hi : permN 6 k (u⁻¹ : P6) = owner6 k := hcomp.trans hnorm
  have h1 := hits_le r k (u⁻¹ : P6)
  have h2 := hits_le r (owner6 k) u
  rw [hi] at h1
  rw [he] at h2
  exact le_antisymm h1 h2

theorem full_mass {r : ℕ} (hr : r ∈ T8.toList) :
    (∑ k ∈ (genD 6).toFinset, hits r k) = ((orbit8 r).card : ℚ) := by
  unfold hits
  rw [sum_comm]
  calc
    _ = ∑ _m ∈ orbit8 r, (1 : ℚ) := by
      refine sum_congr rfl fun m hm => ?_
      have hc := List.mem_toFinset.mpr (first6_mem hr hm)
      rw [sum_ite_eq,ite_eq_left hc]
    _ = _ := by simp

theorem compressed_mass {r : ℕ} (hr : r ∈ T8.toList) :
    ((orbit8 r).card : ℚ) = ∑ k ∈ roots6.toFinset, (fee k : ℚ) * hits r k := by
  rw [← full_mass hr]
  exact extension_sum (genD 6).toFinset roots6.toFinset owner6 (hits r)
    (fun _ hm => List.mem_toFinset.mpr (route6 (List.mem_toFinset.mp hm)).1)
    (fun _ hm => hits_owner r (List.mem_toFinset.mp hm))

attribute [local irreducible] fee

theorem same_pool_mass {r : ℕ} (hr : r ∈ T8.toList) :
    ((orbit8 r).card : ℚ) = ∑ m ∈ filed r, (fee (first6 m) : ℚ) := by
  rw [compressed_mass hr,filed_exact hr,sum_filter]
  unfold hits
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [sum_ite_eq,List.mem_toFinset,first6]

theorem need_by_weights (h : ∀ r ∈ T8.toList,
    2*(table6.read r : ℚ)*(∑ m ∈ filed r, (fee (first6 m) : ℚ)) ≤
    100000000000000*40320*∑ m ∈ filed r, channels (rawSig m)) :
    Need table6 sixTerm := by
  apply need_by_pool
  intro r hr
  rw [same_pool_mass hr]
  exact h r hr

#print axioms hits_owner
#print axioms compressed_mass
#print axioms same_pool_mass
#print axioms need_by_weights
end
end E128.L40Base
