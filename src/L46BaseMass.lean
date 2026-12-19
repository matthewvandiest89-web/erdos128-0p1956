import L40BaseMass
import L38BaseFourQuick

/- On four vertices the sum of squared degrees identifies each of the
   seven triangle-free classes. Small permutation witnesses transport all
   41 labelled masks directly to the actual six-bit root labels. -/
namespace E128.L46Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L40Base E128.L38FourQuick
open Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000
set_option linter.style.longLine false

abbrev RootPerm := Equiv.Perm (Fin 4)
def roots4 : List ℕ := [0,1,3,11,12,13,30]
def degree (m i : ℕ) :=
  (adjC m i 0).toNat + (adjC m i 1).toNat + (adjC m i 2).toNat + (adjC m i 3).toNat
def invariant (m : ℕ) := (degree m 0)^2 + (degree m 1)^2 + (degree m 2)^2 + (degree m 3)^2
def owner4 (m : ℕ) :=
  if invariant m = 0 then 0 else
  if invariant m = 2 then 1 else
  if invariant m = 6 then 3 else
  if invariant m = 12 then 11 else
  if invariant m = 4 then 12 else
  if invariant m = 10 then 13 else
  if invariant m = 16 then 30 else 64
def count4 (k : ℕ) :=
  if k = 0 then 1 else
  if k = 1 then 6 else
  if k = 3 then 12 else
  if k = 11 then 4 else
  if k = 12 then 3 else
  if k = 13 then 12 else
  if k = 30 then 3 else 0
def witness (m : ℕ) := ([27,177,141,216,135,210,198,0,45,120,108,108,27,177,141,0,39,114,30,180,99,99,135,0,54,0,45,0,39,0,27,0,27,54,78,156,75,147,75,0,30,57,0,0,27,39,0,0,27,54,30,45,0,0,0,0,27,0,0,0,0,0,0,0] : List ℕ).getD m 0
def transports (m : ℕ) :=
  roots4.contains (owner4 m) && permOKN 4 (witness m) &&
    (permN 4 (owner4 m) (decodeP 4 (witness m)) == m)
def multiplicity (k : ℕ) := ((genD 4).toFinset.filter fun m => owner4 m = k).card

theorem checked : (genD 4).all transports = true := by decide +kernel
theorem active : roots4.all (fun k => permN 4 k (fun i => i) == k) = true := by decide +kernel
theorem counts : roots4.all (fun k => decide (multiplicity k = count4 k)) = true := by decide +kernel
theorem size : (genD 4).length = 41 := by decide +kernel

attribute [local irreducible] owner4 roots4 witness count4 multiplicity genD permN

theorem route4 {m : ℕ} (hm : m ∈ genD 4) :
    owner4 m ∈ roots4 ∧ ∃ α : RootPerm, permN 4 (owner4 m) α = m := by
  have h := List.all_eq_true.mp checked m hm
  simp only [transports,Bool.and_eq_true] at h
  let u : RootPerm := Equiv.ofBijective (decodeP 4 (witness m))
    (Finite.injective_iff_bijective.1 (permOKN_inj h.1.2))
  exact ⟨List.contains_iff_mem.mp h.1.1,u,eq_of_beq h.2⟩

theorem count_exact {k : ℕ} (hk : k ∈ roots4) : multiplicity k = count4 k :=
  of_decide_eq_true (List.all_eq_true.mp counts k hk)

def first4 (m : ℕ) := m % 2^cC 4
def visits (r k : ℕ) : ℚ := ∑ m ∈ orbit8 r, if first4 m = k then 1 else 0
def mass (m : ℕ) : ℚ := if first4 m ∈ roots4 then (count4 (first4 m) : ℚ) else 0

theorem prefix4 {r m : ℕ} (hr : r ∈ T8.toList) (hm : m ∈ orbit8 r) :
    first4 m ∈ genD 4 := by
  obtain ⟨x,hx,h⟩ := gen_step.mp (first6_mem hr hm)
  obtain ⟨k,hk,h'⟩ := gen_step.mp hx
  have he : first6 m % 2^cC 4 = k := by
    rw [← Nat.mod_mod_of_dvd (first6 m) (by decide : 2^cC 4 ∣ 2^cC 5),
      prefix_eq hx h,prefix_eq hk h']
  unfold first4
  rw [← Nat.mod_mod_of_dvd m (by decide : 2^cC 4 ∣ 2^cC 6)]
  change first6 m % 2^cC 4 ∈ genD 4
  rw [he]
  exact hk

theorem transported (m : ℕ) (u : RootPerm) :
    first4 (move8 m (liftP 4 u)) = permN 4 (first4 m) u :=
  permN_liftP_mod (j:=4) m u

attribute [local irreducible] T8 orbit8 move8 first4

theorem visits_le (r k : ℕ) (u : RootPerm) : visits r k ≤ visits r (permN 4 k u) := by
  let f : ℕ → ℚ := fun m => if first4 m = permN 4 k u then 1 else 0
  change visits r k ≤ ∑ m ∈ orbit8 r, f m
  rw [← orbit_shift r (liftP 4 u) f]
  unfold visits
  refine sum_le_sum fun m _ => ?_
  unfold f
  rw [transported]
  by_cases h : first4 m = k
  · simp [h]
  · rw [ite_eq_right h]
    split <;> norm_num

theorem visits_owner {k : ℕ} (r : ℕ) (hk : k ∈ genD 4) :
    visits r k = visits r (owner4 k) := by
  obtain ⟨ho,u,he⟩ := route4 hk
  have hn : permN 4 (owner4 k) (fun i => i) = owner4 k :=
    eq_of_beq (List.all_eq_true.mp active _ ho)
  have hc : permN 4 (permN 4 (owner4 k) u) (u⁻¹ : RootPerm) =
      permN 4 (owner4 k) (u*(u⁻¹ : RootPerm) : RootPerm) :=
    permN_permN_all _ u _ ((u⁻¹ : RootPerm).injective)
  rw [he,mul_inv_cancel] at hc
  have hi : permN 4 k (u⁻¹ : RootPerm) = owner4 k := hc.trans hn
  have a := visits_le r k (u⁻¹ : RootPerm)
  have b := visits_le r (owner4 k) u
  rw [hi] at a
  rw [he] at b
  exact le_antisymm a b

theorem all_visits {r : ℕ} (hr : r ∈ T8.toList) :
    (∑ k ∈ (genD 4).toFinset, visits r k) = ((orbit8 r).card : ℚ) := by
  unfold visits
  rw [sum_comm]
  calc
    _ = ∑ _m ∈ orbit8 r, (1 : ℚ) := by
      refine sum_congr rfl fun m hm => ?_
      have hc := List.mem_toFinset.mpr (prefix4 hr hm)
      rw [sum_ite_eq,ite_eq_left hc]
    _ = _ := by simp

theorem compressed {r : ℕ} (hr : r ∈ T8.toList) :
    ((orbit8 r).card : ℚ) = ∑ k ∈ roots4.toFinset, (multiplicity k : ℚ) * visits r k := by
  rw [← all_visits hr]
  unfold multiplicity
  exact extension_sum (genD 4).toFinset roots4.toFinset owner4 (visits r)
    (fun _ hm => List.mem_toFinset.mpr (route4 (List.mem_toFinset.mp hm)).1)
    (fun _ hm => visits_owner r (List.mem_toFinset.mp hm))

theorem mass_exact {r : ℕ} (hr : r ∈ T8.toList) :
    ((orbit8 r).card : ℚ) = ∑ m ∈ orbit8 r, mass m := by
  rw [compressed hr]
  unfold visits
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_ite_eq,mass]
  by_cases h : first4 m ∈ roots4
  · simp only [List.mem_toFinset,h,ite_true,count_exact h]
  · simp only [List.mem_toFinset,h,ite_false]

attribute [local irreducible] table4 fourTerm project4 mass

theorem need_by_mass (h : ∀ r ∈ T8.toList,
    8*(table4.read r : ℚ)*(∑ m ∈ orbit8 r, mass m) ≤
    100000000000000*40320*∑ m ∈ orbit8 r, project4 fourTerm m) :
    Need table4 fourTerm := by
  apply need_by_mass4
  intro r hr
  rw [mass_exact hr]
  exact h r hr

#print axioms checked
#print axioms route4
#print axioms count_exact
#print axioms mass_exact
#print axioms need_by_mass
end
end E128.L46Base
