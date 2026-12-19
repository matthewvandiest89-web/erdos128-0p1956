import L41BasePack
import L40BaseJoint
import L38TopBuckets

/- Cancel a common positive 10^14 before aggregating. The contribution
   at an oriented graph contains its signed score and its own fee.
   One radix identity checks every target. -/
namespace E128.L44Base
open E128.L29 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L38Cubes E128.L40Base E128.L41Base E128.L41Base.Pack
open E128.L38Top (bucket packed_buckets)
open E128.L38Outer (code)
open Finset
noncomputable section
set_option maxHeartbeats 690000
set_option maxRecDepth 100000

def smaller : ℤ := 10^122
theorem factor : H6 = 100000000000000 * smaller := by norm_num [H6,smaller]

def orderedPool : Finset ℕ := pool.filter ordered
def residual (z : ℕ → ℤ) (g : ℕ) :=
  multZ g * (40320*z g - 2*smaller*table6.read (owner8 g)*(known (first6 g) : ℤ))

attribute [local irreducible] owner8 pool roots6 T8 known table6 H6 smaller

theorem member {g : ℕ} (hg : g ∈ orderedPool) : owner8 g ∈ T8.toList :=
  (locate ((pool_exact g).mp (mem_filter.mp hg).1).1).1

theorem by_owner (r : ℕ) :
    sortedPool r = orderedPool.filter fun g => owner8 g = r := by
  ext g
  simp only [sortedPool,filed,orderedPool,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

attribute [local irreducible] multZ orderedPool first6

theorem residual_sum (z : ℕ → ℤ) (r : ℕ) :
    (∑ g ∈ sortedPool r, residual z g) =
      40320*total z r - 2*smaller*table6.read r*amount r := by
  rw [total,amount,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun g hg => ?_
  rw [by_owner] at hg
  rw [residual,(mem_filter.mp hg).2]
  ring

theorem scaled_target {t a l : ℤ} (h : 0 ≤ 40320*t - 2*smaller*l*a) :
    2*H6*l*a ≤ 100000000000000*40320*t := by
  rw [factor]
  linarith only [h]

attribute [local irreducible] sortedPool amount total residual channels rawSig

theorem group_sum (idx : ℕ → ℕ)
    (hu : ∀ r ∈ T8.toList, ∀ q ∈ T8.toList, idx r = idx q → r = q)
    (z : ℕ → ℤ) {r : ℕ} (hr : r ∈ T8.toList) :
    bucket orderedPool (residual z) (fun g => idx (owner8 g)) (idx r) =
      ∑ g ∈ sortedPool r, residual z g := by
  rw [by_owner,bucket,sum_filter]
  refine sum_congr rfl fun g hg => ?_
  have h : idx (owner8 g) = idx r ↔ owner8 g = r :=
    ⟨hu _ (member hg) r hr,congrArg idx⟩
  simp only [h,mul_ite,mul_one,mul_zero]

def absolute (z : ℕ → ℤ) := ∑ g ∈ orderedPool, |residual z g|
def combined (idx : ℕ → ℕ) (z : ℕ → ℤ) :=
  ∑ g ∈ orderedPool, residual z g * radix^(idx (owner8 g))

theorem grouped {n : ℕ} (idx : ℕ → ℕ)
    (hi : ∀ r ∈ T8.toList, idx r < n)
    (hu : ∀ r ∈ T8.toList, ∀ q ∈ T8.toList, idx r = idx q → r = q)
    (z w : ℕ → ℤ)
    (ha : absolute z < half)
    (hw : ∀ i < n, 0 ≤ w i ∧ w i < half)
    (he : combined idx z = code radix n w)
    (r : ℕ) (hr : r ∈ T8.toList) :
    2*H6*table6.read r*amount r ≤ 100000000000000*40320*total z r := by
  have hb : 0 < radix := by norm_num [radix]
  have hh : half + half ≤ radix := by decide +kernel
  have hj : ∀ g ∈ orderedPool, idx (owner8 g) < n := fun _ h => hi _ (member h)
  have he' : ∀ i < n, 0 ≤ w i + half ∧ w i + half < radix := by
    intro i h
    obtain ⟨h1,h2⟩ := hw i h
    omega
  have h := packed_buckets orderedPool (residual z) hb hh (fun g => idx (owner8 g))
    hj w ha he' he (idx r) (hi r hr)
  rw [group_sum idx hu z hr,residual_sum] at h
  apply scaled_target
  rw [h]
  exact (hw _ (hi r hr)).1

theorem h6_grouped {n : ℕ} (idx : ℕ → ℕ)
    (hi : ∀ r ∈ T8.toList, idx r < n)
    (hu : ∀ r ∈ T8.toList, ∀ q ∈ T8.toList, idx r = idx q → r = q)
    (z w : ℕ → ℤ)
    (hs : ∀ g ∈ pool, ordered g → (z g : ℚ) ≤ H6 * channels (rawSig g))
    (ha : absolute z < half)
    (hw : ∀ i < n, 0 ≤ w i ∧ w i < half)
    (he : combined idx z = code radix n w) : Need table6 sixTerm :=
  h6_of_integers H6 scales.2.2.1 z hs (grouped idx hi hu z w ha hw he)

#print axioms factor
#print axioms residual_sum
#print axioms grouped
#print axioms h6_grouped
end
end E128.L44Base
