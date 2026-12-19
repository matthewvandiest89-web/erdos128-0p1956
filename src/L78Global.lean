import L78TopUniform

/- Use the smaller denominator throughout the signed seven-root column.
   No lifted 448-bit coefficients are needed for the row comparison. -/
namespace E128.L78Top
open E128.L27 E128.L29 E128.L30 E128.L33Top E128.L36Top
open E128.L38Final E128.L38Top E128.L46Odd Finset
open E128.L42Cut (Entry restore)
noncomputable section
set_option maxHeartbeats 850000

def base104 : ℤ := 2^104
def half104 : ℤ := 2^103

def smallScore (D : ℕ → Chart) (s : Sig) :=
  uniform (D s.1) (vectorCap (D s.1).l) s.1 s.2.1 s.2.2.1 s.2.2.2

attribute [local irreducible] owner pool filed R9 table autCount roots rows220b
  mass sevenSum value slot9 smallScore

theorem small_le {z : List Entry} (hz : project7 rows220b = z.map restore)
    (D : ℕ → Chart) (valid : ∀ k ∈ roots, Valid z k (D k))
    {s : Sig} (hs : s ∈ pool) :
    (smallScore D s : ℚ) ≤ (scale : ℚ) * value s := by
  rw [← stream7_pool,List.mem_toFinset] at hs
  obtain ⟨k,hk,hx⟩ := List.mem_flatMap.mp hs
  obtain ⟨he,ha,hb⟩ := origin_walk hx
  rcases s with ⟨u,a,b,e⟩
  change u = k at he
  subst u
  unfold smallScore
  exact uniform_bound hz (valid k hk) (vector_capped _ _) ha hb e

theorem envelope104 {lo : Sig → ℤ}
    (count : pool.card ≤ 86943)
    (bound : ∀ s ∈ pool, |contribution lo s| ≤ (2:ℤ)^84) :
    (∑ s ∈ pool, |contribution lo s|) < half104 := by
  have hc : (pool.card : ℤ) ≤ 86943 := by exact_mod_cast count
  calc
    _ ≤ ∑ _s ∈ pool, (2:ℤ)^84 := sum_le_sum bound
    _ = (pool.card : ℤ) * 2^84 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 86943 * (2:ℤ)^84 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ < half104 := by decide +kernel

theorem ht104 {z : List Entry} (hz : project7 rows220b = z.map restore)
    (D : ℕ → Chart) (valid : ∀ k ∈ roots, Valid z k (D k))
    (W : ℕ → ℤ)
    (hs : (∑ s ∈ pool, |contribution (smallScore D) s|) < half104)
    (hw : ∀ i < 1897, 0 ≤ W i + half104 ∧ W i + half104 < base104)
    (he : (∑ s ∈ pool, contribution (smallScore D) s * base104^(slot9 (owner s))) =
      E128.L38Outer.code base104 1897 W)
    (pass : ∀ x ∈ table, x.a ≠ 0 →
      x.a * mass x.mask * (scale : ℤ) ≤ 50000000 * W (slot9 x.mask)) :
    ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask := by
  have decode := packed_top (by decide +kernel : 0 < base104)
    (by decide +kernel : half104+half104 ≤ base104)
    slot9 (fun r hr => (indexed9 r hr).1) unique9 (smallScore D) W hs hw he
  intro x hx hn
  have hl : (weighted (filed x.mask) (smallScore D) : ℚ) ≤ (scale : ℚ)*sevenSum x.mask := by
    rw [weighted,Int.cast_sum,sevenSum,mul_sum]
    refine sum_le_sum fun s h => ?_
    unfold filed at h
    have hu := small_le hz D valid (mem_filter.mp h).1
    rw [Int.cast_mul,Int.cast_natCast,mul_left_comm (scale : ℚ)]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  rw [decode x.mask (row_mem hx)] at hl
  have hq : (x.a : ℚ) * mass x.mask * (scale : ℚ) ≤ 50000000 * (W (slot9 x.mask) : ℚ) := by
    exact_mod_cast pass x hx hn
  have hp : (0 : ℚ) < scale := by norm_num [scale]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hq,hl]

#print axioms small_le
#print axioms envelope104
#print axioms ht104
end
end E128.L78Top
