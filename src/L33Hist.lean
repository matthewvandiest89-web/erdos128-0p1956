import L30Bridge
/-! Correctness of sparse signature tables. Zero entries can be omitted.
    Multiplicities are natural numbers and the local bounds are signed integers.
    No rounding of a negative number towards zero is allowed. -/
namespace E128.L33
open Finset E128.L30
noncomputable section
set_option maxHeartbeats 600000
variable {I K : Type} [DecidableEq K]

def hit (s : Finset I) (key : I → K) (k : K) := (s.filter fun i => key i = k).card

def score (keys : Finset K) (n : K → ℕ) (lo : K → ℤ) : ℤ :=
  ∑ k ∈ keys, (n k : ℤ)*lo k

theorem hist (s : Finset I) (key : I → K) (keys : Finset K)
    (n : K → ℕ) (lo : K → ℤ) (counts : ∀ k ∈ keys, n k = hit s key k) :
    score keys n lo = ∑ i ∈ s, if key i ∈ keys then lo (key i) else 0 := by
  calc
    _ = ∑ k ∈ keys, ∑ i ∈ s, if key i = k then lo k else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [counts k hk,hit,← sum_filter,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq]

structure Certificate (s : Finset I) (key : I → K) (value : K → ℚ) (target : ℤ) where
  keys : Finset K
  n : K → ℕ
  lo : K → ℤ
  den : ℕ
  pos : 0 < den
  counts : ∀ k ∈ keys, n k = hit s key k
  localBound : ∀ k ∈ keys, (lo k : ℚ) ≤ (den : ℚ) * value k
  omitted : ∀ i ∈ s, key i ∉ keys → 0 ≤ value (key i)
  check : target * 362880 * (den : ℤ) ≤ 100000000 * score keys n lo

theorem sound {s : Finset I} {key : I → K} {value : K → ℚ} {target : ℤ}
    (c : Certificate s key value target) :
    (target : ℚ) ≤ scale * ∑ i ∈ s, value (key i) := by
  have hp : (0 : ℚ) < c.den := by exact_mod_cast c.pos
  have hi : (score c.keys c.n c.lo : ℚ) ≤ (c.den : ℚ) * ∑ i ∈ s, value (key i) := by
    rw [hist s key c.keys c.n c.lo c.counts,Int.cast_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases h : key i ∈ c.keys
    · rw [ite_eq_left h]
      exact c.localBound _ h
    · rw [ite_eq_right h,Int.cast_zero]
      exact mul_nonneg hp.le (c.omitted i hi h)
  have hc : (target : ℚ) * 362880 * (c.den : ℚ) ≤ 100000000 * (score c.keys c.n c.lo : ℚ) := by
    exact_mod_cast c.check
  unfold scale
  apply le_of_mul_le_mul_right _ hp
  linarith only [hi,hc]

#print axioms hist
#print axioms sound
end
end E128.L33
