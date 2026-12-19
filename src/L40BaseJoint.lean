import L40BaseFees
import L40BaseSorted

/- Numerator and denominator on one and the same set of oriented masks.
   No orbit cardinalities or permutations in either input to h6_of_integers. -/
namespace E128.L40Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open Finset
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 100000

def activeFee (g : ℕ) : ℚ := if first6 g ∈ roots6 then (known (first6 g) : ℚ) else 0
def orientedFee (g : ℕ) : ℚ :=
  if ordered g then weight (cellM 6 6 g) (cellM 6 7 g)*activeFee g else 0

private theorem pair_balance (a b : ℕ) (v : ℚ) :
    (if a ≤ b then weight a b*v else 0) +
      (if b ≤ a then weight b a*v else 0) = 2*v := by
  rcases lt_trichotomy a b with h|h|h
  · simp [weight,h.le,h.ne,h.not_ge]
  · simp [weight,h,two_mul]
  · simp [weight,h.le,h.ne,h.not_ge]

attribute [local irreducible] known roots6

theorem balance_fee (m : ℕ) (u : P8) :
    orientedFee (move8 m u) + orientedFee (move8 (move8 m u) flip) =
      2 * activeFee (move8 m u) := by
  rw [compose8]
  obtain ⟨rm,_,am,bm,_⟩ := matches_run m u
  obtain ⟨rn,_,bn,an,_⟩ := matches_flip m u
  unfold orientedFee activeFee ordered first6 move8 flip
  simp only [rm,am,bm,rn,an,bn]
  exact pair_balance _ _ _

attribute [local irreducible] orbit8 move8 channels rawSig table6 fee

theorem order_fee (r : ℕ) :
    (∑ g ∈ orbit8 r, orientedFee g) = ∑ g ∈ orbit8 r, activeFee g := by
  have he : (∑ g ∈ orbit8 r, (orientedFee g + orientedFee (move8 g flip))) =
      ∑ g ∈ orbit8 r, 2 * activeFee g := by
    refine sum_congr rfl fun g hg => ?_
    unfold orbit8 at hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact balance_fee r u
  rw [sum_add_distrib,orbit_shift,← mul_sum] at he
  linarith only [he]

theorem sorted_mass {r : ℕ} (hr : r ∈ T8.toList) :
    ((orbit8 r).card : ℚ) =
      ∑ g ∈ sortedPool r, weight (cellM 6 6 g) (cellM 6 7 g)*(known (first6 g) : ℚ) := by
  rw [same_pool_mass hr,sortedPool, filed_exact hr,sum_filter,sum_filter,sum_filter]
  refine Eq.trans ?_ ((order_fee r).symm.trans ?_)
  · refine sum_congr rfl fun g _ => ?_
    unfold activeFee first6
    by_cases h : g % 2^cC 6 ∈ roots6
    · simp [h,fee_eq h]
    · simp [h]
  · refine sum_congr rfl fun g _ => ?_
    unfold orientedFee activeFee first6
    by_cases h : g % 2^cC 6 ∈ roots6 <;> simp [h]

def multZ (g : ℕ) : ℤ := if cellM 6 6 g = cellM 6 7 g then 1 else 2
def amount (r : ℕ) : ℤ := ∑ g ∈ sortedPool r, multZ g * (known (first6 g) : ℤ)
def total (z : ℕ → ℤ) (r : ℕ) : ℤ := ∑ g ∈ sortedPool r, multZ g * z g

theorem mult_cast (g : ℕ) :
    (multZ g : ℚ) = weight (cellM 6 6 g) (cellM 6 7 g) := by
  unfold multZ weight
  split <;> norm_num

theorem amount_exact {r : ℕ} (hr : r ∈ T8.toList) :
    (amount r : ℚ) = ((orbit8 r).card : ℚ) := by
  rw [sorted_mass hr,amount,Int.cast_sum]
  simp only [Int.cast_mul,Int.cast_natCast,mult_cast]

theorem total_le {H : ℤ} {z : ℕ → ℤ}
    (h : ∀ g ∈ pool, ordered g → (z g : ℚ) ≤ H * channels (rawSig g))
    {r : ℕ} (hr : r ∈ T8.toList) :
    (total z r : ℚ) ≤ H * labellingScore r := by
  rw [← sorted_sum hr,total,Int.cast_sum,mul_sum]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hf,ho⟩ := mem_filter.mp hg
  have hp : g ∈ pool := (mem_filter.mp hf).1
  have hw : 0 ≤ weight (cellM 6 6 g) (cellM 6 7 g) := by unfold weight; split <;> norm_num
  rw [Int.cast_mul,mult_cast,mul_left_comm (H : ℚ)]
  exact mul_le_mul_of_nonneg_left (h g hp ho) hw

private theorem scale_back {a b d t H : ℚ} (hH : 0 < H)
    (ht : t ≤ H*d) (hb : 2*H*a*b ≤ 100000000000000*40320*t) :
    2*a*b ≤ 100000000000000*40320*d := by
  apply (mul_le_mul_iff_left₀ hH).mp
  linarith only [ht,hb]

attribute [local irreducible] amount total labellingScore

theorem h6_of_integers (H : ℤ) (hH : 0 < H) (z : ℕ → ℤ)
    (hs : ∀ g ∈ pool, ordered g → (z g : ℚ) ≤ H * channels (rawSig g))
    (ht : ∀ r ∈ T8.toList,
      2*H*table6.read r*amount r ≤ 100000000000000*40320*total z r) :
    Need table6 sixTerm := by
  apply need_by_mass
  intro r hr
  rw [← amount_exact hr]
  apply scale_back (H:=(H : ℚ)) (t:=(total z r : ℚ)) (by exact_mod_cast hH) (total_le hs hr)
  exact_mod_cast ht r hr

#print axioms sorted_mass
#print axioms amount_exact
#print axioms total_le
#print axioms h6_of_integers
end
end E128.L40Base
