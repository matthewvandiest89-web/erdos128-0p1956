import L40BasePool

/- Sort the final two cells by averaging over their exchange. No assumption
   about absence of fixed points is needed, even for equal cells. -/
namespace E128.L40Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 100000

def weight (a b : ℕ) : ℚ := if a = b then 1 else 2
abbrev ordered (m : ℕ) := cellM 6 6 m ≤ cellM 6 7 m
def sortedPool (r : ℕ) := (filed r).filter ordered
def dropScore (m : ℕ) : ℚ :=
  if ordered m then weight (cellM 6 6 m) (cellM 6 7 m)*channels (rawSig m) else 0

def flip : P8 := Equiv.swap 6 7

theorem balance (m : ℕ) (u : P8) :
    dropScore (move8 m u) + dropScore (move8 (move8 m u) flip) =
      2 * channels (rawSig (move8 m u)) := by
  rw [compose8]
  obtain ⟨rm,_,am,bm,em⟩ := matches_run m u
  obtain ⟨rn,_,bn,an,en⟩ := matches_flip m u
  unfold dropScore ordered rawSig move8 flip
  simp only [rm,am,bm,em,rn,an,bn,en,min_comm (cell m u 7) (cell m u 6),
    max_comm (cell m u 7) (cell m u 6)]
  rcases lt_trichotomy (cell m u 6) (cell m u 7) with h|h|h
  · simp [weight,h.le,h.ne,h.not_ge]
  · simp [weight,h,two_mul]
  · simp [weight,h.le,h.ne,h.not_ge]

attribute [local irreducible] orbit8 move8 channels rawSig

theorem sorted_orbit (r : ℕ) :
    (∑ g ∈ orbit8 r, dropScore g) = labellingScore r := by
  have he : (∑ g ∈ orbit8 r, (dropScore g + dropScore (move8 g flip))) =
      ∑ g ∈ orbit8 r, 2 * channels (rawSig g) := by
    refine sum_congr rfl fun g hg => ?_
    unfold orbit8 at hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact balance r u
  rw [sum_add_distrib,orbit_shift,← mul_sum] at he
  unfold labellingScore
  linarith only [he]

theorem sorted_sum {r : ℕ} (hr : r ∈ T8.toList) :
    (∑ g ∈ sortedPool r, weight (cellM 6 6 g) (cellM 6 7 g)*channels (rawSig g)) =
      labellingScore r := by
  rw [sortedPool, sum_filter, ← sorted_orbit]
  change (∑ g ∈ filed r, dropScore g) = _
  rw [filed_exact hr,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m % 2^cC 6 ∈ roots6
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have he := unsupported (s:=rawSig m) (by unfold rawSig; exact h)
    simp [dropScore,he]

theorem need_by_sorted (h : ∀ r ∈ T8.toList,
    2*(table6.read r : ℚ)*(orbit8 r).card ≤
    100000000000000*40320*∑ g ∈ sortedPool r,
      weight (cellM 6 6 g) (cellM 6 7 g)*channels (rawSig g)) :
    Need table6 sixTerm := by
  apply need_by_mass
  intro r hr
  rw [← sorted_sum hr]
  exact h r hr

#print axioms balance
#print axioms sorted_sum
#print axioms need_by_sorted
end
end E128.L40Base
