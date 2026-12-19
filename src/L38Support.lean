import L38Normalize
import L38WitnessA
import L38WitnessB

/-! All fourteen root masks with nonzero normalization fee occur
in the actual product terms of the five-root certificate. -/
namespace E128.L38Five
open E128.L33Five
attribute [local irreducible] active fee

theorem support (k : ℕ) (h : fee k ≠ 0) : active k = true := by
  by_contra hn
  have neq (i : ℕ) (hi : active i = true) : k ≠ i := by
    intro he
    exact hn (he.symm ▸ hi)
  apply h
  unfold fee
  simp only [ite_eq_right (neq 0 root0),
    ite_eq_right (neq 1 root1),
    ite_eq_right (neq 3 root3),
    ite_eq_right (neq 11 root11),
    ite_eq_right (neq 12 root12),
    ite_eq_right (neq 13 root13),
    ite_eq_right (neq 30 root30),
    ite_eq_right (neq 75 root75),
    ite_eq_right (neq 76 root76),
    ite_eq_right (neq 77 root77),
    ite_eq_right (neq 86 root86),
    ite_eq_right (neq 94 root94),
    ite_eq_right (neq 222 root222),
    ite_eq_right (neq 236 root236)]

#print axioms support
end E128.L38Five
