import L38Done
import L44BaseFinish

namespace E128.L38Final
open E128.L30 E128.L29 E128.L33 E128.L38Join E128.L38Base Finset
noncomputable section
universe u

theorem three_checks
    (ht : ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask)
    (hf : ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask)
    (h4 : Need table4 fourTerm) :
    E128.L27B.GeneralBound.{u} (1956/10000) :=
  four_checks ht hf h4 E128.L44Base.h6

#print axioms three_checks
#check three_checks
end
end E128.L38Final
