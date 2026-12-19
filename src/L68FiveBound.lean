import L68FiveBank
import L68FiveFinal

/- Only the two aggregate statements about the concrete data remain.
   The first is a bound on a sum of absolute values. The second is
   equality of the signed radix expansion with the computed margins. -/
namespace E128.L68Five
open E128.L29 E128.L30
open E128.L38Final (fiveSum mass)
open E128.L46Odd (slot9)
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 100000

attribute [local irreducible] R9 table bank normGoal identityGoal
  Digits.value slot9 fiveSum mass E128.L33Top.autCount

theorem five_column (hn : normGoal bank) (he : identityGoal bank) :
    ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask :=
  actual_hf certified hn he

theorem mass_column (hn : normGoal bank) (he : identityGoal bank) :
    ∀ r ∈ R9, (E128.L33Top.autCount r : ℤ) * (Digits.value (slot9 r) % 524288) = 362880 :=
  actual_mass hn he

#print axioms five_column
#print axioms mass_column
end
end E128.L68Five
