import L70FiveChecks
import L68FiveBound

/- The original two aggregate hypotheses reduce to one. The identity
   still needs an exact arithmetic proof from the actual source lists. -/
namespace E128.L70Five
open E128.L29 E128.L30 E128.L55Five E128.L68Five
open E128.L38Final (fiveSum mass)
open E128.L46Odd (slot9)
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 100000

attribute [local irreducible] World.data table R9 compact bank together deposit
  identityGoal slot9 Digits.value fiveSum mass E128.L33Top.autCount

private theorem scale : Digits.offset = 2^399 := by decide +kernel

theorem norm_bank : normGoal bank := by
  rw [normGoal,scale]
  exact norm_small World.checked bank_small

theorem hf (he : identityGoal bank) :
    ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask :=
  five_column norm_bank he

theorem slots (he : identityGoal bank) :
    ∀ r ∈ R9, (E128.L33Top.autCount r : ℤ) * (Digits.value (slot9 r) % 524288) = 362880 :=
  mass_column norm_bank he

#print axioms norm_bank
#print axioms hf
#print axioms slots
end
end E128.L70Five
