import L46Three
import L67BaseFour

/- Final splice for the even-root calculations. Both odd-root inequalities
   remain hypotheses until checked by their own certificates. -/
namespace E128.L38Final
open E128.L30 E128.L29 E128.L33 E128.L38Join E128.L38Base Finset
noncomputable section
universe u

theorem two_checks
    (ht : ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask)
    (hf : ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask) :
    E128.L27B.GeneralBound.{u} (1956/10000) :=
  three_checks ht hf E128.L56Base.h4_done

#print axioms E128.L56Base.h4_done
#print axioms two_checks
#check two_checks
end
end E128.L38Final
