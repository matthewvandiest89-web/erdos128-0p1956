import L91HtDone
import L71BaseTwo
import L70FiveEnd

/- Bundle 91 end module (ours). With h4 (L71BaseTwo) and ht (L91HtDone) discharged,
   the bound needs only hf; hf itself is reduced to the single bank identity (L70FiveEnd). -/
namespace E128.L91
noncomputable section
universe u

theorem bound_of_hf
    (hf : ∀ x ∈ E128.L30.table, (x.c : ℚ) * E128.L38Final.mass x.mask ≤
      25000000 * E128.L38Final.fiveSum x.mask) :
    E128.L27B.GeneralBound.{u} (1956/10000) :=
  E128.L38Final.two_checks.{u} ht hf

theorem bound (he : E128.L68Five.identityGoal E128.L68Five.bank) :
    E128.L27B.GeneralBound.{u} (1956/10000) :=
  bound_of_hf.{u} (E128.L70Five.hf he)

#print axioms bound_of_hf
#print axioms bound
#check @bound_of_hf
#check @bound
end
end E128.L91
