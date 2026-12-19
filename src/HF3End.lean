import HF3Identity
import L91End

/- With ht (bundle 91, L91HtDone) and h4 (L71BaseTwo) discharged, hf closes the bound 0.1956.
   If L91End is not available use `E128.L38Final.one_identity ht E128.HF3.identity` (L90End). -/
namespace E128.HF3
noncomputable section
universe u

theorem bound : E128.L27B.GeneralBound.{u} (1956/10000) := E128.L91.bound.{u} identity

#print axioms bound
#check @bound
end
end E128.HF3
