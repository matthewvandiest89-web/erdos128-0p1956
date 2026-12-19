import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K11
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨11, E128.L56Five.Z.Batch11.data, E128.L56Five.Z.Batch11.bl, E128.L56Five.Z.Batch11.pr,
  [11133, 11370, 11135, 11139, 11242, 11223, 11222, 10897, 10681, 11210, 11126, 10862, 11118, 11110, 11117, 11116, 11109, 11108, 10421, 10420, 10982, 10981, 10925, 10927, 10865, 10866, 10864, 10693, 10682, 10678, 10428, 10426, 10424, 10427, 10422, 10453, 10452, 10451, 10446, 10441, 10444, 10430, 11727, 11682, 11681, 11680, 11676, 11675, 11674, 11673, 11672, 11671, 11622, 11617, 11541, 11540, 11539, 11538, 11486, 11485, 11399, 11398, 11397], E128.L55Five.K11.steps, E128.L55Five.motion E128.L55Five.K11.a0, E128.L55Five.motion E128.L55Five.K11.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 11 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K11
