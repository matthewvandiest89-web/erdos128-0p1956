import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K0
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨0, E128.L56Five.Z.Batch0.data, E128.L56Five.Z.Batch0.bl, E128.L56Five.Z.Batch0.pr,
  [11001, 10997, 11000, 10994, 10996, 10992, 10991, 10984, 10986, 10523, 10530, 10527, 10526, 10528, 10512, 10522, 10515, 10510, 10513, 10509, 10507, 10508, 10529, 10525, 10516, 10514, 10511, 11413], E128.L55Five.K0.steps, E128.L55Five.motion E128.L55Five.K0.a0, E128.L55Five.motion E128.L55Five.K0.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 0 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K0
