import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K75
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨75, E128.L56Five.Z.Batch75.data, E128.L56Five.Z.Batch75.bl, E128.L56Five.Z.Batch75.pr,
  [11071, 11068, 11086, 11082, 11085, 11083, 10585, 10581, 11081, 11084, 11070, 10922, 10817, 10816, 10414, 10815, 10750, 10751, 10747, 10745, 10759, 10756, 10753, 10737, 10733, 10534, 10531, 10500, 10532, 10499, 10495, 10492, 10493, 10494, 10490, 11488, 11487, 11484, 11483, 11450, 11449, 11448], E128.L55Five.K75.steps, E128.L55Five.motion E128.L55Five.K75.a0, E128.L55Five.motion E128.L55Five.K75.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 75 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K75
