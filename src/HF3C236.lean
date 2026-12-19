import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K236
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨236, E128.L56Five.Z.Batch236.data, E128.L56Five.Z.Batch236.bl, E128.L56Five.Z.Batch236.pr,
  [11025, 11022, 11020, 11023, 11018, 11016, 10611, 10613, 10609, 10602, 10595, 10591, 10908, 10907, 10903, 10904, 10912, 10911, 10910, 10909, 10906, 10905, 10887, 10880, 10885, 10878, 10882, 10744, 10741, 10743, 10742, 10590, 10592, 10598, 10604, 10594, 10599, 10740, 10603, 10601, 10600, 10596, 11592, 11591, 11590, 11589, 11588, 11587, 11586, 11585, 11584, 11583, 11508, 11507, 11506, 11505, 11504, 11503, 11502, 11501], E128.L55Five.K236.steps, E128.L55Five.motion E128.L55Five.K236.a0, E128.L55Five.motion E128.L55Five.K236.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 236 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K236
