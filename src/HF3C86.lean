import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K86
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨86, E128.L56Five.Z.Batch86.data, E128.L56Five.Z.Batch86.bl, E128.L56Five.Z.Batch86.pr,
  [10702, 11377, 11376, 11375, 11374, 10836, 10835, 10833, 10832, 11340, 11339, 11272, 11271, 11270, 11269, 11322, 11321, 11317, 11252, 11250, 11309, 11273, 11265, 11263, 11258, 11040, 11039, 11038, 11037, 11181, 10497, 10496, 10503, 10502, 10506, 10505, 11167, 11166, 11062, 11061, 11053, 11052, 11046, 11045, 11041, 11042, 10564, 10567, 10937, 10840, 10839, 10834, 10831, 10830, 10829, 10813, 10814, 10810, 10811, 10712, 10709, 10699, 10696, 10554, 10553, 10550, 10549, 10504, 10501, 10498, 10488, 10486, 11728, 11711, 11636, 11534, 11525, 11516, 11515, 11514, 11513, 11512, 11511, 11510, 11509, 11496, 11495, 11479, 11478, 11477, 11476, 11457, 11456, 11455, 11454, 11430, 11429, 11418, 11417, 11404, 11403, 11190], E128.L55Five.K86.steps, E128.L55Five.motion E128.L55Five.K86.a0, E128.L55Five.motion E128.L55Five.K86.a0⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 86 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K86
