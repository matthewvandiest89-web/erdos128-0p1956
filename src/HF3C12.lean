import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K12
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨12, E128.L56Five.Z.Batch12.data, E128.L56Five.Z.Batch12.bl, E128.L56Five.Z.Batch12.pr,
  [11330, 11333, 11335, 11328, 11334, 11332, 11329, 11331, 10365, 10359, 10358, 10364, 11221, 11218, 11217, 11214, 11213, 11212, 11094, 11090, 11098, 11099, 10614, 10618, 10616, 11114, 11113, 11112, 11111, 10895, 10893, 10891, 10889, 10888, 10846, 10850, 10844, 10848, 10849, 10847, 10843, 10845, 10627, 10625, 10621, 10624, 10622, 10623, 10626, 10615, 10617, 10619, 10620, 10406, 10404, 10401, 10399, 10369, 10367, 10368, 10366, 10363, 10362, 10361, 10360, 11717, 11716, 11715, 11714, 11563, 11562, 11533, 11532, 11531, 11530, 11529, 11528, 11500, 11499, 11498, 11497, 11490, 11489, 11482, 11481, 11461, 11460, 11459, 11458, 11447, 11439, 11438, 11436, 11433, 11432, 11431, 11421, 11392, 11391, 11390], E128.L55Five.K12.steps, E128.L55Five.motion E128.L55Five.K12.a0, E128.L55Five.motion E128.L55Five.K12.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 12 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K12
