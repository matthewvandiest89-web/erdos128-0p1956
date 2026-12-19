import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K30
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨30, E128.L56Five.Z.Batch30.data, E128.L56Five.Z.Batch30.bl, E128.L56Five.Z.Batch30.pr,
  [10760, 11035, 11034, 10932, 10929, 10899, 10898, 11029, 11028, 11026, 11027, 10955, 10956, 10953, 10954, 10768, 10769, 10914, 10913, 10784, 10767, 10766, 10765, 10764, 10763, 10762, 10761, 10556, 10559, 10558, 10555, 10552, 10551, 10546, 10545, 10548, 10547, 10542, 10541, 10539, 10537, 11710, 11709, 11708, 11707, 11698, 11697, 11696, 11695, 11694, 11693, 11692, 11691, 11690, 11689, 11686, 11685, 11684, 11683, 11678, 11677, 11670, 11667, 11666, 11662, 11661, 11660, 11659, 11655, 11654, 11653, 11652, 11648, 11647, 11646, 11645, 11644, 11643, 11632, 11629, 11628, 11627, 11608, 11607, 11606, 11605, 11604, 11603, 11602, 11601, 11480, 11474, 11473, 11472, 11471, 11446, 11415, 11414], E128.L55Five.K30.steps, E128.L55Five.motion E128.L55Five.K30.a0, E128.L55Five.motion E128.L55Five.K30.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 30 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K30
