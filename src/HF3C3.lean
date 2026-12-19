import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K3
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨3, E128.L56Five.Z.Batch3.data, E128.L56Five.Z.Batch3.bl, E128.L56Five.Z.Batch3.pr,
  [11301, 11300, 11297, 11294, 11293, 11292, 11283, 11280, 11285, 11282, 11284, 11281, 11231, 11119, 11120, 11226, 11225, 10378, 11229, 11227, 11192, 11189, 11188, 11138, 11137, 11107, 11103, 11102, 10396, 10386, 10387, 10959, 10958, 10957, 10942, 10941, 10938, 10924, 10645, 10902, 10389, 10379, 10640, 10642, 10643, 10637, 10635, 10636, 10634, 10408, 10633, 10632, 10631, 10395, 10385, 10394, 10398, 10397, 10392, 10391, 10388, 10384, 10382, 10383, 10380, 11746, 11745, 11744, 11730, 11729, 11626, 11625, 11624, 11623, 11621, 11620, 11619, 11618, 11598, 11597, 11565, 11564, 11561, 11560, 11559, 11558, 11527, 11526, 11524, 11523, 11522, 11521, 11494, 11493, 11492, 11491, 11419, 11402, 11394, 11393, 11389, 11388], E128.L55Five.K3.steps, E128.L55Five.motion E128.L55Five.K3.a0, E128.L55Five.motion E128.L55Five.K3.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 3 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K3
