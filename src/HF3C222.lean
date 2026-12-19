import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K222
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨222, E128.L56Five.Z.Batch222.data, E128.L56Five.Z.Batch222.bl, E128.L56Five.Z.Batch222.pr,
  [10812, 10977, 10975, 10979, 10978, 10976, 10974, 10518, 10519, 10520, 10517, 10521, 10608, 10607, 10572, 10571, 10570, 10573, 10569, 11741, 11740, 11739, 11738, 11737, 11736, 11735, 11732, 11731, 11726, 11658, 11657, 11656, 11651, 11650, 11649, 11557, 11556, 11555, 11554, 11553, 11552, 11551, 11550, 11549, 11548, 11547, 11546, 11545, 11544, 11543, 11542], E128.L55Five.K222.steps, E128.L55Five.motion E128.L55Five.K222.a0, E128.L55Five.motion E128.L55Five.K222.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 222 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K222
