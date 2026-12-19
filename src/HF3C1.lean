import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨1, E128.L56Five.Z.Batch1.data, E128.L56Five.Z.Batch1.bl, E128.L56Five.Z.Batch1.pr,
  [11154, 11153, 11152, 11151, 11150, 11149, 11148, 11147, 11146, 11145, 11144, 11143, 11142, 10918, 10951, 10920, 10952, 10917, 10919, 10983, 10861, 10860, 10757, 10717, 10716, 10727, 10726, 10352, 10347, 10351, 10672, 10668, 10669, 10671, 10660, 10659, 10356, 10353, 10354, 10355, 10343, 10344, 10341, 10345, 10342, 11704, 11703, 11702, 11701, 11688, 11687, 11679, 11669, 11668, 11665, 11664, 11663, 11642, 11634, 11633, 11424, 11423, 11412, 11411, 11410, 11409, 11406, 11396, 11395, 11141, 11140], E128.L55Five.K1.steps, E128.L55Five.motion E128.L55Five.K1.a0, E128.L55Five.motion E128.L55Five.K1.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 1 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K1
