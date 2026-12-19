import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K94
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨94, E128.L56Five.Z.Batch94.data, E128.L56Five.Z.Batch94.bl, E128.L56Five.Z.Batch94.pr,
  [11305, 11304, 11303, 11302, 11245, 10561, 11171, 11170, 10782, 10781, 11169, 11168, 10876, 10823, 10822, 10579, 11164, 11066, 11123, 11031, 11077, 11064, 10791, 11047, 10771, 10900, 10775, 10774, 10787, 10818, 10576, 10783, 10780, 10773, 10772, 10770, 10588, 10587, 10578, 10577, 10575, 10574, 10562, 10563, 11747, 11719, 11718, 11568, 11567, 11566, 11537, 11536, 11535, 11520, 11519, 11518, 11517, 11444, 11443, 11442, 11441, 11416, 11115, 10819], E128.L55Five.K94.steps, E128.L55Five.motion E128.L55Five.K94.a0, E128.L55Five.motion E128.L55Five.K94.a0⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 94 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K94
