import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K76
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨76, E128.L56Five.Z.Batch76.data, E128.L56Five.Z.Batch76.bl, E128.L56Five.Z.Batch76.pr,
  [10692, 10689, 10691, 10677, 10654, 10485, 11307, 11051, 10458, 10459, 11050, 11268, 11262, 11261, 11260, 11259, 11248, 11249, 11246, 11247, 10703, 10705, 10793, 10792, 10795, 10794, 11197, 11195, 11185, 11184, 11183, 10484, 11178, 11177, 11176, 11180, 11179, 10460, 10377, 10461, 10373, 10688, 10684, 10687, 10804, 10372, 10371, 10376, 10375, 10801, 10800, 10799, 10798, 10708, 10707, 10690, 10686, 10683, 10685, 10374, 10370, 11734, 11733, 11725, 11724, 11641, 11640, 11639, 11638, 11616, 11615, 11614, 11613, 11612, 11611, 11610, 11609, 11470, 11469, 11468, 11467, 11466, 11465, 11464, 11463, 11453, 11452, 11440, 11437, 11428, 11427, 11420, 11408], E128.L55Five.K76.steps, E128.L55Five.motion E128.L55Five.K76.a0, E128.L55Five.motion E128.L55Five.K76.a1⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 76 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K76
