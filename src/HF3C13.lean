import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K13
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨13, E128.L56Five.Z.Batch13.data, E128.L56Five.Z.Batch13.bl, E128.L56Five.Z.Batch13.pr,
  [10476, 10473, 10477, 11378, 11379, 10483, 11072, 10480, 11367, 11366, 11359, 11358, 11206, 11204, 11363, 11362, 11209, 11208, 11361, 11360, 11323, 11324, 10440, 10439, 10647, 10646, 10434, 10432, 11279, 11278, 11277, 11060, 11207, 11205, 11275, 11274, 10658, 10657, 10449, 10431, 10433, 11200, 11078, 11059, 11058, 11055, 10827, 10826, 10961, 10960, 10935, 10949, 10948, 10869, 10868, 10867, 10901, 10653, 10652, 10650, 10649, 10648, 10482, 10481, 10464, 10463, 11721, 11720, 11713, 11712, 11706, 11705, 11700, 11699, 11637, 11635, 11631, 11630, 11578, 11577, 11576, 11575, 11574, 11573, 11572, 11571, 11570, 11569, 11475, 11462, 11451, 11445, 11422, 11407, 11405], E128.L55Five.K13.steps, E128.L55Five.motion E128.L55Five.K13.a0, E128.L55Five.motion E128.L55Five.K13.a0⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 13 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K13
