import HF3Sum
import L68FiveBank
import L61FiveAll

namespace E128.HF3.K77
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def ctx : Ctx := ⟨77, E128.L56Five.Z.Batch77.data, E128.L56Five.Z.Batch77.bl, E128.L56Five.Z.Batch77.pr,
  [10411, 10435, 11347, 11348, 11105, 10973, 11106, 11104, 11369, 11357, 11355, 11354, 11356, 10963, 11353, 11352, 11351, 11306, 11314, 11313, 11316, 11315, 11308, 10456, 10455, 10721, 10724, 11241, 10730, 11203, 11202, 11201, 10967, 10971, 10966, 10965, 11067, 11036, 11043, 11044, 10457, 11014, 11013, 11015, 10980, 10972, 10419, 10418, 10969, 10968, 10855, 10856, 10877, 10859, 10731, 10729, 10718, 10719, 10715, 10438, 10437, 10469, 10462, 10454, 10436, 10423, 10413, 10412, 10410, 10409, 11743, 11742, 11723, 11722, 11600, 11599, 11596, 11595, 11594, 11593, 11582, 11581, 11580, 11579, 11435, 11434, 11426, 11425, 11401, 11400], E128.L55Five.K77.steps, E128.L55Five.motion E128.L55Five.K77.a0, E128.L55Five.motion E128.L55Five.K77.a0⟩

theorem hv : E128.L68Five.bank ctx.k = E128.L56Five.Z.entry ctx.u ctx.bs ctx.rs := by
  first | rfl | with_unfolding_all rfl

theorem hD : ∀ p, (E128.L106Five.D ctx.k).choose p = E128.L55Five.chain ctx.m0 ctx.m1 (ctx.st p) := by
  intro p
  first | rfl | with_unfolding_all rfl

theorem hk : 77 ∈ E128.L55Five.labels := by decide +kernel
end
end E128.HF3.K77
