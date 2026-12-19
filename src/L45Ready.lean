import L45Ready0
import L45Ready1
import L45Ready3
import L45Ready11
import L45Ready12
import L45Ready13
import L45Ready30
import L45Ready75
import L45Ready76
import L45Ready77
import L45Ready86
import L45Ready94
import L45Ready222
import L45Ready236
import L45Ready1099
import L45Ready1100
import L45Ready1101
import L45Ready1108
import L45Ready1109
import L45Ready1110
import L45Ready1118
import L45Ready1182
import L45Ready1184
import L45Ready1185
import L45Ready1187
import L45Ready1196
import L45Ready1197
import L45Ready1246
import L45Ready1260
import L45Ready3294
import L45Ready3296
import L45Ready3298
import L45Ready3302
import L45Ready3308
import L45Ready3440
import L45Ready3448
import L43BasePilot
import L45Ready7672

namespace E128.L45Base
open E128.L36Base E128.L38Join E128.L40Base E128.L43Base E128.L38Six E128.L41Base
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def blocks6 (k : ℕ) : Block :=
  if k = 0 then E128.L45Base.K0.data else
  if k = 1 then E128.L45Base.K1.data else
  if k = 3 then E128.L45Base.K3.data else
  if k = 11 then E128.L45Base.K11.data else
  if k = 12 then E128.L45Base.K12.data else
  if k = 13 then E128.L45Base.K13.data else
  if k = 30 then E128.L45Base.K30.data else
  if k = 75 then E128.L45Base.K75.data else
  if k = 76 then E128.L45Base.K76.data else
  if k = 77 then E128.L45Base.K77.data else
  if k = 86 then E128.L45Base.K86.data else
  if k = 94 then E128.L45Base.K94.data else
  if k = 222 then E128.L45Base.K222.data else
  if k = 236 then E128.L45Base.K236.data else
  if k = 1099 then E128.L45Base.K1099.data else
  if k = 1100 then E128.L45Base.K1100.data else
  if k = 1101 then E128.L45Base.K1101.data else
  if k = 1108 then E128.L45Base.K1108.data else
  if k = 1109 then E128.L45Base.K1109.data else
  if k = 1110 then E128.L45Base.K1110.data else
  if k = 1118 then E128.L45Base.K1118.data else
  if k = 1182 then E128.L45Base.K1182.data else
  if k = 1184 then E128.L45Base.K1184.data else
  if k = 1185 then E128.L45Base.K1185.data else
  if k = 1187 then E128.L45Base.K1187.data else
  if k = 1196 then E128.L45Base.K1196.data else
  if k = 1197 then E128.L45Base.K1197.data else
  if k = 1246 then E128.L45Base.K1246.data else
  if k = 1260 then E128.L45Base.K1260.data else
  if k = 3294 then E128.L45Base.K3294.data else
  if k = 3296 then E128.L45Base.K3296.data else
  if k = 3298 then E128.L45Base.K3298.data else
  if k = 3302 then E128.L45Base.K3302.data else
  if k = 3308 then E128.L45Base.K3308.data else
  if k = 3440 then E128.L45Base.K3440.data else
  if k = 3448 then E128.L45Base.K3448.data else
  if k = 3576 then E128.L43Base.Pilot.data else
  if k = 7672 then E128.L45Base.K7672.data else
  E128.L45Base.K0.data

theorem all_ready : ∀ k ∈ roots6, Ready k (blocks6 k) := by
  intro k hk
  simp only [roots6,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E128.L45Base.K0.ready
  · exact E128.L45Base.K1.ready
  · exact E128.L45Base.K3.ready
  · exact E128.L45Base.K11.ready
  · exact E128.L45Base.K12.ready
  · exact E128.L45Base.K13.ready
  · exact E128.L45Base.K30.ready
  · exact E128.L45Base.K75.ready
  · exact E128.L45Base.K76.ready
  · exact E128.L45Base.K77.ready
  · exact E128.L45Base.K86.ready
  · exact E128.L45Base.K94.ready
  · exact E128.L45Base.K222.ready
  · exact E128.L45Base.K236.ready
  · exact E128.L45Base.K1099.ready
  · exact E128.L45Base.K1100.ready
  · exact E128.L45Base.K1101.ready
  · exact E128.L45Base.K1108.ready
  · exact E128.L45Base.K1109.ready
  · exact E128.L45Base.K1110.ready
  · exact E128.L45Base.K1118.ready
  · exact E128.L45Base.K1182.ready
  · exact E128.L45Base.K1184.ready
  · exact E128.L45Base.K1185.ready
  · exact E128.L45Base.K1187.ready
  · exact E128.L45Base.K1196.ready
  · exact E128.L45Base.K1197.ready
  · exact E128.L45Base.K1246.ready
  · exact E128.L45Base.K1260.ready
  · exact E128.L45Base.K3294.ready
  · exact E128.L45Base.K3296.ready
  · exact E128.L45Base.K3298.ready
  · exact E128.L45Base.K3302.ready
  · exact E128.L45Base.K3308.ready
  · exact E128.L45Base.K3440.ready
  · exact E128.L45Base.K3448.ready
  · exact E128.L43Base.Pilot.ready
  · exact E128.L45Base.K7672.ready

theorem scores {g : ℕ} (hg : g ∈ pool) :
    (E128.L43Base.score blocks6 g : ℚ) = (H6 : ℚ) * channels (rawSig g) :=
  E128.L43Base.score_eq blocks6 all_ready hg

#print axioms all_ready
#print axioms scores
end
end E128.L45Base
