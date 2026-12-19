import L45Ready
import L44BaseSplit
import L44BaseSum0
import L44BaseSum1
import L44BaseSum3
import L44BaseSum11
import L44BaseSum12
import L44BaseSum13
import L44BaseSum30
import L44BaseSum75
import L44BaseSum76
import L44BaseSum77
import L44BaseSum86
import L44BaseSum94
import L44BaseSum222
import L44BaseSum236
import L44BaseSum1099
import L44BaseSum1100
import L44BaseSum1101
import L44BaseSum1108
import L44BaseSum1109
import L44BaseSum1110
import L44BaseSum1118
import L44BaseSum1182
import L44BaseSum1184
import L44BaseSum1185
import L44BaseSum1187
import L44BaseSum1196
import L44BaseSum1197
import L44BaseSum1246
import L44BaseSum1260
import L44BaseSum3294
import L44BaseSum3296
import L44BaseSum3298
import L44BaseSum3302
import L44BaseSum3308
import L44BaseSum3440
import L44BaseSum3448
import L44BasePilot
import L44BaseSum7672

namespace E128.L44Base
open E128.L36Base E128.L38Join E128.L40Base E128.L41Base.Pack E128.L45Base
open E128.L38Outer (code)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 4800000
set_option maxRecDepth 100000

def subtotals (k : ℕ) : Pair :=
  if k = 0 then E128.L44Base.K0.target else
  if k = 1 then E128.L44Base.K1.target else
  if k = 3 then E128.L44Base.K3.target else
  if k = 11 then E128.L44Base.K11.target else
  if k = 12 then E128.L44Base.K12.target else
  if k = 13 then E128.L44Base.K13.target else
  if k = 30 then E128.L44Base.K30.target else
  if k = 75 then E128.L44Base.K75.target else
  if k = 76 then E128.L44Base.K76.target else
  if k = 77 then E128.L44Base.K77.target else
  if k = 86 then E128.L44Base.K86.target else
  if k = 94 then E128.L44Base.K94.target else
  if k = 222 then E128.L44Base.K222.target else
  if k = 236 then E128.L44Base.K236.target else
  if k = 1099 then E128.L44Base.K1099.target else
  if k = 1100 then E128.L44Base.K1100.target else
  if k = 1101 then E128.L44Base.K1101.target else
  if k = 1108 then E128.L44Base.K1108.target else
  if k = 1109 then E128.L44Base.K1109.target else
  if k = 1110 then E128.L44Base.K1110.target else
  if k = 1118 then E128.L44Base.K1118.target else
  if k = 1182 then E128.L44Base.K1182.target else
  if k = 1184 then E128.L44Base.K1184.target else
  if k = 1185 then E128.L44Base.K1185.target else
  if k = 1187 then E128.L44Base.K1187.target else
  if k = 1196 then E128.L44Base.K1196.target else
  if k = 1197 then E128.L44Base.K1197.target else
  if k = 1246 then E128.L44Base.K1246.target else
  if k = 1260 then E128.L44Base.K1260.target else
  if k = 3294 then E128.L44Base.K3294.target else
  if k = 3296 then E128.L44Base.K3296.target else
  if k = 3298 then E128.L44Base.K3298.target else
  if k = 3302 then E128.L44Base.K3302.target else
  if k = 3308 then E128.L44Base.K3308.target else
  if k = 3440 then E128.L44Base.K3440.target else
  if k = 3448 then E128.L44Base.K3448.target else
  if k = 3576 then E128.L44Base.Pilot.target else
  if k = 7672 then E128.L44Base.K7672.target else
  (0,0)

theorem accumulated :
    (roots6.map subtotals).sum = (budget,code radix 410 expected) := by decide +kernel

attribute [local irreducible] portion table6
theorem every_subtotal : ∀ k ∈ roots6, portion (blocks6 k) k = subtotals k := by
  intro k hk
  simp only [roots6,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E128.L44Base.K0.checked
  · exact E128.L44Base.K1.checked
  · exact E128.L44Base.K3.checked
  · exact E128.L44Base.K11.checked
  · exact E128.L44Base.K12.checked
  · exact E128.L44Base.K13.checked
  · exact E128.L44Base.K30.checked
  · exact E128.L44Base.K75.checked
  · exact E128.L44Base.K76.checked
  · exact E128.L44Base.K77.checked
  · exact E128.L44Base.K86.checked
  · exact E128.L44Base.K94.checked
  · exact E128.L44Base.K222.checked
  · exact E128.L44Base.K236.checked
  · exact E128.L44Base.K1099.checked
  · exact E128.L44Base.K1100.checked
  · exact E128.L44Base.K1101.checked
  · exact E128.L44Base.K1108.checked
  · exact E128.L44Base.K1109.checked
  · exact E128.L44Base.K1110.checked
  · exact E128.L44Base.K1118.checked
  · exact E128.L44Base.K1182.checked
  · exact E128.L44Base.K1184.checked
  · exact E128.L44Base.K1185.checked
  · exact E128.L44Base.K1187.checked
  · exact E128.L44Base.K1196.checked
  · exact E128.L44Base.K1197.checked
  · exact E128.L44Base.K1246.checked
  · exact E128.L44Base.K1260.checked
  · exact E128.L44Base.K3294.checked
  · exact E128.L44Base.K3296.checked
  · exact E128.L44Base.K3298.checked
  · exact E128.L44Base.K3302.checked
  · exact E128.L44Base.K3308.checked
  · exact E128.L44Base.K3440.checked
  · exact E128.L44Base.K3448.checked
  · exact E128.L44Base.Pilot.checked
  · exact E128.L44Base.K7672.checked

theorem h6 : Need table6 sixTerm :=
  h6_of_subtotals blocks6 subtotals all_ready every_subtotal accumulated

#print axioms accumulated
#print axioms every_subtotal
#print axioms h6
end
end E128.L44Base
