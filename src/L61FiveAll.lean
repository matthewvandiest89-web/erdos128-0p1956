import L55FiveCompact
import L55FiveKey0
import L55FiveKey1
import L55FiveKey3
import L55FiveKey11
import L55FiveKey12
import L55FiveKey13
import L55FiveKey30
import L55FiveKey75
import L55FiveKey76
import L55FiveKey77
import L55FiveKey86
import L55FiveKey94
import L55FiveKey222
import L61FiveKey236

/- All fourteen keys. The fallback is never used on the certified input. -/
namespace E128.L55Five.World
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L38Template (H5)
open E128.L38Final (fiveSum mass)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def data (k : ℕ) : Layout :=
  if k = 0 then K0.data else
  if k = 1 then K1.data else
  if k = 3 then K3.data else
  if k = 11 then K11.data else
  if k = 12 then K12.data else
  if k = 13 then K13.data else
  if k = 30 then K30.data else
  if k = 75 then K75.data else
  if k = 76 then K76.data else
  if k = 77 then K77.data else
  if k = 86 then K86.data else
  if k = 94 then K94.data else
  if k = 222 then K222.data else
  if k = 236 then K236.data else
  plain

theorem checked : Checked data := by
  rw [checked_iff]
  intro k hk
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact K0.valid
  · exact K1.valid
  · exact K3.valid
  · exact K11.valid
  · exact K12.valid
  · exact K13.valid
  · exact K30.valid
  · exact K75.valid
  · exact K76.valid
  · exact K77.valid
  · exact K86.valid
  · exact K94.valid
  · exact K222.valid
  · exact K236.valid

theorem global_plan : Plan (reps data) (rep data) := planned checked

theorem hf (z : Sig → ℤ)
    (hz : ∀ t ∈ compact data, (z t : ℚ) ≤ (H5 : ℚ)*orientationSum data t)
    (hc : ∀ x ∈ table, 0 ≤ weighted x.mask (compact data) (amount data z x.c)) :
    ∀ x ∈ table, (x.c : ℚ)*mass x.mask ≤ 25000000*fiveSum x.mask :=
  hf_compact checked z hz hc

#print axioms checked
#print axioms global_plan
#print axioms hf
end
end E128.L55Five.World
