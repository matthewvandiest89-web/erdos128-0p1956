import L98Goal
import L97WordSum

/- This equality identifies both components, including the sum
   of absolute values before aggregating like slots. -/
namespace E128.L98
open E128.L81Chart (Goal)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same237048 : E128.L97.target 237048 = K237048.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target K237048.target
theorem completed237048 : Goal 237048 (E128.L97.target 237048) := by
  rw [same237048]
  exact K237048.completed

#print axioms same237048
#print axioms completed237048
end
end E128.L98
