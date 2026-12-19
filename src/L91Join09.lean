import L91JoinBase
import L83Chart101736
import L83Chart101740
import L83Chart101744
import L83Chart101752
import L83Chart101880
import L83Chart102998
import L83Chart103864
import L83Chart103928

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 09. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same101736 : E128.L97.target 101736 = E128.L83Chart.K101736.target := by
  decide +kernel
theorem same101740 : E128.L97.target 101740 = E128.L83Chart.K101740.target := by
  decide +kernel
theorem same101744 : E128.L97.target 101744 = E128.L83Chart.K101744.target := by
  decide +kernel
theorem same101752 : E128.L97.target 101752 = E128.L83Chart.K101752.target := by
  decide +kernel
theorem same101880 : E128.L97.target 101880 = E128.L83Chart.K101880.target := by
  decide +kernel
theorem same102998 : E128.L97.target 102998 = E128.L83Chart.K102998.target := by
  decide +kernel
theorem same103864 : E128.L97.target 103864 = E128.L83Chart.K103864.target := by
  decide +kernel
theorem same103928 : E128.L97.target 103928 = E128.L83Chart.K103928.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K101736.target E128.L83Chart.K101740.target E128.L83Chart.K101744.target E128.L83Chart.K101752.target E128.L83Chart.K101880.target E128.L83Chart.K102998.target E128.L83Chart.K103864.target E128.L83Chart.K103928.target

theorem goal101736 : E128.L81Chart.Goal 101736 (E128.L97.target 101736) := by
  rw [same101736]
  exact E128.L83Chart.K101736.completed
theorem goal101740 : E128.L81Chart.Goal 101740 (E128.L97.target 101740) := by
  rw [same101740]
  exact E128.L83Chart.K101740.completed
theorem goal101744 : E128.L81Chart.Goal 101744 (E128.L97.target 101744) := by
  rw [same101744]
  exact E128.L83Chart.K101744.completed
theorem goal101752 : E128.L81Chart.Goal 101752 (E128.L97.target 101752) := by
  rw [same101752]
  exact E128.L83Chart.K101752.completed
theorem goal101880 : E128.L81Chart.Goal 101880 (E128.L97.target 101880) := by
  rw [same101880]
  exact E128.L83Chart.K101880.completed
theorem goal102998 : E128.L81Chart.Goal 102998 (E128.L97.target 102998) := by
  rw [same102998]
  exact E128.L83Chart.K102998.completed
theorem goal103864 : E128.L81Chart.Goal 103864 (E128.L97.target 103864) := by
  rw [same103864]
  exact E128.L83Chart.K103864.completed
theorem goal103928 : E128.L81Chart.Goal 103928 (E128.L97.target 103928) := by
  rw [same103928]
  exact E128.L83Chart.K103928.completed

def keys09 : List ℕ := [101736, 101740, 101744, 101752, 101880, 102998, 103864, 103928]
theorem keys09_ok : Holds keys09 :=
  (holds_cons goal101736 (holds_cons goal101740 (holds_cons goal101744 (holds_cons goal101752 (holds_cons goal101880 (holds_cons goal102998 (holds_cons goal103864 (holds_cons goal103928 holds_nil))))))))

#print axioms same101736
#print axioms same101740
#print axioms same101744
#print axioms same101752
#print axioms same101880
#print axioms same102998
#print axioms same103864
#print axioms same103928
#print axioms keys09_ok
end
end E128.L91
