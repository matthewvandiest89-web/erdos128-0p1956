import L91JoinBase
import L83Chart94
import L83Chart222
import L83Chart236
import L83Chart1099
import L83Chart1101
import L83Chart1109
import L83Chart1110
import L83Chart1118

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 00. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same94 : E128.L97.target 94 = E128.L83Chart.K94.target := by
  decide +kernel
theorem same222 : E128.L97.target 222 = E128.L83Chart.K222.target := by
  decide +kernel
theorem same236 : E128.L97.target 236 = E128.L83Chart.K236.target := by
  decide +kernel
theorem same1099 : E128.L97.target 1099 = E128.L83Chart.K1099.target := by
  decide +kernel
theorem same1101 : E128.L97.target 1101 = E128.L83Chart.K1101.target := by
  decide +kernel
theorem same1109 : E128.L97.target 1109 = E128.L83Chart.K1109.target := by
  decide +kernel
theorem same1110 : E128.L97.target 1110 = E128.L83Chart.K1110.target := by
  decide +kernel
theorem same1118 : E128.L97.target 1118 = E128.L83Chart.K1118.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K94.target E128.L83Chart.K222.target E128.L83Chart.K236.target E128.L83Chart.K1099.target E128.L83Chart.K1101.target E128.L83Chart.K1109.target E128.L83Chart.K1110.target E128.L83Chart.K1118.target

theorem goal94 : E128.L81Chart.Goal 94 (E128.L97.target 94) := by
  rw [same94]
  exact E128.L83Chart.K94.completed
theorem goal222 : E128.L81Chart.Goal 222 (E128.L97.target 222) := by
  rw [same222]
  exact E128.L83Chart.K222.completed
theorem goal236 : E128.L81Chart.Goal 236 (E128.L97.target 236) := by
  rw [same236]
  exact E128.L83Chart.K236.completed
theorem goal1099 : E128.L81Chart.Goal 1099 (E128.L97.target 1099) := by
  rw [same1099]
  exact E128.L83Chart.K1099.completed
theorem goal1101 : E128.L81Chart.Goal 1101 (E128.L97.target 1101) := by
  rw [same1101]
  exact E128.L83Chart.K1101.completed
theorem goal1109 : E128.L81Chart.Goal 1109 (E128.L97.target 1109) := by
  rw [same1109]
  exact E128.L83Chart.K1109.completed
theorem goal1110 : E128.L81Chart.Goal 1110 (E128.L97.target 1110) := by
  rw [same1110]
  exact E128.L83Chart.K1110.completed
theorem goal1118 : E128.L81Chart.Goal 1118 (E128.L97.target 1118) := by
  rw [same1118]
  exact E128.L83Chart.K1118.completed

def keys00 : List ℕ := [94, 222, 236, 1099, 1101, 1109, 1110, 1118]
theorem keys00_ok : Holds keys00 :=
  (holds_cons goal94 (holds_cons goal222 (holds_cons goal236 (holds_cons goal1099 (holds_cons goal1101 (holds_cons goal1109 (holds_cons goal1110 (holds_cons goal1118 holds_nil))))))))

#print axioms same94
#print axioms same222
#print axioms same236
#print axioms same1099
#print axioms same1101
#print axioms same1109
#print axioms same1110
#print axioms same1118
#print axioms keys00_ok
end
end E128.L91
