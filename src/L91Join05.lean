import L91JoinBase
import L83Chart34225
import L83Chart34227
import L83Chart35038
import L83Chart35040
import L83Chart35042
import L83Chart35046
import L83Chart35052
import L83Chart35128

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 05. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same34225 : E128.L97.target 34225 = E128.L83Chart.K34225.target := by
  decide +kernel
theorem same34227 : E128.L97.target 34227 = E128.L83Chart.K34227.target := by
  decide +kernel
theorem same35038 : E128.L97.target 35038 = E128.L83Chart.K35038.target := by
  decide +kernel
theorem same35040 : E128.L97.target 35040 = E128.L83Chart.K35040.target := by
  decide +kernel
theorem same35042 : E128.L97.target 35042 = E128.L83Chart.K35042.target := by
  decide +kernel
theorem same35046 : E128.L97.target 35046 = E128.L83Chart.K35046.target := by
  decide +kernel
theorem same35052 : E128.L97.target 35052 = E128.L83Chart.K35052.target := by
  decide +kernel
theorem same35128 : E128.L97.target 35128 = E128.L83Chart.K35128.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K34225.target E128.L83Chart.K34227.target E128.L83Chart.K35038.target E128.L83Chart.K35040.target E128.L83Chart.K35042.target E128.L83Chart.K35046.target E128.L83Chart.K35052.target E128.L83Chart.K35128.target

theorem goal34225 : E128.L81Chart.Goal 34225 (E128.L97.target 34225) := by
  rw [same34225]
  exact E128.L83Chart.K34225.completed
theorem goal34227 : E128.L81Chart.Goal 34227 (E128.L97.target 34227) := by
  rw [same34227]
  exact E128.L83Chart.K34227.completed
theorem goal35038 : E128.L81Chart.Goal 35038 (E128.L97.target 35038) := by
  rw [same35038]
  exact E128.L83Chart.K35038.completed
theorem goal35040 : E128.L81Chart.Goal 35040 (E128.L97.target 35040) := by
  rw [same35040]
  exact E128.L83Chart.K35040.completed
theorem goal35042 : E128.L81Chart.Goal 35042 (E128.L97.target 35042) := by
  rw [same35042]
  exact E128.L83Chart.K35042.completed
theorem goal35046 : E128.L81Chart.Goal 35046 (E128.L97.target 35046) := by
  rw [same35046]
  exact E128.L83Chart.K35046.completed
theorem goal35052 : E128.L81Chart.Goal 35052 (E128.L97.target 35052) := by
  rw [same35052]
  exact E128.L83Chart.K35052.completed
theorem goal35128 : E128.L81Chart.Goal 35128 (E128.L97.target 35128) := by
  rw [same35128]
  exact E128.L83Chart.K35128.completed

def keys05 : List ℕ := [34225, 34227, 35038, 35040, 35042, 35046, 35052, 35128]
theorem keys05_ok : Holds keys05 :=
  (holds_cons goal34225 (holds_cons goal34227 (holds_cons goal35038 (holds_cons goal35040 (holds_cons goal35042 (holds_cons goal35046 (holds_cons goal35052 (holds_cons goal35128 holds_nil))))))))

#print axioms same34225
#print axioms same34227
#print axioms same35038
#print axioms same35040
#print axioms same35042
#print axioms same35046
#print axioms same35052
#print axioms same35128
#print axioms keys05_ok
end
end E128.L91
