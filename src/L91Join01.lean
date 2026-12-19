import L91JoinBase
import L83Chart1182
import L83Chart1187
import L83Chart1196
import L83Chart1197
import L83Chart1246
import L83Chart1260
import L83Chart3294
import L83Chart3296

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 01. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same1182 : E128.L97.target 1182 = E128.L83Chart.K1182.target := by
  decide +kernel
theorem same1187 : E128.L97.target 1187 = E128.L83Chart.K1187.target := by
  decide +kernel
theorem same1196 : E128.L97.target 1196 = E128.L83Chart.K1196.target := by
  decide +kernel
theorem same1197 : E128.L97.target 1197 = E128.L83Chart.K1197.target := by
  decide +kernel
theorem same1246 : E128.L97.target 1246 = E128.L83Chart.K1246.target := by
  decide +kernel
theorem same1260 : E128.L97.target 1260 = E128.L83Chart.K1260.target := by
  decide +kernel
theorem same3294 : E128.L97.target 3294 = E128.L83Chart.K3294.target := by
  decide +kernel
theorem same3296 : E128.L97.target 3296 = E128.L83Chart.K3296.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K1182.target E128.L83Chart.K1187.target E128.L83Chart.K1196.target E128.L83Chart.K1197.target E128.L83Chart.K1246.target E128.L83Chart.K1260.target E128.L83Chart.K3294.target E128.L83Chart.K3296.target

theorem goal1182 : E128.L81Chart.Goal 1182 (E128.L97.target 1182) := by
  rw [same1182]
  exact E128.L83Chart.K1182.completed
theorem goal1187 : E128.L81Chart.Goal 1187 (E128.L97.target 1187) := by
  rw [same1187]
  exact E128.L83Chart.K1187.completed
theorem goal1196 : E128.L81Chart.Goal 1196 (E128.L97.target 1196) := by
  rw [same1196]
  exact E128.L83Chart.K1196.completed
theorem goal1197 : E128.L81Chart.Goal 1197 (E128.L97.target 1197) := by
  rw [same1197]
  exact E128.L83Chart.K1197.completed
theorem goal1246 : E128.L81Chart.Goal 1246 (E128.L97.target 1246) := by
  rw [same1246]
  exact E128.L83Chart.K1246.completed
theorem goal1260 : E128.L81Chart.Goal 1260 (E128.L97.target 1260) := by
  rw [same1260]
  exact E128.L83Chart.K1260.completed
theorem goal3294 : E128.L81Chart.Goal 3294 (E128.L97.target 3294) := by
  rw [same3294]
  exact E128.L83Chart.K3294.completed
theorem goal3296 : E128.L81Chart.Goal 3296 (E128.L97.target 3296) := by
  rw [same3296]
  exact E128.L83Chart.K3296.completed

def keys01 : List ℕ := [1182, 1187, 1196, 1197, 1246, 1260, 3294, 3296]
theorem keys01_ok : Holds keys01 :=
  (holds_cons goal1182 (holds_cons goal1187 (holds_cons goal1196 (holds_cons goal1197 (holds_cons goal1246 (holds_cons goal1260 (holds_cons goal3294 (holds_cons goal3296 holds_nil))))))))

#print axioms same1182
#print axioms same1187
#print axioms same1196
#print axioms same1197
#print axioms same1246
#print axioms same1260
#print axioms same3294
#print axioms same3296
#print axioms keys01_ok
end
end E128.L91
