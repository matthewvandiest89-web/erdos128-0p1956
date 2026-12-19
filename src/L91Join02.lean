import L91JoinBase
import L83Chart3298
import L83Chart3302
import L83Chart3308
import L83Chart3440
import L83Chart3448
import L83Chart3576
import L83Chart7672
import L83Chart33868

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 02. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same3298 : E128.L97.target 3298 = E128.L83Chart.K3298.target := by
  decide +kernel
theorem same3302 : E128.L97.target 3302 = E128.L83Chart.K3302.target := by
  decide +kernel
theorem same3308 : E128.L97.target 3308 = E128.L83Chart.K3308.target := by
  decide +kernel
theorem same3440 : E128.L97.target 3440 = E128.L83Chart.K3440.target := by
  decide +kernel
theorem same3448 : E128.L97.target 3448 = E128.L83Chart.K3448.target := by
  decide +kernel
theorem same3576 : E128.L97.target 3576 = E128.L83Chart.K3576.target := by
  decide +kernel
theorem same7672 : E128.L97.target 7672 = E128.L83Chart.K7672.target := by
  decide +kernel
theorem same33868 : E128.L97.target 33868 = E128.L83Chart.K33868.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K3298.target E128.L83Chart.K3302.target E128.L83Chart.K3308.target E128.L83Chart.K3440.target E128.L83Chart.K3448.target E128.L83Chart.K3576.target E128.L83Chart.K7672.target E128.L83Chart.K33868.target

theorem goal3298 : E128.L81Chart.Goal 3298 (E128.L97.target 3298) := by
  rw [same3298]
  exact E128.L83Chart.K3298.completed
theorem goal3302 : E128.L81Chart.Goal 3302 (E128.L97.target 3302) := by
  rw [same3302]
  exact E128.L83Chart.K3302.completed
theorem goal3308 : E128.L81Chart.Goal 3308 (E128.L97.target 3308) := by
  rw [same3308]
  exact E128.L83Chart.K3308.completed
theorem goal3440 : E128.L81Chart.Goal 3440 (E128.L97.target 3440) := by
  rw [same3440]
  exact E128.L83Chart.K3440.completed
theorem goal3448 : E128.L81Chart.Goal 3448 (E128.L97.target 3448) := by
  rw [same3448]
  exact E128.L83Chart.K3448.completed
theorem goal3576 : E128.L81Chart.Goal 3576 (E128.L97.target 3576) := by
  rw [same3576]
  exact E128.L83Chart.K3576.completed
theorem goal7672 : E128.L81Chart.Goal 7672 (E128.L97.target 7672) := by
  rw [same7672]
  exact E128.L83Chart.K7672.completed
theorem goal33868 : E128.L81Chart.Goal 33868 (E128.L97.target 33868) := by
  rw [same33868]
  exact E128.L83Chart.K33868.completed

def keys02 : List ℕ := [3298, 3302, 3308, 3440, 3448, 3576, 7672, 33868]
theorem keys02_ok : Holds keys02 :=
  (holds_cons goal3298 (holds_cons goal3302 (holds_cons goal3308 (holds_cons goal3440 (holds_cons goal3448 (holds_cons goal3576 (holds_cons goal7672 (holds_cons goal33868 holds_nil))))))))

#print axioms same3298
#print axioms same3302
#print axioms same3308
#print axioms same3440
#print axioms same3448
#print axioms same3576
#print axioms same7672
#print axioms same33868
#print axioms keys02_ok
end
end E128.L91
