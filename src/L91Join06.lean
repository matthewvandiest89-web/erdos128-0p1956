import L91JoinBase
import L83Chart35184
import L83Chart35185
import L83Chart35192
import L83Chart35320
import L83Chart36062
import L83Chart36064
import L83Chart36066
import L83Chart36068

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 06. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same35184 : E128.L97.target 35184 = E128.L83Chart.K35184.target := by
  decide +kernel
theorem same35185 : E128.L97.target 35185 = E128.L83Chart.K35185.target := by
  decide +kernel
theorem same35192 : E128.L97.target 35192 = E128.L83Chart.K35192.target := by
  decide +kernel
theorem same35320 : E128.L97.target 35320 = E128.L83Chart.K35320.target := by
  decide +kernel
theorem same36062 : E128.L97.target 36062 = E128.L83Chart.K36062.target := by
  decide +kernel
theorem same36064 : E128.L97.target 36064 = E128.L83Chart.K36064.target := by
  decide +kernel
theorem same36066 : E128.L97.target 36066 = E128.L83Chart.K36066.target := by
  decide +kernel
theorem same36068 : E128.L97.target 36068 = E128.L83Chart.K36068.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K35184.target E128.L83Chart.K35185.target E128.L83Chart.K35192.target E128.L83Chart.K35320.target E128.L83Chart.K36062.target E128.L83Chart.K36064.target E128.L83Chart.K36066.target E128.L83Chart.K36068.target

theorem goal35184 : E128.L81Chart.Goal 35184 (E128.L97.target 35184) := by
  rw [same35184]
  exact E128.L83Chart.K35184.completed
theorem goal35185 : E128.L81Chart.Goal 35185 (E128.L97.target 35185) := by
  rw [same35185]
  exact E128.L83Chart.K35185.completed
theorem goal35192 : E128.L81Chart.Goal 35192 (E128.L97.target 35192) := by
  rw [same35192]
  exact E128.L83Chart.K35192.completed
theorem goal35320 : E128.L81Chart.Goal 35320 (E128.L97.target 35320) := by
  rw [same35320]
  exact E128.L83Chart.K35320.completed
theorem goal36062 : E128.L81Chart.Goal 36062 (E128.L97.target 36062) := by
  rw [same36062]
  exact E128.L83Chart.K36062.completed
theorem goal36064 : E128.L81Chart.Goal 36064 (E128.L97.target 36064) := by
  rw [same36064]
  exact E128.L83Chart.K36064.completed
theorem goal36066 : E128.L81Chart.Goal 36066 (E128.L97.target 36066) := by
  rw [same36066]
  exact E128.L83Chart.K36066.completed
theorem goal36068 : E128.L81Chart.Goal 36068 (E128.L97.target 36068) := by
  rw [same36068]
  exact E128.L83Chart.K36068.completed

def keys06 : List ℕ := [35184, 35185, 35192, 35320, 36062, 36064, 36066, 36068]
theorem keys06_ok : Holds keys06 :=
  (holds_cons goal35184 (holds_cons goal35185 (holds_cons goal35192 (holds_cons goal35320 (holds_cons goal36062 (holds_cons goal36064 (holds_cons goal36066 (holds_cons goal36068 holds_nil))))))))

#print axioms same35184
#print axioms same35185
#print axioms same35192
#print axioms same35320
#print axioms same36062
#print axioms same36064
#print axioms same36066
#print axioms same36068
#print axioms keys06_ok
end
end E128.L91
