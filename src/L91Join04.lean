import L91JoinBase
import L83Chart33955
import L83Chart33956
import L83Chart33957
import L83Chart33964
import L83Chart33965
import L83Chart34014
import L83Chart34028
import L83Chart34224

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 04. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same33955 : E128.L97.target 33955 = E128.L83Chart.K33955.target := by
  decide +kernel
theorem same33956 : E128.L97.target 33956 = E128.L83Chart.K33956.target := by
  decide +kernel
theorem same33957 : E128.L97.target 33957 = E128.L83Chart.K33957.target := by
  decide +kernel
theorem same33964 : E128.L97.target 33964 = E128.L83Chart.K33964.target := by
  decide +kernel
theorem same33965 : E128.L97.target 33965 = E128.L83Chart.K33965.target := by
  decide +kernel
theorem same34014 : E128.L97.target 34014 = E128.L83Chart.K34014.target := by
  decide +kernel
theorem same34028 : E128.L97.target 34028 = E128.L83Chart.K34028.target := by
  decide +kernel
theorem same34224 : E128.L97.target 34224 = E128.L83Chart.K34224.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K33955.target E128.L83Chart.K33956.target E128.L83Chart.K33957.target E128.L83Chart.K33964.target E128.L83Chart.K33965.target E128.L83Chart.K34014.target E128.L83Chart.K34028.target E128.L83Chart.K34224.target

theorem goal33955 : E128.L81Chart.Goal 33955 (E128.L97.target 33955) := by
  rw [same33955]
  exact E128.L83Chart.K33955.completed
theorem goal33956 : E128.L81Chart.Goal 33956 (E128.L97.target 33956) := by
  rw [same33956]
  exact E128.L83Chart.K33956.completed
theorem goal33957 : E128.L81Chart.Goal 33957 (E128.L97.target 33957) := by
  rw [same33957]
  exact E128.L83Chart.K33957.completed
theorem goal33964 : E128.L81Chart.Goal 33964 (E128.L97.target 33964) := by
  rw [same33964]
  exact E128.L83Chart.K33964.completed
theorem goal33965 : E128.L81Chart.Goal 33965 (E128.L97.target 33965) := by
  rw [same33965]
  exact E128.L83Chart.K33965.completed
theorem goal34014 : E128.L81Chart.Goal 34014 (E128.L97.target 34014) := by
  rw [same34014]
  exact E128.L83Chart.K34014.completed
theorem goal34028 : E128.L81Chart.Goal 34028 (E128.L97.target 34028) := by
  rw [same34028]
  exact E128.L83Chart.K34028.completed
theorem goal34224 : E128.L81Chart.Goal 34224 (E128.L97.target 34224) := by
  rw [same34224]
  exact E128.L83Chart.K34224.completed

def keys04 : List ℕ := [33955, 33956, 33957, 33964, 33965, 34014, 34028, 34224]
theorem keys04_ok : Holds keys04 :=
  (holds_cons goal33955 (holds_cons goal33956 (holds_cons goal33957 (holds_cons goal33964 (holds_cons goal33965 (holds_cons goal34014 (holds_cons goal34028 (holds_cons goal34224 holds_nil))))))))

#print axioms same33955
#print axioms same33956
#print axioms same33957
#print axioms same33964
#print axioms same33965
#print axioms same34014
#print axioms same34028
#print axioms same34224
#print axioms keys04_ok
end
end E128.L91
