import L91JoinBase
import L83Chart33869
import L83Chart33876
import L83Chart33877
import L83Chart33878
import L83Chart33886
import L83Chart33942
import L83Chart33950
import L83Chart33953

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 03. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same33869 : E128.L97.target 33869 = E128.L83Chart.K33869.target := by
  decide +kernel
theorem same33876 : E128.L97.target 33876 = E128.L83Chart.K33876.target := by
  decide +kernel
theorem same33877 : E128.L97.target 33877 = E128.L83Chart.K33877.target := by
  decide +kernel
theorem same33878 : E128.L97.target 33878 = E128.L83Chart.K33878.target := by
  decide +kernel
theorem same33886 : E128.L97.target 33886 = E128.L83Chart.K33886.target := by
  decide +kernel
theorem same33942 : E128.L97.target 33942 = E128.L83Chart.K33942.target := by
  decide +kernel
theorem same33950 : E128.L97.target 33950 = E128.L83Chart.K33950.target := by
  decide +kernel
theorem same33953 : E128.L97.target 33953 = E128.L83Chart.K33953.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K33869.target E128.L83Chart.K33876.target E128.L83Chart.K33877.target E128.L83Chart.K33878.target E128.L83Chart.K33886.target E128.L83Chart.K33942.target E128.L83Chart.K33950.target E128.L83Chart.K33953.target

theorem goal33869 : E128.L81Chart.Goal 33869 (E128.L97.target 33869) := by
  rw [same33869]
  exact E128.L83Chart.K33869.completed
theorem goal33876 : E128.L81Chart.Goal 33876 (E128.L97.target 33876) := by
  rw [same33876]
  exact E128.L83Chart.K33876.completed
theorem goal33877 : E128.L81Chart.Goal 33877 (E128.L97.target 33877) := by
  rw [same33877]
  exact E128.L83Chart.K33877.completed
theorem goal33878 : E128.L81Chart.Goal 33878 (E128.L97.target 33878) := by
  rw [same33878]
  exact E128.L83Chart.K33878.completed
theorem goal33886 : E128.L81Chart.Goal 33886 (E128.L97.target 33886) := by
  rw [same33886]
  exact E128.L83Chart.K33886.completed
theorem goal33942 : E128.L81Chart.Goal 33942 (E128.L97.target 33942) := by
  rw [same33942]
  exact E128.L83Chart.K33942.completed
theorem goal33950 : E128.L81Chart.Goal 33950 (E128.L97.target 33950) := by
  rw [same33950]
  exact E128.L83Chart.K33950.completed
theorem goal33953 : E128.L81Chart.Goal 33953 (E128.L97.target 33953) := by
  rw [same33953]
  exact E128.L83Chart.K33953.completed

def keys03 : List ℕ := [33869, 33876, 33877, 33878, 33886, 33942, 33950, 33953]
theorem keys03_ok : Holds keys03 :=
  (holds_cons goal33869 (holds_cons goal33876 (holds_cons goal33877 (holds_cons goal33878 (holds_cons goal33886 (holds_cons goal33942 (holds_cons goal33950 (holds_cons goal33953 holds_nil))))))))

#print axioms same33869
#print axioms same33876
#print axioms same33877
#print axioms same33878
#print axioms same33886
#print axioms same33942
#print axioms same33950
#print axioms same33953
#print axioms keys03_ok
end
end E128.L91
