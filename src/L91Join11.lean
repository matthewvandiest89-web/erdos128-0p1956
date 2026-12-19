import L91JoinBase
import L83Chart237168
import L98Join

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 11. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same237168 : E128.L97.target 237168 = E128.L83Chart.K237168.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K237168.target

theorem goal237168 : E128.L81Chart.Goal 237168 (E128.L97.target 237168) := by
  rw [same237168]
  exact E128.L83Chart.K237168.completed
theorem goal237048 : E128.L81Chart.Goal 237048 (E128.L97.target 237048) :=
  E128.L98.completed237048

def keys11 : List ℕ := [237048, 237168]
theorem keys11_ok : Holds keys11 :=
  (holds_cons goal237048 (holds_cons goal237168 holds_nil))

#print axioms same237168
#print axioms keys11_ok
end
end E128.L91
