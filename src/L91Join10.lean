import L91JoinBase
import L83Chart103940
import L83Chart103948
import L83Chart104020
import L83Chart104096
import L83Chart104104
import L83Chart104108
import L83Chart105976
import L83Chart106208

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 10. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same103940 : E128.L97.target 103940 = E128.L83Chart.K103940.target := by
  decide +kernel
theorem same103948 : E128.L97.target 103948 = E128.L83Chart.K103948.target := by
  decide +kernel
theorem same104020 : E128.L97.target 104020 = E128.L83Chart.K104020.target := by
  decide +kernel
theorem same104096 : E128.L97.target 104096 = E128.L83Chart.K104096.target := by
  decide +kernel
theorem same104104 : E128.L97.target 104104 = E128.L83Chart.K104104.target := by
  decide +kernel
theorem same104108 : E128.L97.target 104108 = E128.L83Chart.K104108.target := by
  decide +kernel
theorem same105976 : E128.L97.target 105976 = E128.L83Chart.K105976.target := by
  decide +kernel
theorem same106208 : E128.L97.target 106208 = E128.L83Chart.K106208.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K103940.target E128.L83Chart.K103948.target E128.L83Chart.K104020.target E128.L83Chart.K104096.target E128.L83Chart.K104104.target E128.L83Chart.K104108.target E128.L83Chart.K105976.target E128.L83Chart.K106208.target

theorem goal103940 : E128.L81Chart.Goal 103940 (E128.L97.target 103940) := by
  rw [same103940]
  exact E128.L83Chart.K103940.completed
theorem goal103948 : E128.L81Chart.Goal 103948 (E128.L97.target 103948) := by
  rw [same103948]
  exact E128.L83Chart.K103948.completed
theorem goal104020 : E128.L81Chart.Goal 104020 (E128.L97.target 104020) := by
  rw [same104020]
  exact E128.L83Chart.K104020.completed
theorem goal104096 : E128.L81Chart.Goal 104096 (E128.L97.target 104096) := by
  rw [same104096]
  exact E128.L83Chart.K104096.completed
theorem goal104104 : E128.L81Chart.Goal 104104 (E128.L97.target 104104) := by
  rw [same104104]
  exact E128.L83Chart.K104104.completed
theorem goal104108 : E128.L81Chart.Goal 104108 (E128.L97.target 104108) := by
  rw [same104108]
  exact E128.L83Chart.K104108.completed
theorem goal105976 : E128.L81Chart.Goal 105976 (E128.L97.target 105976) := by
  rw [same105976]
  exact E128.L83Chart.K105976.completed
theorem goal106208 : E128.L81Chart.Goal 106208 (E128.L97.target 106208) := by
  rw [same106208]
  exact E128.L83Chart.K106208.completed

def keys10 : List ℕ := [103940, 103948, 104020, 104096, 104104, 104108, 105976, 106208]
theorem keys10_ok : Holds keys10 :=
  (holds_cons goal103940 (holds_cons goal103948 (holds_cons goal104020 (holds_cons goal104096 (holds_cons goal104104 (holds_cons goal104108 (holds_cons goal105976 (holds_cons goal106208 holds_nil))))))))

#print axioms same103940
#print axioms same103948
#print axioms same104020
#print axioms same104096
#print axioms same104104
#print axioms same104108
#print axioms same105976
#print axioms same106208
#print axioms keys10_ok
end
end E128.L91
