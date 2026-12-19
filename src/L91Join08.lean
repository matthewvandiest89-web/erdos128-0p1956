import L91JoinBase
import L83Chart39416
import L83Chart40440
import L83Chart101598
import L83Chart101600
import L83Chart101602
import L83Chart101606
import L83Chart101612
import L83Chart101688

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 08. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same39416 : E128.L97.target 39416 = E128.L83Chart.K39416.target := by
  decide +kernel
theorem same40440 : E128.L97.target 40440 = E128.L83Chart.K40440.target := by
  decide +kernel
theorem same101598 : E128.L97.target 101598 = E128.L83Chart.K101598.target := by
  decide +kernel
theorem same101600 : E128.L97.target 101600 = E128.L83Chart.K101600.target := by
  decide +kernel
theorem same101602 : E128.L97.target 101602 = E128.L83Chart.K101602.target := by
  decide +kernel
theorem same101606 : E128.L97.target 101606 = E128.L83Chart.K101606.target := by
  decide +kernel
theorem same101612 : E128.L97.target 101612 = E128.L83Chart.K101612.target := by
  decide +kernel
theorem same101688 : E128.L97.target 101688 = E128.L83Chart.K101688.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K39416.target E128.L83Chart.K40440.target E128.L83Chart.K101598.target E128.L83Chart.K101600.target E128.L83Chart.K101602.target E128.L83Chart.K101606.target E128.L83Chart.K101612.target E128.L83Chart.K101688.target

theorem goal39416 : E128.L81Chart.Goal 39416 (E128.L97.target 39416) := by
  rw [same39416]
  exact E128.L83Chart.K39416.completed
theorem goal40440 : E128.L81Chart.Goal 40440 (E128.L97.target 40440) := by
  rw [same40440]
  exact E128.L83Chart.K40440.completed
theorem goal101598 : E128.L81Chart.Goal 101598 (E128.L97.target 101598) := by
  rw [same101598]
  exact E128.L83Chart.K101598.completed
theorem goal101600 : E128.L81Chart.Goal 101600 (E128.L97.target 101600) := by
  rw [same101600]
  exact E128.L83Chart.K101600.completed
theorem goal101602 : E128.L81Chart.Goal 101602 (E128.L97.target 101602) := by
  rw [same101602]
  exact E128.L83Chart.K101602.completed
theorem goal101606 : E128.L81Chart.Goal 101606 (E128.L97.target 101606) := by
  rw [same101606]
  exact E128.L83Chart.K101606.completed
theorem goal101612 : E128.L81Chart.Goal 101612 (E128.L97.target 101612) := by
  rw [same101612]
  exact E128.L83Chart.K101612.completed
theorem goal101688 : E128.L81Chart.Goal 101688 (E128.L97.target 101688) := by
  rw [same101688]
  exact E128.L83Chart.K101688.completed

def keys08 : List ℕ := [39416, 40440, 101598, 101600, 101602, 101606, 101612, 101688]
theorem keys08_ok : Holds keys08 :=
  (holds_cons goal39416 (holds_cons goal40440 (holds_cons goal101598 (holds_cons goal101600 (holds_cons goal101602 (holds_cons goal101606 (holds_cons goal101612 (holds_cons goal101688 holds_nil))))))))

#print axioms same39416
#print axioms same40440
#print axioms same101598
#print axioms same101600
#print axioms same101602
#print axioms same101606
#print axioms same101612
#print axioms same101688
#print axioms keys08_ok
end
end E128.L91
