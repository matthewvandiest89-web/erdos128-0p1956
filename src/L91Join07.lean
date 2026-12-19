import L91JoinBase
import L83Chart36070
import L83Chart36076
import L83Chart36208
import L83Chart36216
import L83Chart36272
import L83Chart36274
import L83Chart36280
import L83Chart36344

/- Bundle 91 (ours). Identify the generated target of each root with E128.L97.target
   (same pattern as Codex's compiled L98Join) and collect the Goals of chunk 07. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same36070 : E128.L97.target 36070 = E128.L83Chart.K36070.target := by
  decide +kernel
theorem same36076 : E128.L97.target 36076 = E128.L83Chart.K36076.target := by
  decide +kernel
theorem same36208 : E128.L97.target 36208 = E128.L83Chart.K36208.target := by
  decide +kernel
theorem same36216 : E128.L97.target 36216 = E128.L83Chart.K36216.target := by
  decide +kernel
theorem same36272 : E128.L97.target 36272 = E128.L83Chart.K36272.target := by
  decide +kernel
theorem same36274 : E128.L97.target 36274 = E128.L83Chart.K36274.target := by
  decide +kernel
theorem same36280 : E128.L97.target 36280 = E128.L83Chart.K36280.target := by
  decide +kernel
theorem same36344 : E128.L97.target 36344 = E128.L83Chart.K36344.target := by
  decide +kernel

attribute [local irreducible] E128.L97.target E128.L83Chart.K36070.target E128.L83Chart.K36076.target E128.L83Chart.K36208.target E128.L83Chart.K36216.target E128.L83Chart.K36272.target E128.L83Chart.K36274.target E128.L83Chart.K36280.target E128.L83Chart.K36344.target

theorem goal36070 : E128.L81Chart.Goal 36070 (E128.L97.target 36070) := by
  rw [same36070]
  exact E128.L83Chart.K36070.completed
theorem goal36076 : E128.L81Chart.Goal 36076 (E128.L97.target 36076) := by
  rw [same36076]
  exact E128.L83Chart.K36076.completed
theorem goal36208 : E128.L81Chart.Goal 36208 (E128.L97.target 36208) := by
  rw [same36208]
  exact E128.L83Chart.K36208.completed
theorem goal36216 : E128.L81Chart.Goal 36216 (E128.L97.target 36216) := by
  rw [same36216]
  exact E128.L83Chart.K36216.completed
theorem goal36272 : E128.L81Chart.Goal 36272 (E128.L97.target 36272) := by
  rw [same36272]
  exact E128.L83Chart.K36272.completed
theorem goal36274 : E128.L81Chart.Goal 36274 (E128.L97.target 36274) := by
  rw [same36274]
  exact E128.L83Chart.K36274.completed
theorem goal36280 : E128.L81Chart.Goal 36280 (E128.L97.target 36280) := by
  rw [same36280]
  exact E128.L83Chart.K36280.completed
theorem goal36344 : E128.L81Chart.Goal 36344 (E128.L97.target 36344) := by
  rw [same36344]
  exact E128.L83Chart.K36344.completed

def keys07 : List ℕ := [36070, 36076, 36208, 36216, 36272, 36274, 36280, 36344]
theorem keys07_ok : Holds keys07 :=
  (holds_cons goal36070 (holds_cons goal36076 (holds_cons goal36208 (holds_cons goal36216 (holds_cons goal36272 (holds_cons goal36274 (holds_cons goal36280 (holds_cons goal36344 holds_nil))))))))

#print axioms same36070
#print axioms same36076
#print axioms same36208
#print axioms same36216
#print axioms same36272
#print axioms same36274
#print axioms same36280
#print axioms same36344
#print axioms keys07_ok
end
end E128.L91
