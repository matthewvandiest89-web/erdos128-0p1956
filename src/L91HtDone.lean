import L91JoinAll
import L91Pass

/- Bundle 91 (ours). The seven-root hypothesis ht of two_checks, without hypotheses. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

theorem ht :
    ∀ x ∈ E128.L30.table, x.a ≠ 0 → (x.a : ℚ) * E128.L38Final.mass x.mask ≤
      50000000 * E128.L38Final.sevenSum x.mask :=
  ht_of_pass (E128.L81Chart.pass pass_lifted)

#print axioms ht
end
end E128.L91
