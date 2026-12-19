import L91Join00
import L91Join01
import L91Join02
import L91Join03
import L91Join04
import L91Join05
import L91Join06
import L91Join07
import L91Join08
import L91Join09
import L91Join10
import L91Join11

/- Bundle 91 (ours). All 90 pending Goals, and ht from the 104-bit pass inequalities alone
   (E128.L81Chart.remaining with u := E128.L97.target, L97.goals and L97.attached). -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem all_pending :
    ∀ k ∈ E128.L81Chart.pending, E128.L81Chart.Goal k (E128.L97.target k) := by
  have he : E128.L81Chart.pending = (keys00 ++ (keys01 ++ (keys02 ++ (keys03 ++ (keys04 ++ (keys05 ++ (keys06 ++ (keys07 ++ (keys08 ++ (keys09 ++ (keys10 ++ keys11))))))))))) := by decide +kernel
  rw [he]
  exact (holds_append keys00_ok (holds_append keys01_ok (holds_append keys02_ok (holds_append keys03_ok (holds_append keys04_ok (holds_append keys05_ok (holds_append keys06_ok (holds_append keys07_ok (holds_append keys08_ok (holds_append keys09_ok (holds_append keys10_ok keys11_ok)))))))))))

theorem ht_of_pass
    (pass : ∀ x ∈ E128.L30.table, x.a ≠ 0 → x.a * E128.L38Final.mass x.mask * (E128.L78Top.scale : ℤ) ≤
      50000000 * E128.L81Chart.read104 E128.L81Chart.word (E128.L46Odd.slot9 x.mask)) :
    ∀ x ∈ E128.L30.table, x.a ≠ 0 → (x.a : ℚ) * E128.L38Final.mass x.mask ≤
      50000000 * E128.L38Final.sevenSum x.mask :=
  E128.L81Chart.remaining E128.L97.target (E128.L97.goals all_pending) E128.L97.attached pass

#print axioms all_pending
#print axioms ht_of_pass
end
end E128.L91
