import L38Witness
namespace E128.L38Five
open E128.L33Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

theorem root0 : active 0 = true := active_of_test 0 353 (by decide +kernel)
theorem root1 : active 1 = true := active_of_test 1 153 (by decide +kernel)
theorem root3 : active 3 = true := active_of_test 3 202 (by decide +kernel)
theorem root11 : active 11 = true := active_of_test 11 246 (by decide +kernel)
theorem root12 : active 12 = true := active_of_test 12 178 (by decide +kernel)
theorem root13 : active 13 = true := active_of_test 13 263 (by decide +kernel)
theorem root30 : active 30 = true := active_of_test 30 398 (by decide +kernel)

#print axioms root30
end
end E128.L38Five
