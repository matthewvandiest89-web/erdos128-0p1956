import L38Witness
namespace E128.L38Five
open E128.L33Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

theorem root75 : active 75 = true := active_of_test 75 239 (by decide +kernel)
theorem root76 : active 76 = true := active_of_test 76 196 (by decide +kernel)
theorem root77 : active 77 = true := active_of_test 77 234 (by decide +kernel)
theorem root86 : active 86 = true := active_of_test 86 330 (by decide +kernel)
theorem root94 : active 94 = true := active_of_test 94 429 (by decide +kernel)
theorem root222 : active 222 = true := active_of_test 222 370 (by decide +kernel)
theorem root236 : active 236 = true := active_of_test 236 461 (by decide +kernel)

#print axioms root236
end
end E128.L38Five
