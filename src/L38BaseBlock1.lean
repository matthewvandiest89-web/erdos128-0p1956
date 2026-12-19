import L38BaseFastMetric
namespace E128.L38Project
open E128.L38Join E128.L36Base E128.L38Base E128.L30
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option linter.style.longLine false
theorem row10 : r10.all fastOK = true := by decide +kernel
theorem row11 : r11.all fastOK = true := by decide +kernel
theorem row12 : r12.all fastOK = true := by decide +kernel
theorem row13 : r13.all fastOK = true := by decide +kernel
theorem row14 : r14.all fastOK = true := by decide +kernel
theorem row15 : r15.all fastOK = true := by decide +kernel
theorem row16 : r16.all fastOK = true := by decide +kernel
theorem row17 : r17.all fastOK = true := by decide +kernel
theorem row18 : r18.all fastOK = true := by decide +kernel
theorem row19 : r19.all fastOK = true := by decide +kernel
#print axioms row19
end E128.L38Project
