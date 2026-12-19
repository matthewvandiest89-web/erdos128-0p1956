import L38BaseFastMetric
namespace E128.L38Project
open E128.L38Join E128.L36Base E128.L38Base E128.L30
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option linter.style.longLine false
theorem row00 : r00.all fastOK = true := by decide +kernel
theorem row01 : r01.all fastOK = true := by decide +kernel
theorem row02 : r02.all fastOK = true := by decide +kernel
theorem row03 : r03.all fastOK = true := by decide +kernel
theorem row04 : r04.all fastOK = true := by decide +kernel
theorem row05 : r05.all fastOK = true := by decide +kernel
theorem row06 : r06.all fastOK = true := by decide +kernel
theorem row07 : r07.all fastOK = true := by decide +kernel
theorem row08 : r08.all fastOK = true := by decide +kernel
theorem row09 : r09.all fastOK = true := by decide +kernel
#print axioms row09
end E128.L38Project
