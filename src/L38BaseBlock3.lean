import L38BaseFastMetric
namespace E128.L38Project
open E128.L38Join E128.L36Base E128.L38Base E128.L30
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option linter.style.longLine false
theorem row30 : r30.all fastOK = true := by decide +kernel
theorem row31 : r31.all fastOK = true := by decide +kernel
theorem row32 : r32.all fastOK = true := by decide +kernel
theorem row33 : r33.all fastOK = true := by decide +kernel
theorem row34 : r34.all fastOK = true := by decide +kernel
theorem row35 : r35.all fastOK = true := by decide +kernel
theorem row36 : r36.all fastOK = true := by decide +kernel
theorem row37 : r37.all fastOK = true := by decide +kernel
theorem row38 : r38.all fastOK = true := by decide +kernel
theorem row39 : r39.all fastOK = true := by decide +kernel
theorem row40 : r40.all fastOK = true := by decide +kernel
#print axioms row40
end E128.L38Project
