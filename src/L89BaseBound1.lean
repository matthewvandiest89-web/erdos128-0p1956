import L89BaseSource1
import L69BaseWord1x0
import L69BaseWord1x1

namespace E128.L56Base.G1
open E128.L46Base E128.L52Base
open E128.L35 (Lookup)
open E128.L38Base (IntFamily decode)
open E128.L46Odd (admissible row7 entry7)
open E128.L41Base.Pack (readRow)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

def read (i j : ℕ) := readRow 110 (words0.getD i 0) j + (readRow 110 (words1.getD i 0) j)
def gram := gramReader idx read

theorem coverage : (flags 1).all (checkTest tests 110 idx) = true := by decide +kernel
theorem nodup : support.Nodup := by decide +kernel
theorem covered : tests.all valid = true := by decide +kernel
private theorem bound0 : admissible part0 = true := by decide +kernel
private theorem bound1 : admissible part1 = true := by decide +kernel
theorem bounded : [part0,part1].all admissible = true := by
  simp only [List.all_cons,List.all_nil,bound0,bound1,Bool.and_self]

#print axioms bounded
end
end E128.L56Base.G1
