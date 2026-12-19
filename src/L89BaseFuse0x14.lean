import L89BaseSource0
import L67BaseWord0x0
import L67BaseWord0x1
import L67BaseWord0x2

namespace E128.L56Base.G0
open E128.L46Base E128.L52Base
open E128.L35 (Lookup)
open E128.L38Base (IntFamily decode)
open E128.L46Odd (admissible row7 entry7)
open E128.L41Base.Pack (readRow)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem fusedSlice14 : List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (fuse4 0 indices.get tests source)))))))))))))) = List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 ([part0,part1,part2].flatten)))))))))))))) := by decide +kernel

#print axioms fusedSlice14
end
end E128.L56Base.G0
