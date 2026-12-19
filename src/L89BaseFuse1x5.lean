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

theorem fusedSlice5 : List.drop 20 (List.drop 20 (List.drop 20 (List.drop 20 (List.drop 20 (fuse4 1 indices.get tests source))))) = List.drop 20 (List.drop 20 (List.drop 20 (List.drop 20 (List.drop 20 ([part0,part1].flatten))))) := by decide +kernel

#print axioms fusedSlice5
end
end E128.L56Base.G1
