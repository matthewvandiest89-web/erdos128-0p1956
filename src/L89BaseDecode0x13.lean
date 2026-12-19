import L89BaseSource0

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

theorem decodedSlice13 : List.take 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (rows4 squares4 0)))))))))))))) = List.take 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (List.drop 12 (decode support indices.get F4 V4 source)))))))))))))) := by decide +kernel

#print axioms decodedSlice13
end
end E128.L56Base.G0
