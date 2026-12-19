import L56BaseGram12
import L52BaseChunks
import L35Lookup

namespace E128.L52Base.K12
open E128.L46Base E128.L35 E128.L56Base
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

def indices : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 0 .leaf) 1 1 .leaf) 2 2 (.fork .leaf 3 3 .leaf)) 4 4 (.fork (.fork .leaf 5 5 .leaf) 6 6 (.fork .leaf 7 7 .leaf))) 8 8 (.fork (.fork (.fork (.fork .leaf 9 9 .leaf) 10 10 .leaf) 11 11 (.fork .leaf 16 12 .leaf)) 17 13 (.fork (.fork .leaf 20 14 .leaf) 21 15 (.fork .leaf 24 16 .leaf)))) 25 17 (.fork (.fork (.fork (.fork (.fork .leaf 34 18 .leaf) 36 19 .leaf) 37 20 (.fork .leaf 38 21 .leaf)) 40 22 (.fork (.fork .leaf 41 23 .leaf) 42 24 (.fork .leaf 48 25 .leaf))) 49 26 (.fork (.fork (.fork (.fork .leaf 52 27 .leaf) 53 28 .leaf) 56 29 (.fork .leaf 57 30 .leaf)) 68 31 (.fork (.fork .leaf 70 32 .leaf) 72 33 (.fork .leaf 73 34 .leaf))))) 74 35 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 75 36 .leaf) 80 37 .leaf) 81 38 (.fork .leaf 84 39 .leaf)) 88 40 (.fork (.fork .leaf 89 41 .leaf) 102 42 (.fork .leaf 104 43 .leaf))) 105 44 (.fork (.fork (.fork (.fork .leaf 106 45 .leaf) 112 46 .leaf) 113 47 (.fork .leaf 116 48 .leaf)) 120 49 (.fork (.fork .leaf 121 50 .leaf) 136 51 (.fork .leaf 138 52 .leaf)))) 144 53 (.fork (.fork (.fork (.fork (.fork .leaf 145 54 .leaf) 148 55 .leaf) 149 56 (.fork .leaf 152 57 .leaf)) 170 58 (.fork (.fork .leaf 176 59 .leaf) 177 60 (.fork .leaf 180 61 .leaf))) 181 62 (.fork (.fork (.fork .leaf 184 63 .leaf) 272 64 (.fork .leaf 276 65 .leaf)) 280 66 (.fork (.fork .leaf 340 67 .leaf) 344 68 (.fork .leaf 408 69 .leaf))))))
def idx (p : Test) := indices.get (rank4 p)
def z : KeyMatrix := gramReader idx G12.read
theorem index_eq : (flags 12).all (fun f => decide (inside (unpack4 f) ≠ 0 →
    idx (unpack4 f) = G12.idx (unpack4 f))) = true := by decide +kernel

attribute [local irreducible] G12.read kernel4
theorem actual : ExactAt 12 z := by
  intro p q hp hq
  rw [z,gramReader,fast_index index_eq hp,fast_index index_eq hq]
  exact G12.exact_key p q hp hq

#print axioms actual
end
end E128.L52Base.K12
