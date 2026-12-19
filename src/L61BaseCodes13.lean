import L56BaseGram13
import L52BaseChunks
import L35Lookup

namespace E128.L52Base.K13
open E128.L46Base E128.L35 E128.L56Base
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

def indices : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 0 .leaf) 1 1 (.fork .leaf 2 2 .leaf)) 3 3 (.fork (.fork .leaf 4 4 .leaf) 5 5 (.fork .leaf 8 6 .leaf))) 9 7 (.fork (.fork (.fork .leaf 10 8 .leaf) 11 9 (.fork .leaf 16 10 .leaf)) 17 11 (.fork (.fork .leaf 20 12 .leaf) 21 13 .leaf))) 24 14 (.fork (.fork (.fork (.fork .leaf 25 15 .leaf) 34 16 (.fork .leaf 36 17 .leaf)) 37 18 (.fork (.fork .leaf 40 19 .leaf) 41 20 .leaf)) 42 21 (.fork (.fork (.fork .leaf 48 22 .leaf) 49 23 (.fork .leaf 52 24 .leaf)) 53 25 (.fork (.fork .leaf 56 26 .leaf) 57 27 .leaf)))) 68 28 (.fork (.fork (.fork (.fork (.fork .leaf 72 29 .leaf) 73 30 (.fork .leaf 74 31 .leaf)) 75 32 (.fork (.fork .leaf 80 33 .leaf) 81 34 (.fork .leaf 84 35 .leaf))) 88 36 (.fork (.fork (.fork .leaf 89 37 .leaf) 136 38 (.fork .leaf 138 39 .leaf)) 144 40 (.fork (.fork .leaf 145 41 .leaf) 148 42 .leaf))) 149 43 (.fork (.fork (.fork (.fork .leaf 152 44 .leaf) 170 45 (.fork .leaf 176 46 .leaf)) 177 47 (.fork (.fork .leaf 180 48 .leaf) 181 49 .leaf)) 184 50 (.fork (.fork (.fork .leaf 272 51 .leaf) 276 52 (.fork .leaf 280 53 .leaf)) 340 54 (.fork (.fork .leaf 344 55 .leaf) 408 56 .leaf)))))
def idx (p : Test) := indices.get (rank4 p)
def z : KeyMatrix := gramReader idx G13.read
theorem index_eq : (flags 13).all (fun f => decide (inside (unpack4 f) ≠ 0 →
    idx (unpack4 f) = G13.idx (unpack4 f))) = true := by decide +kernel

attribute [local irreducible] G13.read kernel4
theorem actual : ExactAt 13 z := by
  intro p q hp hq
  rw [z,gramReader,fast_index index_eq hp,fast_index index_eq hq]
  exact G13.exact_key p q hp hq

#print axioms actual
end
end E128.L52Base.K13
