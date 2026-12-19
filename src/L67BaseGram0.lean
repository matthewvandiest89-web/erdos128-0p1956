import L89BaseDecode0x0
import L89BaseDecode0x1
import L89BaseDecode0x2
import L89BaseDecode0x3
import L89BaseDecode0x4
import L89BaseDecode0x5
import L89BaseDecode0x6
import L89BaseDecode0x7
import L89BaseDecode0x8
import L89BaseDecode0x9
import L89BaseDecode0x10
import L89BaseDecode0x11
import L89BaseDecode0x12
import L89BaseDecode0x13
import L89BaseDecode0x14
import L89BaseFuse0x0
import L89BaseFuse0x1
import L89BaseFuse0x2
import L89BaseFuse0x3
import L89BaseFuse0x4
import L89BaseFuse0x5
import L89BaseFuse0x6
import L89BaseFuse0x7
import L89BaseFuse0x8
import L89BaseFuse0x9
import L89BaseFuse0x10
import L89BaseFuse0x11
import L89BaseFuse0x12
import L89BaseFuse0x13
import L89BaseFuse0x14
import L89BaseBound0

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

theorem decoded : rows4 squares4 0 = decode support indices.get F4 V4 source :=
  (E128.L66Base.split_list (n := 12) decodedSlice0 (E128.L66Base.split_list (n := 12) decodedSlice1 (E128.L66Base.split_list (n := 12) decodedSlice2 (E128.L66Base.split_list (n := 12) decodedSlice3 (E128.L66Base.split_list (n := 12) decodedSlice4 (E128.L66Base.split_list (n := 12) decodedSlice5 (E128.L66Base.split_list (n := 12) decodedSlice6 (E128.L66Base.split_list (n := 12) decodedSlice7 (E128.L66Base.split_list (n := 12) decodedSlice8 (E128.L66Base.split_list (n := 12) decodedSlice9 (E128.L66Base.split_list (n := 12) decodedSlice10 (E128.L66Base.split_list (n := 12) decodedSlice11 (E128.L66Base.split_list (n := 12) decodedSlice12 (E128.L66Base.split_list (n := 12) decodedSlice13 decodedSlice14))))))))))))))

theorem fused : fuse4 0 indices.get tests source = [part0,part1,part2].flatten :=
  (E128.L66Base.split_list (n := 12) fusedSlice0 (E128.L66Base.split_list (n := 12) fusedSlice1 (E128.L66Base.split_list (n := 12) fusedSlice2 (E128.L66Base.split_list (n := 12) fusedSlice3 (E128.L66Base.split_list (n := 12) fusedSlice4 (E128.L66Base.split_list (n := 12) fusedSlice5 (E128.L66Base.split_list (n := 12) fusedSlice6 (E128.L66Base.split_list (n := 12) fusedSlice7 (E128.L66Base.split_list (n := 12) fusedSlice8 (E128.L66Base.split_list (n := 12) fusedSlice9 (E128.L66Base.split_list (n := 12) fusedSlice10 (E128.L66Base.split_list (n := 12) fusedSlice11 (E128.L66Base.split_list (n := 12) fusedSlice12 (E128.L66Base.split_list (n := 12) fusedSlice13 fusedSlice14))))))))))))))

attribute [local irreducible] support indices tests source squares4 kernel4 part0 words0 part1 words1 part2 words2
theorem seen (p : Test) (hp : p ∈ tests) :
    flag 0 p ∈ support ∧ flag 0 (rev p) ∈ support := by
  have ht := List.all_eq_true.mp covered p hp
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using ht

theorem read_eq (i j : ℕ) (hi : i < 177) (_hj : j < 177) :
    read i j = entry7 177 i j [part0,part1,part2] := by
  have hc0 : words0.getD i 0 = row7 177 i part0 :=
    of_decide_eq_true (List.all_eq_true.mp packed0 i (List.mem_range.mpr hi))
  have hc1 : words1.getD i 0 = row7 177 i part1 :=
    of_decide_eq_true (List.all_eq_true.mp packed1 i (List.mem_range.mpr hi))
  have hc2 : words2.getD i 0 = row7 177 i part2 :=
    of_decide_eq_true (List.all_eq_true.mp packed2 i (List.mem_range.mpr hi))
  simp only [read,hc0,hc1,hc2,entry7,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem actual : GramAt 0 gram :=
  gram_batches tests idx support indices.get source [part0,part1,part2] read
    coverage nodup seen decoded fused bounded read_eq

#print axioms actual
end
end E128.L56Base.G0
