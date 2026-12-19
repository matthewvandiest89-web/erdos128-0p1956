import L89BaseDecode1x0
import L89BaseDecode1x1
import L89BaseDecode1x2
import L89BaseDecode1x3
import L89BaseDecode1x4
import L89BaseDecode1x5
import L89BaseFuse1x0
import L89BaseFuse1x1
import L89BaseFuse1x2
import L89BaseFuse1x3
import L89BaseFuse1x4
import L89BaseFuse1x5
import L89BaseBound1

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

theorem decoded : rows4 squares4 1 = decode support indices.get F4 V4 source :=
  (E128.L66Base.split_list (n := 20) decodedSlice0 (E128.L66Base.split_list (n := 20) decodedSlice1 (E128.L66Base.split_list (n := 20) decodedSlice2 (E128.L66Base.split_list (n := 20) decodedSlice3 (E128.L66Base.split_list (n := 20) decodedSlice4 decodedSlice5)))))

theorem fused : fuse4 1 indices.get tests source = [part0,part1].flatten :=
  (E128.L66Base.split_list (n := 20) fusedSlice0 (E128.L66Base.split_list (n := 20) fusedSlice1 (E128.L66Base.split_list (n := 20) fusedSlice2 (E128.L66Base.split_list (n := 20) fusedSlice3 (E128.L66Base.split_list (n := 20) fusedSlice4 fusedSlice5)))))

attribute [local irreducible] support indices tests source squares4 kernel4 part0 words0 part1 words1
theorem seen (p : Test) (hp : p ∈ tests) :
    flag 1 p ∈ support ∧ flag 1 (rev p) ∈ support := by
  have ht := List.all_eq_true.mp covered p hp
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using ht

theorem read_eq (i j : ℕ) (hi : i < 110) (_hj : j < 110) :
    read i j = entry7 110 i j [part0,part1] := by
  have hc0 : words0.getD i 0 = row7 110 i part0 :=
    of_decide_eq_true (List.all_eq_true.mp packed0 i (List.mem_range.mpr hi))
  have hc1 : words1.getD i 0 = row7 110 i part1 :=
    of_decide_eq_true (List.all_eq_true.mp packed1 i (List.mem_range.mpr hi))
  simp only [read,hc0,hc1,entry7,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem actual : GramAt 1 gram :=
  gram_batches tests idx support indices.get source [part0,part1] read
    coverage nodup seen decoded fused bounded read_eq

#print axioms actual
end
end E128.L56Base.G1
