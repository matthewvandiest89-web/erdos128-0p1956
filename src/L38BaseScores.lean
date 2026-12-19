import L38BaseScorePilot
namespace E128.L38Base
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000
noncomputable section
theorem c1_0 : checkRow scores1 ints1 0 = true := by decide +kernel
theorem c1_1 : checkRow scores1 ints1 1 = true := by decide +kernel
theorem c1_2 : checkRow scores1 ints1 2 = true := by decide +kernel
theorem c1_3 : checkRow scores1 ints1 3 = true := by decide +kernel
theorem c1_4 : checkRow scores1 ints1 4 = true := by decide +kernel
theorem c1_5 : checkRow scores1 ints1 5 = true := by decide +kernel
theorem c1_6 : checkRow scores1 ints1 6 = true := by decide +kernel
theorem c1_7 : checkRow scores1 ints1 7 = true := by decide +kernel
theorem c1_8 : checkRow scores1 ints1 8 = true := by decide +kernel
theorem c1_9 : checkRow scores1 ints1 9 = true := by decide +kernel
theorem c1_10 : checkRow scores1 ints1 10 = true := by decide +kernel
theorem c1_11 : checkRow scores1 ints1 11 = true := by decide +kernel
theorem c1_12 : checkRow scores1 ints1 12 = true := by decide +kernel
theorem c1_13 : checkRow scores1 ints1 13 = true := by decide +kernel
theorem c1_14 : checkRow scores1 ints1 14 = true := by decide +kernel
theorem c1_15 : checkRow scores1 ints1 15 = true := by decide +kernel
theorem c1_16 : checkRow scores1 ints1 16 = true := by decide +kernel
theorem c1_17 : checkRow scores1 ints1 17 = true := by decide +kernel
theorem c1_18 : checkRow scores1 ints1 18 = true := by decide +kernel
theorem c1_19 : checkRow scores1 ints1 19 = true := by decide +kernel
theorem c1_20 : checkRow scores1 ints1 20 = true := by decide +kernel
theorem c1_21 : checkRow scores1 ints1 21 = true := by decide +kernel
theorem c1_22 : checkRow scores1 ints1 22 = true := by decide +kernel
theorem c1_23 : checkRow scores1 ints1 23 = true := by decide +kernel
theorem c1_24 : checkRow scores1 ints1 24 = true := by decide +kernel
theorem c1_25 : checkRow scores1 ints1 25 = true := by decide +kernel
theorem c1_26 : checkRow scores1 ints1 26 = true := by decide +kernel
theorem c1_27 : checkRow scores1 ints1 27 = true := by decide +kernel
theorem c1_28 : checkRow scores1 ints1 28 = true := by decide +kernel
theorem c1_29 : checkRow scores1 ints1 29 = true := by decide +kernel
theorem c1_30 : checkRow scores1 ints1 30 = true := by decide +kernel
theorem c1_31 : checkRow scores1 ints1 31 = true := by decide +kernel
theorem c1_32 : checkRow scores1 ints1 32 = true := by decide +kernel

theorem all1 : ∀ a : Fin 34, checkRow scores1 ints1 a.val = true := by
  intro a
  fin_cases a
  · exact c1_0
  · exact c1_1
  · exact c1_2
  · exact c1_3
  · exact c1_4
  · exact c1_5
  · exact c1_6
  · exact c1_7
  · exact c1_8
  · exact c1_9
  · exact c1_10
  · exact c1_11
  · exact c1_12
  · exact c1_13
  · exact c1_14
  · exact c1_15
  · exact c1_16
  · exact c1_17
  · exact c1_18
  · exact c1_19
  · exact c1_20
  · exact c1_21
  · exact c1_22
  · exact c1_23
  · exact c1_24
  · exact c1_25
  · exact c1_26
  · exact c1_27
  · exact c1_28
  · exact c1_29
  · exact c1_30
  · exact c1_31
  · exact c1_32
  · exact last1

theorem bound1 (m : ℕ) (hm : m%2 = 1)
    (ha : lMask m ∈ support1) (hb : rMask m ∈ support1)
    (hi : index1 (lMask m) < 34) (hj : index1 (rMask m) < 34) :
    (atPair scores1 (index1 (lMask m)) (index1 (rMask m)) : ℚ) ≤ scaled m := by
  exact scaled_bound m support1 support1_nodup index1 ints1
    (by rw [hm]; exact recover1) ha hb _ (pairBound all1 hi hj)

#print axioms all1
#print axioms bound1
theorem c0_0 : checkRow scores0 ints0 0 = true := by decide +kernel
theorem c0_1 : checkRow scores0 ints0 1 = true := by decide +kernel
theorem c0_2 : checkRow scores0 ints0 2 = true := by decide +kernel
theorem c0_3 : checkRow scores0 ints0 3 = true := by decide +kernel
theorem c0_4 : checkRow scores0 ints0 4 = true := by decide +kernel
theorem c0_5 : checkRow scores0 ints0 5 = true := by decide +kernel
theorem c0_6 : checkRow scores0 ints0 6 = true := by decide +kernel
theorem c0_7 : checkRow scores0 ints0 7 = true := by decide +kernel
theorem c0_8 : checkRow scores0 ints0 8 = true := by decide +kernel
theorem c0_9 : checkRow scores0 ints0 9 = true := by decide +kernel
theorem c0_10 : checkRow scores0 ints0 10 = true := by decide +kernel
theorem c0_11 : checkRow scores0 ints0 11 = true := by decide +kernel
theorem c0_12 : checkRow scores0 ints0 12 = true := by decide +kernel
theorem c0_13 : checkRow scores0 ints0 13 = true := by decide +kernel
theorem c0_14 : checkRow scores0 ints0 14 = true := by decide +kernel
theorem c0_15 : checkRow scores0 ints0 15 = true := by decide +kernel
theorem c0_16 : checkRow scores0 ints0 16 = true := by decide +kernel
theorem c0_17 : checkRow scores0 ints0 17 = true := by decide +kernel
theorem c0_18 : checkRow scores0 ints0 18 = true := by decide +kernel
theorem c0_19 : checkRow scores0 ints0 19 = true := by decide +kernel
theorem c0_20 : checkRow scores0 ints0 20 = true := by decide +kernel
theorem c0_21 : checkRow scores0 ints0 21 = true := by decide +kernel
theorem c0_22 : checkRow scores0 ints0 22 = true := by decide +kernel
theorem c0_23 : checkRow scores0 ints0 23 = true := by decide +kernel
theorem c0_24 : checkRow scores0 ints0 24 = true := by decide +kernel
theorem c0_25 : checkRow scores0 ints0 25 = true := by decide +kernel
theorem c0_26 : checkRow scores0 ints0 26 = true := by decide +kernel
theorem c0_27 : checkRow scores0 ints0 27 = true := by decide +kernel
theorem c0_28 : checkRow scores0 ints0 28 = true := by decide +kernel
theorem c0_29 : checkRow scores0 ints0 29 = true := by decide +kernel
theorem c0_30 : checkRow scores0 ints0 30 = true := by decide +kernel
theorem c0_31 : checkRow scores0 ints0 31 = true := by decide +kernel
theorem c0_32 : checkRow scores0 ints0 32 = true := by decide +kernel
theorem c0_33 : checkRow scores0 ints0 33 = true := by decide +kernel
theorem c0_34 : checkRow scores0 ints0 34 = true := by decide +kernel
theorem c0_35 : checkRow scores0 ints0 35 = true := by decide +kernel
theorem c0_36 : checkRow scores0 ints0 36 = true := by decide +kernel
theorem c0_37 : checkRow scores0 ints0 37 = true := by decide +kernel
theorem c0_38 : checkRow scores0 ints0 38 = true := by decide +kernel
theorem c0_39 : checkRow scores0 ints0 39 = true := by decide +kernel
theorem c0_40 : checkRow scores0 ints0 40 = true := by decide +kernel
theorem c0_41 : checkRow scores0 ints0 41 = true := by decide +kernel
theorem c0_42 : checkRow scores0 ints0 42 = true := by decide +kernel
theorem c0_43 : checkRow scores0 ints0 43 = true := by decide +kernel
theorem c0_44 : checkRow scores0 ints0 44 = true := by decide +kernel
theorem c0_45 : checkRow scores0 ints0 45 = true := by decide +kernel
theorem c0_46 : checkRow scores0 ints0 46 = true := by decide +kernel
theorem c0_47 : checkRow scores0 ints0 47 = true := by decide +kernel
theorem c0_48 : checkRow scores0 ints0 48 = true := by decide +kernel
theorem c0_49 : checkRow scores0 ints0 49 = true := by decide +kernel
theorem c0_50 : checkRow scores0 ints0 50 = true := by decide +kernel
theorem c0_51 : checkRow scores0 ints0 51 = true := by decide +kernel
theorem c0_52 : checkRow scores0 ints0 52 = true := by decide +kernel
theorem c0_53 : checkRow scores0 ints0 53 = true := by decide +kernel
theorem c0_54 : checkRow scores0 ints0 54 = true := by decide +kernel
theorem c0_55 : checkRow scores0 ints0 55 = true := by decide +kernel

theorem all0 : ∀ a : Fin 57, checkRow scores0 ints0 a.val = true := by
  intro a
  fin_cases a
  · exact c0_0
  · exact c0_1
  · exact c0_2
  · exact c0_3
  · exact c0_4
  · exact c0_5
  · exact c0_6
  · exact c0_7
  · exact c0_8
  · exact c0_9
  · exact c0_10
  · exact c0_11
  · exact c0_12
  · exact c0_13
  · exact c0_14
  · exact c0_15
  · exact c0_16
  · exact c0_17
  · exact c0_18
  · exact c0_19
  · exact c0_20
  · exact c0_21
  · exact c0_22
  · exact c0_23
  · exact c0_24
  · exact c0_25
  · exact c0_26
  · exact c0_27
  · exact c0_28
  · exact c0_29
  · exact c0_30
  · exact c0_31
  · exact c0_32
  · exact c0_33
  · exact c0_34
  · exact c0_35
  · exact c0_36
  · exact c0_37
  · exact c0_38
  · exact c0_39
  · exact c0_40
  · exact c0_41
  · exact c0_42
  · exact c0_43
  · exact c0_44
  · exact c0_45
  · exact c0_46
  · exact c0_47
  · exact c0_48
  · exact c0_49
  · exact c0_50
  · exact c0_51
  · exact c0_52
  · exact c0_53
  · exact c0_54
  · exact c0_55
  · exact last0

theorem bound0 (m : ℕ) (hm : m%2 = 0)
    (ha : lMask m ∈ support0) (hb : rMask m ∈ support0)
    (hi : index0 (lMask m) < 57) (hj : index0 (rMask m) < 57) :
    (atPair scores0 (index0 (lMask m)) (index0 (rMask m)) : ℚ) ≤ scaled m := by
  exact scaled_bound m support0 support0_nodup index0 ints0
    (by rw [hm]; exact recover0) ha hb _ (pairBound all0 hi hj)

#print axioms all0
#print axioms bound0

end
end E128.L38Base
