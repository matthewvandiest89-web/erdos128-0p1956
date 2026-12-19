import E128.EightChecks
import E128.Cert01925Data

/-! Finite checks on the tables and the certificate (decided by the kernel). -/

namespace E128.Eight

theorem len6_01925 : T01925.R6.length = 38 := by decide +kernel
theorem len7_01925 : T01925.R7.length = 107 := by decide +kernel
theorem r6_01925 : repsOK 6 T01925.R6 = true := by decide +kernel
theorem r7_01925 : repsOK 7 T01925.R7 = true := by decide +kernel
theorem r8_01925 : repsOK 8 T01925.R8 = true := by decide +kernel
theorem dat_01925 : datOK C01925 = true := by decide +kernel
theorem conv_01925 : convOK8 C01925 = true := by decide +kernel
theorem gen_01925 : PL01925.flatten.map Prod.fst = genD 6 := by decide +kernel

theorem e6_01925_0 : e6OK T01925 0 = true := by decide +kernel
theorem e6_01925_1 : e6OK T01925 1 = true := by decide +kernel
theorem e6_01925_2 : e6OK T01925 2 = true := by decide +kernel
theorem e6_01925_3 : e6OK T01925 3 = true := by decide +kernel
theorem e6_01925_4 : e6OK T01925 4 = true := by decide +kernel
theorem e6_01925_5 : e6OK T01925 5 = true := by decide +kernel
theorem e6_01925_6 : e6OK T01925 6 = true := by decide +kernel
theorem e6_01925_7 : e6OK T01925 7 = true := by decide +kernel
theorem e6_01925_8 : e6OK T01925 8 = true := by decide +kernel
theorem e6_01925_9 : e6OK T01925 9 = true := by decide +kernel
theorem e6_01925_10 : e6OK T01925 10 = true := by decide +kernel
theorem e6_01925_11 : e6OK T01925 11 = true := by decide +kernel
theorem e6_01925_12 : e6OK T01925 12 = true := by decide +kernel
theorem e6_01925_13 : e6OK T01925 13 = true := by decide +kernel
theorem e6_01925_14 : e6OK T01925 14 = true := by decide +kernel
theorem e6_01925_15 : e6OK T01925 15 = true := by decide +kernel
theorem e6_01925_16 : e6OK T01925 16 = true := by decide +kernel
theorem e6_01925_17 : e6OK T01925 17 = true := by decide +kernel
theorem e6_01925_18 : e6OK T01925 18 = true := by decide +kernel
theorem e6_01925_19 : e6OK T01925 19 = true := by decide +kernel
theorem e6_01925_20 : e6OK T01925 20 = true := by decide +kernel
theorem e6_01925_21 : e6OK T01925 21 = true := by decide +kernel
theorem e6_01925_22 : e6OK T01925 22 = true := by decide +kernel
theorem e6_01925_23 : e6OK T01925 23 = true := by decide +kernel
theorem e6_01925_24 : e6OK T01925 24 = true := by decide +kernel
theorem e6_01925_25 : e6OK T01925 25 = true := by decide +kernel
theorem e6_01925_26 : e6OK T01925 26 = true := by decide +kernel
theorem e6_01925_27 : e6OK T01925 27 = true := by decide +kernel
theorem e6_01925_28 : e6OK T01925 28 = true := by decide +kernel
theorem e6_01925_29 : e6OK T01925 29 = true := by decide +kernel
theorem e6_01925_30 : e6OK T01925 30 = true := by decide +kernel
theorem e6_01925_31 : e6OK T01925 31 = true := by decide +kernel
theorem e6_01925_32 : e6OK T01925 32 = true := by decide +kernel
theorem e6_01925_33 : e6OK T01925 33 = true := by decide +kernel
theorem e6_01925_34 : e6OK T01925 34 = true := by decide +kernel
theorem e6_01925_35 : e6OK T01925 35 = true := by decide +kernel
theorem e6_01925_36 : e6OK T01925 36 = true := by decide +kernel
theorem e6_01925_37 : e6OK T01925 37 = true := by decide +kernel

theorem e7_01925_0 : e7OK T01925 0 = true := by decide +kernel
theorem e7_01925_1 : e7OK T01925 1 = true := by decide +kernel
theorem e7_01925_2 : e7OK T01925 2 = true := by decide +kernel
theorem e7_01925_3 : e7OK T01925 3 = true := by decide +kernel
theorem e7_01925_4 : e7OK T01925 4 = true := by decide +kernel
theorem e7_01925_5 : e7OK T01925 5 = true := by decide +kernel
theorem e7_01925_6 : e7OK T01925 6 = true := by decide +kernel
theorem e7_01925_7 : e7OK T01925 7 = true := by decide +kernel
theorem e7_01925_8 : e7OK T01925 8 = true := by decide +kernel
theorem e7_01925_9 : e7OK T01925 9 = true := by decide +kernel
theorem e7_01925_10 : e7OK T01925 10 = true := by decide +kernel
theorem e7_01925_11 : e7OK T01925 11 = true := by decide +kernel
theorem e7_01925_12 : e7OK T01925 12 = true := by decide +kernel
theorem e7_01925_13 : e7OK T01925 13 = true := by decide +kernel
theorem e7_01925_14 : e7OK T01925 14 = true := by decide +kernel
theorem e7_01925_15 : e7OK T01925 15 = true := by decide +kernel
theorem e7_01925_16 : e7OK T01925 16 = true := by decide +kernel
theorem e7_01925_17 : e7OK T01925 17 = true := by decide +kernel
theorem e7_01925_18 : e7OK T01925 18 = true := by decide +kernel
theorem e7_01925_19 : e7OK T01925 19 = true := by decide +kernel
theorem e7_01925_20 : e7OK T01925 20 = true := by decide +kernel
theorem e7_01925_21 : e7OK T01925 21 = true := by decide +kernel
theorem e7_01925_22 : e7OK T01925 22 = true := by decide +kernel
theorem e7_01925_23 : e7OK T01925 23 = true := by decide +kernel
theorem e7_01925_24 : e7OK T01925 24 = true := by decide +kernel
theorem e7_01925_25 : e7OK T01925 25 = true := by decide +kernel
theorem e7_01925_26 : e7OK T01925 26 = true := by decide +kernel
theorem e7_01925_27 : e7OK T01925 27 = true := by decide +kernel
theorem e7_01925_28 : e7OK T01925 28 = true := by decide +kernel
theorem e7_01925_29 : e7OK T01925 29 = true := by decide +kernel
theorem e7_01925_30 : e7OK T01925 30 = true := by decide +kernel
theorem e7_01925_31 : e7OK T01925 31 = true := by decide +kernel
theorem e7_01925_32 : e7OK T01925 32 = true := by decide +kernel
theorem e7_01925_33 : e7OK T01925 33 = true := by decide +kernel
theorem e7_01925_34 : e7OK T01925 34 = true := by decide +kernel
theorem e7_01925_35 : e7OK T01925 35 = true := by decide +kernel
theorem e7_01925_36 : e7OK T01925 36 = true := by decide +kernel
theorem e7_01925_37 : e7OK T01925 37 = true := by decide +kernel
theorem e7_01925_38 : e7OK T01925 38 = true := by decide +kernel
theorem e7_01925_39 : e7OK T01925 39 = true := by decide +kernel
theorem e7_01925_40 : e7OK T01925 40 = true := by decide +kernel
theorem e7_01925_41 : e7OK T01925 41 = true := by decide +kernel
theorem e7_01925_42 : e7OK T01925 42 = true := by decide +kernel
theorem e7_01925_43 : e7OK T01925 43 = true := by decide +kernel
theorem e7_01925_44 : e7OK T01925 44 = true := by decide +kernel
theorem e7_01925_45 : e7OK T01925 45 = true := by decide +kernel
theorem e7_01925_46 : e7OK T01925 46 = true := by decide +kernel
theorem e7_01925_47 : e7OK T01925 47 = true := by decide +kernel
theorem e7_01925_48 : e7OK T01925 48 = true := by decide +kernel
theorem e7_01925_49 : e7OK T01925 49 = true := by decide +kernel
theorem e7_01925_50 : e7OK T01925 50 = true := by decide +kernel
theorem e7_01925_51 : e7OK T01925 51 = true := by decide +kernel
theorem e7_01925_52 : e7OK T01925 52 = true := by decide +kernel
theorem e7_01925_53 : e7OK T01925 53 = true := by decide +kernel
theorem e7_01925_54 : e7OK T01925 54 = true := by decide +kernel
theorem e7_01925_55 : e7OK T01925 55 = true := by decide +kernel
theorem e7_01925_56 : e7OK T01925 56 = true := by decide +kernel
theorem e7_01925_57 : e7OK T01925 57 = true := by decide +kernel
theorem e7_01925_58 : e7OK T01925 58 = true := by decide +kernel
theorem e7_01925_59 : e7OK T01925 59 = true := by decide +kernel
theorem e7_01925_60 : e7OK T01925 60 = true := by decide +kernel
theorem e7_01925_61 : e7OK T01925 61 = true := by decide +kernel
theorem e7_01925_62 : e7OK T01925 62 = true := by decide +kernel
theorem e7_01925_63 : e7OK T01925 63 = true := by decide +kernel
theorem e7_01925_64 : e7OK T01925 64 = true := by decide +kernel
theorem e7_01925_65 : e7OK T01925 65 = true := by decide +kernel
theorem e7_01925_66 : e7OK T01925 66 = true := by decide +kernel
theorem e7_01925_67 : e7OK T01925 67 = true := by decide +kernel
theorem e7_01925_68 : e7OK T01925 68 = true := by decide +kernel
theorem e7_01925_69 : e7OK T01925 69 = true := by decide +kernel
theorem e7_01925_70 : e7OK T01925 70 = true := by decide +kernel
theorem e7_01925_71 : e7OK T01925 71 = true := by decide +kernel
theorem e7_01925_72 : e7OK T01925 72 = true := by decide +kernel
theorem e7_01925_73 : e7OK T01925 73 = true := by decide +kernel
theorem e7_01925_74 : e7OK T01925 74 = true := by decide +kernel
theorem e7_01925_75 : e7OK T01925 75 = true := by decide +kernel
theorem e7_01925_76 : e7OK T01925 76 = true := by decide +kernel
theorem e7_01925_77 : e7OK T01925 77 = true := by decide +kernel
theorem e7_01925_78 : e7OK T01925 78 = true := by decide +kernel
theorem e7_01925_79 : e7OK T01925 79 = true := by decide +kernel
theorem e7_01925_80 : e7OK T01925 80 = true := by decide +kernel
theorem e7_01925_81 : e7OK T01925 81 = true := by decide +kernel
theorem e7_01925_82 : e7OK T01925 82 = true := by decide +kernel
theorem e7_01925_83 : e7OK T01925 83 = true := by decide +kernel
theorem e7_01925_84 : e7OK T01925 84 = true := by decide +kernel
theorem e7_01925_85 : e7OK T01925 85 = true := by decide +kernel
theorem e7_01925_86 : e7OK T01925 86 = true := by decide +kernel
theorem e7_01925_87 : e7OK T01925 87 = true := by decide +kernel
theorem e7_01925_88 : e7OK T01925 88 = true := by decide +kernel
theorem e7_01925_89 : e7OK T01925 89 = true := by decide +kernel
theorem e7_01925_90 : e7OK T01925 90 = true := by decide +kernel
theorem e7_01925_91 : e7OK T01925 91 = true := by decide +kernel
theorem e7_01925_92 : e7OK T01925 92 = true := by decide +kernel
theorem e7_01925_93 : e7OK T01925 93 = true := by decide +kernel
theorem e7_01925_94 : e7OK T01925 94 = true := by decide +kernel
theorem e7_01925_95 : e7OK T01925 95 = true := by decide +kernel
theorem e7_01925_96 : e7OK T01925 96 = true := by decide +kernel
theorem e7_01925_97 : e7OK T01925 97 = true := by decide +kernel
theorem e7_01925_98 : e7OK T01925 98 = true := by decide +kernel
theorem e7_01925_99 : e7OK T01925 99 = true := by decide +kernel
theorem e7_01925_100 : e7OK T01925 100 = true := by decide +kernel
theorem e7_01925_101 : e7OK T01925 101 = true := by decide +kernel
theorem e7_01925_102 : e7OK T01925 102 = true := by decide +kernel
theorem e7_01925_103 : e7OK T01925 103 = true := by decide +kernel
theorem e7_01925_104 : e7OK T01925 104 = true := by decide +kernel
theorem e7_01925_105 : e7OK T01925 105 = true := by decide +kernel
theorem e7_01925_106 : e7OK T01925 106 = true := by decide +kernel

theorem e6all_01925 : ∀ k6 < T01925.R6.length, e6OK T01925 k6 = true := by
  intro k hk
  rw [len6_01925] at hk
  interval_cases k
  exacts [e6_01925_0, e6_01925_1, e6_01925_2, e6_01925_3, e6_01925_4, e6_01925_5, e6_01925_6, e6_01925_7, e6_01925_8, e6_01925_9, e6_01925_10, e6_01925_11, e6_01925_12, e6_01925_13, e6_01925_14, e6_01925_15, e6_01925_16, e6_01925_17, e6_01925_18, e6_01925_19, e6_01925_20, e6_01925_21, e6_01925_22, e6_01925_23, e6_01925_24, e6_01925_25, e6_01925_26, e6_01925_27, e6_01925_28, e6_01925_29, e6_01925_30, e6_01925_31, e6_01925_32, e6_01925_33, e6_01925_34, e6_01925_35, e6_01925_36, e6_01925_37]

theorem e7all_01925 : ∀ k7 < T01925.R7.length, e7OK T01925 k7 = true := by
  intro k hk
  rw [len7_01925] at hk
  interval_cases k
  exacts [e7_01925_0, e7_01925_1, e7_01925_2, e7_01925_3, e7_01925_4, e7_01925_5, e7_01925_6, e7_01925_7, e7_01925_8, e7_01925_9, e7_01925_10, e7_01925_11, e7_01925_12, e7_01925_13, e7_01925_14, e7_01925_15, e7_01925_16, e7_01925_17, e7_01925_18, e7_01925_19, e7_01925_20, e7_01925_21, e7_01925_22, e7_01925_23, e7_01925_24, e7_01925_25, e7_01925_26, e7_01925_27, e7_01925_28, e7_01925_29, e7_01925_30, e7_01925_31, e7_01925_32, e7_01925_33, e7_01925_34, e7_01925_35, e7_01925_36, e7_01925_37, e7_01925_38, e7_01925_39, e7_01925_40, e7_01925_41, e7_01925_42, e7_01925_43, e7_01925_44, e7_01925_45, e7_01925_46, e7_01925_47, e7_01925_48, e7_01925_49, e7_01925_50, e7_01925_51, e7_01925_52, e7_01925_53, e7_01925_54, e7_01925_55, e7_01925_56, e7_01925_57, e7_01925_58, e7_01925_59, e7_01925_60, e7_01925_61, e7_01925_62, e7_01925_63, e7_01925_64, e7_01925_65, e7_01925_66, e7_01925_67, e7_01925_68, e7_01925_69, e7_01925_70, e7_01925_71, e7_01925_72, e7_01925_73, e7_01925_74, e7_01925_75, e7_01925_76, e7_01925_77, e7_01925_78, e7_01925_79, e7_01925_80, e7_01925_81, e7_01925_82, e7_01925_83, e7_01925_84, e7_01925_85, e7_01925_86, e7_01925_87, e7_01925_88, e7_01925_89, e7_01925_90, e7_01925_91, e7_01925_92, e7_01925_93, e7_01925_94, e7_01925_95, e7_01925_96, e7_01925_97, e7_01925_98, e7_01925_99, e7_01925_100, e7_01925_101, e7_01925_102, e7_01925_103, e7_01925_104, e7_01925_105, e7_01925_106]

end E128.Eight
