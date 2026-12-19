import HF3T0x0
import HF3T0x1

namespace E128.HF3.K0
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def tab : List (List Cell) := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem tabOK : TabOK ctx tab := by
  unfold tab
  exact tab_cons row0_ok (tab_cons row1_ok (tab_cons row2_ok (tab_cons row3_ok (tab_cons row4_ok (tab_cons row5_ok (tab_cons row6_ok (tab_cons row7_ok (tab_cons row8_ok (tab_cons row9_ok (tab_cons row10_ok (tab_cons row11_ok (tab_cons row12_ok (tab_cons row13_ok (tab_cons row14_ok (tab_cons row15_ok (tab_cons row16_ok (tab_cons row17_ok (tab_cons row18_ok (tab_cons row19_ok (tab_cons row20_ok (tab_cons row21_ok (tab_cons row22_ok (tab_cons row23_ok (tab_cons row24_ok (tab_cons row25_ok (tab_cons row26_ok (tab_cons row27_ok (tab_cons row28_ok (tab_cons row29_ok (tab_cons row30_ok (tab_cons row31_ok (tab_cons row32_ok (tab_cons row33_ok (tab_cons row34_ok (tab_cons row35_ok (tab_cons row36_ok (tab_cons row37_ok (tab_cons row38_ok (tab_cons row39_ok (tab_cons row40_ok (tab_cons row41_ok (tab_cons row42_ok (tab_cons row43_ok (tab_cons row44_ok (tab_cons row45_ok (tab_cons row46_ok (tab_cons row47_ok (tab_cons row48_ok (tab_cons row49_ok (tab_cons row50_ok (tab_cons row51_ok (tab_cons row52_ok (tab_cons row53_ok (tab_cons row54_ok (tab_cons row55_ok (tab_cons row56_ok (tab_cons row57_ok (tab_cons row58_ok (tab_cons row59_ok (tab_cons row60_ok (tab_cons row61_ok (tab_cons row62_ok (tab_cons row63_ok (tab_nil ctx))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def ly0 : Ly := blk 419 [295, 327, 357, 358, 391, 395, 419, 422, 426, 451, 453, 457, 551, 555, 557, 583, 587, 590, 613, 614, 617, 618, 647, 653, 654, 659, 675, 678, 681, 684, 690, 707, 709, 714, 716, 721, 779, 781, 782, 787, 789, 790, 803, 805, 810, 812, 818, 820, 835, 838, 841, 844, 849, 852, 901, 902, 905, 906, 913, 914]
def ly1 : Ly := blk 193 [131, 162, 193, 259, 261, 262, 290, 292, 321, 324, 385, 386, 515, 517, 518, 521, 522, 524, 546, 548, 552, 577, 580, 584, 641, 642, 648, 769, 770, 772]
def ly2 : Ly := blk 1217 [1155, 1186, 1217, 1283, 1285, 1286, 1314, 1316, 1345, 1348, 1409, 1410, 1539, 1541, 1542, 1545, 1546, 1548, 1570, 1572, 1576, 1601, 1604, 1608, 1665, 1666, 1672, 1793, 1794, 1796]
def ly3 : Ly := blk 225 [225, 226, 228, 353, 354, 360, 417, 420, 424, 450, 452, 456, 609, 610, 624, 673, 676, 688, 706, 708, 720, 801, 808, 816, 834, 840, 848, 900, 904, 912]
def ly4 : Ly := blk 163 [163, 195, 197, 291, 293, 323, 326, 329, 389, 390, 393, 394, 547, 549, 553, 579, 582, 586, 593, 645, 646, 652, 657, 658, 777, 778, 780, 785, 786, 788]
def ly5 : Ly := blk 227 [227, 229, 230, 355, 361, 362, 421, 425, 428, 454, 458, 460, 611, 625, 626, 677, 689, 692, 710, 722, 724, 809, 817, 824, 842, 850, 856, 908, 916, 920]
def ly6 : Ly := blk 483 [483, 485, 486, 489, 490, 492, 739, 741, 742, 753, 754, 756, 867, 873, 874, 881, 882, 888, 933, 937, 940, 945, 948, 952, 966, 970, 972, 978, 980, 984]
def ly7 : Ly := blk 359 [359, 423, 427, 455, 459, 461, 615, 619, 679, 685, 691, 711, 718, 723, 725, 811, 813, 819, 821, 843, 846, 851, 854, 857, 909, 910, 917, 918, 921, 922]
def ly8 : Ly := blk 871 [623, 687, 719, 747, 749, 750, 815, 823, 847, 855, 871, 877, 878, 885, 886, 911, 919, 923, 935, 939, 942, 947, 950, 954, 967, 971, 973, 979, 981, 985]
def ly9 : Ly := blk 97 [97, 98, 161, 164, 194, 196, 289, 296, 322, 328, 388, 392, 545, 560, 578, 592, 644, 656, 776, 784]
def ly10 : Ly := blk 449 [263, 356, 418, 449, 519, 523, 525, 526, 612, 616, 674, 680, 705, 712, 802, 804, 833, 836, 897, 898]
def ly11 : Ly := blk 1473 [1287, 1380, 1442, 1473, 1543, 1547, 1549, 1550, 1636, 1640, 1698, 1704, 1729, 1736, 1826, 1828, 1857, 1860, 1921, 1922]
def ly12 : Ly := blk 481 [481, 482, 484, 488, 737, 738, 740, 752, 865, 866, 872, 880, 929, 932, 936, 944, 962, 964, 968, 976]
def ly13 : Ly := blk 931 [559, 591, 655, 745, 746, 748, 783, 791, 869, 870, 876, 884, 931, 934, 938, 946, 963, 965, 969, 977]
def ly14 : Ly := blk 487 [487, 491, 493, 494, 743, 755, 757, 758, 875, 883, 889, 890, 941, 949, 953, 956, 974, 982, 986, 988]
def ly15 : Ly := blk 387 [294, 325, 387, 550, 554, 556, 581, 585, 588, 643, 649, 650, 771, 773, 774]
def ly16 : Ly := blk 1411 [1318, 1349, 1411, 1574, 1578, 1580, 1605, 1609, 1612, 1667, 1673, 1674, 1795, 1797, 1798]
def ly17 : Ly := blk 807 [621, 622, 683, 686, 715, 717, 807, 814, 822, 839, 845, 853, 903, 907, 915]
def ly18 : Ly := blk 96 [96, 160, 192, 288, 320, 384, 544, 576, 640, 768]
def ly19 : Ly := blk 1120 [1120, 1184, 1216, 1312, 1344, 1408, 1568, 1600, 1664, 1792]
def ly20 : Ly := blk 224 [224, 352, 416, 448, 608, 672, 704, 800, 832, 896]
def ly21 : Ly := blk 1248 [1248, 1376, 1440, 1472, 1632, 1696, 1728, 1824, 1856, 1920]
def ly22 : Ly := blk 65 [65, 129, 130, 257, 258, 260, 513, 514, 516, 520]
def ly23 : Ly := blk 1089 [1089, 1153, 1154, 1281, 1282, 1284, 1537, 1538, 1540, 1544]
def ly24 : Ly := blk 99 [99, 165, 198, 297, 330, 396, 561, 594, 660, 792]
def ly25 : Ly := blk 899 [558, 589, 620, 651, 682, 713, 775, 806, 837, 899]
def ly26 : Ly := blk 1923 [1582, 1613, 1644, 1675, 1706, 1737, 1799, 1830, 1861, 1923]
def ly27 : Ly := blk 995 [995, 997, 998, 1001, 1002, 1004, 1009, 1010, 1012, 1016]
def ly28 : Ly := blk 231 [231, 363, 429, 462, 627, 693, 726, 825, 858, 924]
def ly29 : Ly := blk 999 [999, 1003, 1005, 1006, 1011, 1013, 1014, 1017, 1018, 1020]
def ly30 : Ly := blk 751 [751, 879, 887, 943, 951, 955, 975, 983, 987, 989]
def ly31 : Ly := blk 32 [32, 64, 128, 256, 512]
def ly32 : Ly := blk 1056 [1056, 1088, 1152, 1280, 1536]
def ly33 : Ly := blk 480 [480, 736, 864, 928, 960]
def ly34 : Ly := blk 1504 [1504, 1760, 1888, 1952, 1984]
def ly35 : Ly := blk 33 [33, 66, 132, 264, 528]
def ly36 : Ly := blk 961 [527, 744, 868, 930, 961]
def ly37 : Ly := blk 1985 [1551, 1768, 1892, 1954, 1985]
def ly38 : Ly := blk 993 [993, 994, 996, 1000, 1008]
def ly39 : Ly := blk 495 [495, 759, 891, 957, 990]
def ly40 : Ly := blk 1007 [1007, 1015, 1019, 1021, 1022]
def ly41 : Ly := blk 0 [0]
def ly42 : Ly := blk 1024 [1024]
def ly43 : Ly := blk 992 [992]
def ly44 : Ly := blk 2016 [2016]
def ly45 : Ly := blk 1023 [1023]

def tl46 : List Ly := []
def tl45 : List Ly := ly45 :: tl46
def tl44 : List Ly := ly44 :: tl45
def tl43 : List Ly := ly43 :: tl44
def tl42 : List Ly := ly42 :: tl43
def tl41 : List Ly := ly41 :: tl42
def tl40 : List Ly := ly40 :: tl41
def tl39 : List Ly := ly39 :: tl40
def tl38 : List Ly := ly38 :: tl39
def tl37 : List Ly := ly37 :: tl38
def tl36 : List Ly := ly36 :: tl37
def tl35 : List Ly := ly35 :: tl36
def tl34 : List Ly := ly34 :: tl35
def tl33 : List Ly := ly33 :: tl34
def tl32 : List Ly := ly32 :: tl33
def tl31 : List Ly := ly31 :: tl32
def tl30 : List Ly := ly30 :: tl31
def tl29 : List Ly := ly29 :: tl30
def tl28 : List Ly := ly28 :: tl29
def tl27 : List Ly := ly27 :: tl28
def tl26 : List Ly := ly26 :: tl27
def tl25 : List Ly := ly25 :: tl26
def tl24 : List Ly := ly24 :: tl25
def tl23 : List Ly := ly23 :: tl24
def tl22 : List Ly := ly22 :: tl23
def tl21 : List Ly := ly21 :: tl22
def tl20 : List Ly := ly20 :: tl21
def tl19 : List Ly := ly19 :: tl20
def tl18 : List Ly := ly18 :: tl19
def tl17 : List Ly := ly17 :: tl18
def tl16 : List Ly := ly16 :: tl17
def tl15 : List Ly := ly15 :: tl16
def tl14 : List Ly := ly14 :: tl15
def tl13 : List Ly := ly13 :: tl14
def tl12 : List Ly := ly12 :: tl13
def tl11 : List Ly := ly11 :: tl12
def tl10 : List Ly := ly10 :: tl11
def tl9 : List Ly := ly9 :: tl10
def tl8 : List Ly := ly8 :: tl9
def tl7 : List Ly := ly7 :: tl8
def tl6 : List Ly := ly6 :: tl7
def tl5 : List Ly := ly5 :: tl6
def tl4 : List Ly := ly4 :: tl5
def tl3 : List Ly := ly3 :: tl4
def tl2 : List Ly := ly2 :: tl3
def tl1 : List Ly := ly1 :: tl2
def tl0 : List Ly := ly0 :: tl1

theorem distinct : (E128.L110Five.rows tl0).Nodup := by decide +kernel
theorem valid : (E128.L110Five.rows tl0).all (E128.L55Five.allowed 0) = true := by decide +kernel
theorem covers : (E128.L38Five.pairs 0).all (fun p => decide (p ∈ E128.L110Five.rows tl0)) = true := by
  decide +kernel
theorem sorted : E128.L110Five.sortedAt 0 0 tl0 = true := by decide +kernel
theorem heads : ((ly0 :: tl1).map E128.L110Five.Layer.a).Nodup := by decide +kernel

theorem idx0 : E128.L110Five.Indexed 0 0 (ly0 :: tl1) :=
  E128.L110Five.start distinct valid covers sorted
theorem idx1 : E128.L110Five.Indexed 0 1 (ly1 :: tl2) :=
  (E128.L110Five.peel (x := ly0) (xs := tl1) hk idx0).1
theorem idx2 : E128.L110Five.Indexed 0 2 (ly2 :: tl3) :=
  (E128.L110Five.peel (x := ly1) (xs := tl2) hk idx1).1
theorem idx3 : E128.L110Five.Indexed 0 3 (ly3 :: tl4) :=
  (E128.L110Five.peel (x := ly2) (xs := tl3) hk idx2).1
theorem idx4 : E128.L110Five.Indexed 0 4 (ly4 :: tl5) :=
  (E128.L110Five.peel (x := ly3) (xs := tl4) hk idx3).1
theorem idx5 : E128.L110Five.Indexed 0 5 (ly5 :: tl6) :=
  (E128.L110Five.peel (x := ly4) (xs := tl5) hk idx4).1
theorem idx6 : E128.L110Five.Indexed 0 6 (ly6 :: tl7) :=
  (E128.L110Five.peel (x := ly5) (xs := tl6) hk idx5).1
theorem idx7 : E128.L110Five.Indexed 0 7 (ly7 :: tl8) :=
  (E128.L110Five.peel (x := ly6) (xs := tl7) hk idx6).1
theorem idx8 : E128.L110Five.Indexed 0 8 (ly8 :: tl9) :=
  (E128.L110Five.peel (x := ly7) (xs := tl8) hk idx7).1
theorem idx9 : E128.L110Five.Indexed 0 9 (ly9 :: tl10) :=
  (E128.L110Five.peel (x := ly8) (xs := tl9) hk idx8).1
theorem idx10 : E128.L110Five.Indexed 0 10 (ly10 :: tl11) :=
  (E128.L110Five.peel (x := ly9) (xs := tl10) hk idx9).1
theorem idx11 : E128.L110Five.Indexed 0 11 (ly11 :: tl12) :=
  (E128.L110Five.peel (x := ly10) (xs := tl11) hk idx10).1
theorem idx12 : E128.L110Five.Indexed 0 12 (ly12 :: tl13) :=
  (E128.L110Five.peel (x := ly11) (xs := tl12) hk idx11).1
theorem idx13 : E128.L110Five.Indexed 0 13 (ly13 :: tl14) :=
  (E128.L110Five.peel (x := ly12) (xs := tl13) hk idx12).1
theorem idx14 : E128.L110Five.Indexed 0 14 (ly14 :: tl15) :=
  (E128.L110Five.peel (x := ly13) (xs := tl14) hk idx13).1
theorem idx15 : E128.L110Five.Indexed 0 15 (ly15 :: tl16) :=
  (E128.L110Five.peel (x := ly14) (xs := tl15) hk idx14).1
theorem idx16 : E128.L110Five.Indexed 0 16 (ly16 :: tl17) :=
  (E128.L110Five.peel (x := ly15) (xs := tl16) hk idx15).1
theorem idx17 : E128.L110Five.Indexed 0 17 (ly17 :: tl18) :=
  (E128.L110Five.peel (x := ly16) (xs := tl17) hk idx16).1
theorem idx18 : E128.L110Five.Indexed 0 18 (ly18 :: tl19) :=
  (E128.L110Five.peel (x := ly17) (xs := tl18) hk idx17).1
theorem idx19 : E128.L110Five.Indexed 0 19 (ly19 :: tl20) :=
  (E128.L110Five.peel (x := ly18) (xs := tl19) hk idx18).1
theorem idx20 : E128.L110Five.Indexed 0 20 (ly20 :: tl21) :=
  (E128.L110Five.peel (x := ly19) (xs := tl20) hk idx19).1
theorem idx21 : E128.L110Five.Indexed 0 21 (ly21 :: tl22) :=
  (E128.L110Five.peel (x := ly20) (xs := tl21) hk idx20).1
theorem idx22 : E128.L110Five.Indexed 0 22 (ly22 :: tl23) :=
  (E128.L110Five.peel (x := ly21) (xs := tl22) hk idx21).1
theorem idx23 : E128.L110Five.Indexed 0 23 (ly23 :: tl24) :=
  (E128.L110Five.peel (x := ly22) (xs := tl23) hk idx22).1
theorem idx24 : E128.L110Five.Indexed 0 24 (ly24 :: tl25) :=
  (E128.L110Five.peel (x := ly23) (xs := tl24) hk idx23).1
theorem idx25 : E128.L110Five.Indexed 0 25 (ly25 :: tl26) :=
  (E128.L110Five.peel (x := ly24) (xs := tl25) hk idx24).1
theorem idx26 : E128.L110Five.Indexed 0 26 (ly26 :: tl27) :=
  (E128.L110Five.peel (x := ly25) (xs := tl26) hk idx25).1
theorem idx27 : E128.L110Five.Indexed 0 27 (ly27 :: tl28) :=
  (E128.L110Five.peel (x := ly26) (xs := tl27) hk idx26).1
theorem idx28 : E128.L110Five.Indexed 0 28 (ly28 :: tl29) :=
  (E128.L110Five.peel (x := ly27) (xs := tl28) hk idx27).1
theorem idx29 : E128.L110Five.Indexed 0 29 (ly29 :: tl30) :=
  (E128.L110Five.peel (x := ly28) (xs := tl29) hk idx28).1
theorem idx30 : E128.L110Five.Indexed 0 30 (ly30 :: tl31) :=
  (E128.L110Five.peel (x := ly29) (xs := tl30) hk idx29).1
theorem idx31 : E128.L110Five.Indexed 0 31 (ly31 :: tl32) :=
  (E128.L110Five.peel (x := ly30) (xs := tl31) hk idx30).1
theorem idx32 : E128.L110Five.Indexed 0 32 (ly32 :: tl33) :=
  (E128.L110Five.peel (x := ly31) (xs := tl32) hk idx31).1
theorem idx33 : E128.L110Five.Indexed 0 33 (ly33 :: tl34) :=
  (E128.L110Five.peel (x := ly32) (xs := tl33) hk idx32).1
theorem idx34 : E128.L110Five.Indexed 0 34 (ly34 :: tl35) :=
  (E128.L110Five.peel (x := ly33) (xs := tl34) hk idx33).1
theorem idx35 : E128.L110Five.Indexed 0 35 (ly35 :: tl36) :=
  (E128.L110Five.peel (x := ly34) (xs := tl35) hk idx34).1
theorem idx36 : E128.L110Five.Indexed 0 36 (ly36 :: tl37) :=
  (E128.L110Five.peel (x := ly35) (xs := tl36) hk idx35).1
theorem idx37 : E128.L110Five.Indexed 0 37 (ly37 :: tl38) :=
  (E128.L110Five.peel (x := ly36) (xs := tl37) hk idx36).1
theorem idx38 : E128.L110Five.Indexed 0 38 (ly38 :: tl39) :=
  (E128.L110Five.peel (x := ly37) (xs := tl38) hk idx37).1
theorem idx39 : E128.L110Five.Indexed 0 39 (ly39 :: tl40) :=
  (E128.L110Five.peel (x := ly38) (xs := tl39) hk idx38).1
theorem idx40 : E128.L110Five.Indexed 0 40 (ly40 :: tl41) :=
  (E128.L110Five.peel (x := ly39) (xs := tl40) hk idx39).1
theorem idx41 : E128.L110Five.Indexed 0 41 (ly41 :: tl42) :=
  (E128.L110Five.peel (x := ly40) (xs := tl41) hk idx40).1
theorem idx42 : E128.L110Five.Indexed 0 42 (ly42 :: tl43) :=
  (E128.L110Five.peel (x := ly41) (xs := tl42) hk idx41).1
theorem idx43 : E128.L110Five.Indexed 0 43 (ly43 :: tl44) :=
  (E128.L110Five.peel (x := ly42) (xs := tl43) hk idx42).1
theorem idx44 : E128.L110Five.Indexed 0 44 (ly44 :: tl45) :=
  (E128.L110Five.peel (x := ly43) (xs := tl44) hk idx43).1
theorem idx45 : E128.L110Five.Indexed 0 45 (ly45 :: tl46) :=
  (E128.L110Five.peel (x := ly44) (xs := tl45) hk idx44).1

#print axioms tabOK
#print axioms idx45
end
end E128.HF3.K0
