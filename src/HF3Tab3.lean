import HF3T3x0
import HF3T3x1

namespace E128.HF3.K3
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def tab : List (List Cell) := [row0, row1, row2, [], row4, [], row6, [], row8, row9, row10, [], row12, [], row14, [], row16, row17, row18, [], row20, [], row22, [], row24, row25, row26, [], row28, [], row30, [], row32, row33, row34, [], row36, [], row38, [], row40, row41, row42, [], row44, [], row46, [], row48, row49, row50, [], row52, [], row54, [], row56, row57, row58, [], row60, [], row62]

theorem tabOK : TabOK ctx tab := by
  unfold tab
  exact tab_cons row0_ok (tab_cons row1_ok (tab_cons row2_ok (tab_cons (r := []) rfl (tab_cons row4_ok (tab_cons (r := []) rfl (tab_cons row6_ok (tab_cons (r := []) rfl (tab_cons row8_ok (tab_cons row9_ok (tab_cons row10_ok (tab_cons (r := []) rfl (tab_cons row12_ok (tab_cons (r := []) rfl (tab_cons row14_ok (tab_cons (r := []) rfl (tab_cons row16_ok (tab_cons row17_ok (tab_cons row18_ok (tab_cons (r := []) rfl (tab_cons row20_ok (tab_cons (r := []) rfl (tab_cons row22_ok (tab_cons (r := []) rfl (tab_cons row24_ok (tab_cons row25_ok (tab_cons row26_ok (tab_cons (r := []) rfl (tab_cons row28_ok (tab_cons (r := []) rfl (tab_cons row30_ok (tab_cons (r := []) rfl (tab_cons row32_ok (tab_cons row33_ok (tab_cons row34_ok (tab_cons (r := []) rfl (tab_cons row36_ok (tab_cons (r := []) rfl (tab_cons row38_ok (tab_cons (r := []) rfl (tab_cons row40_ok (tab_cons row41_ok (tab_cons row42_ok (tab_cons (r := []) rfl (tab_cons row44_ok (tab_cons (r := []) rfl (tab_cons row46_ok (tab_cons (r := []) rfl (tab_cons row48_ok (tab_cons row49_ok (tab_cons row50_ok (tab_cons (r := []) rfl (tab_cons row52_ok (tab_cons (r := []) rfl (tab_cons row54_ok (tab_cons (r := []) rfl (tab_cons row56_ok (tab_cons row57_ok (tab_cons row58_ok (tab_cons (r := []) rfl (tab_cons row60_ok (tab_cons (r := []) rfl (tab_cons row62_ok (tab_nil ctx)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def ly0 : Ly := blk 320 [320, 384, 576, 640]
def ly1 : Ly := blk 1344 [1344, 1408, 1600, 1664]
def ly2 : Ly := blk 321 [321, 385, 577, 641]
def ly3 : Ly := blk 1345 [1345, 1409, 1601, 1665]
def ly4 : Ly := blk 258 [258, 260, 514, 516]
def ly5 : Ly := blk 1282 [1282, 1284, 1538, 1540]
def ly6 : Ly := blk 290 [290, 292, 546, 548]
def ly7 : Ly := blk 1314 [1314, 1316, 1570, 1572]
def ly8 : Ly := blk 322 [322, 388, 578, 644]
def ly9 : Ly := blk 386 [324, 386, 580, 642]
def ly10 : Ly := blk 1410 [1348, 1410, 1604, 1666]
def ly11 : Ly := blk 450 [450, 452, 706, 708]
def ly12 : Ly := blk 326 [326, 390, 582, 646]
def ly13 : Ly := blk 328 [328, 392, 592, 656]
def ly14 : Ly := blk 584 [522, 524, 584, 648]
def ly15 : Ly := blk 1608 [1546, 1548, 1608, 1672]
def ly16 : Ly := blk 840 [840, 848, 904, 912]
def ly17 : Ly := blk 329 [329, 393, 593, 657]
def ly18 : Ly := blk 585 [554, 556, 585, 649]
def ly19 : Ly := blk 1609 [1578, 1580, 1609, 1673]
def ly20 : Ly := blk 841 [841, 849, 905, 913]
def ly21 : Ly := blk 330 [330, 396, 594, 660]
def ly22 : Ly := blk 458 [458, 460, 722, 724]
def ly23 : Ly := blk 714 [590, 654, 714, 716]
def ly24 : Ly := blk 778 [778, 780, 786, 788]
def ly25 : Ly := blk 810 [810, 812, 818, 820]
def ly26 : Ly := blk 842 [842, 850, 908, 916]
def ly27 : Ly := blk 906 [844, 852, 906, 914]
def ly28 : Ly := blk 970 [970, 972, 978, 980]
def ly29 : Ly := blk 846 [846, 854, 910, 918]
def ly30 : Ly := blk 64 [64, 128]
def ly31 : Ly := blk 1088 [1088, 1152]
def ly32 : Ly := blk 256 [256, 512]
def ly33 : Ly := blk 1280 [1280, 1536]
def ly34 : Ly := blk 288 [288, 544]
def ly35 : Ly := blk 1312 [1312, 1568]
def ly36 : Ly := blk 448 [448, 704]
def ly37 : Ly := blk 1472 [1472, 1728]
def ly38 : Ly := blk 832 [832, 896]
def ly39 : Ly := blk 1856 [1856, 1920]
def ly40 : Ly := blk 65 [65, 129]
def ly41 : Ly := blk 1089 [1089, 1153]
def ly42 : Ly := blk 257 [257, 513]
def ly43 : Ly := blk 1281 [1281, 1537]
def ly44 : Ly := blk 289 [289, 545]
def ly45 : Ly := blk 449 [449, 705]
def ly46 : Ly := blk 1473 [1473, 1729]
def ly47 : Ly := blk 833 [833, 897]
def ly48 : Ly := blk 1857 [1857, 1921]
def ly49 : Ly := blk 66 [66, 132]
def ly50 : Ly := blk 194 [194, 196]
def ly51 : Ly := blk 770 [770, 772]
def ly52 : Ly := blk 1794 [1794, 1796]
def ly53 : Ly := blk 802 [802, 804]
def ly54 : Ly := blk 1826 [1826, 1828]
def ly55 : Ly := blk 834 [834, 900]
def ly56 : Ly := blk 898 [836, 898]
def ly57 : Ly := blk 1922 [1860, 1922]
def ly58 : Ly := blk 962 [962, 964]
def ly59 : Ly := blk 262 [262, 518]
def ly60 : Ly := blk 1286 [1286, 1542]
def ly61 : Ly := blk 294 [294, 550]
def ly62 : Ly := blk 1318 [1318, 1574]
def ly63 : Ly := blk 454 [454, 710]
def ly64 : Ly := blk 838 [838, 902]
def ly65 : Ly := blk 264 [264, 528]
def ly66 : Ly := blk 296 [296, 560]
def ly67 : Ly := blk 456 [456, 720]
def ly68 : Ly := blk 552 [521, 552]
def ly69 : Ly := blk 1576 [1545, 1576]
def ly70 : Ly := blk 712 [526, 712]
def ly71 : Ly := blk 1736 [1550, 1736]
def ly72 : Ly := blk 776 [776, 784]
def ly73 : Ly := blk 808 [808, 816]
def ly74 : Ly := blk 968 [968, 976]
def ly75 : Ly := blk 297 [297, 561]
def ly76 : Ly := blk 457 [457, 721]
def ly77 : Ly := blk 713 [558, 713]
def ly78 : Ly := blk 1737 [1582, 1737]
def ly79 : Ly := blk 777 [777, 785]
def ly80 : Ly := blk 809 [809, 817]
def ly81 : Ly := blk 969 [969, 977]
def ly82 : Ly := blk 394 [394, 658]
def ly83 : Ly := blk 586 [586, 652]
def ly84 : Ly := blk 650 [588, 650]
def ly85 : Ly := blk 1674 [1612, 1674]
def ly86 : Ly := blk 462 [462, 726]
def ly87 : Ly := blk 782 [782, 790]
def ly88 : Ly := blk 814 [814, 822]
def ly89 : Ly := blk 974 [974, 982]
def ly90 : Ly := blk 856 [856, 920]
def ly91 : Ly := blk 857 [857, 921]
def ly92 : Ly := blk 858 [858, 924]
def ly93 : Ly := blk 986 [986, 988]
def ly94 : Ly := blk 0 [0]
def ly95 : Ly := blk 1024 [1024]
def ly96 : Ly := blk 32 [32]
def ly97 : Ly := blk 1056 [1056]
def ly98 : Ly := blk 192 [192]
def ly99 : Ly := blk 1216 [1216]
def ly100 : Ly := blk 768 [768]
def ly101 : Ly := blk 1792 [1792]
def ly102 : Ly := blk 800 [800]
def ly103 : Ly := blk 1824 [1824]
def ly104 : Ly := blk 960 [960]
def ly105 : Ly := blk 1984 [1984]
def ly106 : Ly := blk 33 [33]
def ly107 : Ly := blk 193 [193]
def ly108 : Ly := blk 1217 [1217]
def ly109 : Ly := blk 769 [769]
def ly110 : Ly := blk 1793 [1793]
def ly111 : Ly := blk 801 [801]
def ly112 : Ly := blk 961 [961]
def ly113 : Ly := blk 1985 [1985]
def ly114 : Ly := blk 130 [130]
def ly115 : Ly := blk 1154 [1154]
def ly116 : Ly := blk 198 [198]
def ly117 : Ly := blk 774 [774]
def ly118 : Ly := blk 1798 [1798]
def ly119 : Ly := blk 806 [806]
def ly120 : Ly := blk 1830 [1830]
def ly121 : Ly := blk 966 [966]
def ly122 : Ly := blk 520 [520]
def ly123 : Ly := blk 1544 [1544]
def ly124 : Ly := blk 553 [553]
def ly125 : Ly := blk 718 [718]
def ly126 : Ly := blk 792 [792]
def ly127 : Ly := blk 824 [824]
def ly128 : Ly := blk 984 [984]
def ly129 : Ly := blk 825 [825]
def ly130 : Ly := blk 985 [985]
def ly131 : Ly := blk 922 [922]
def ly132 : Ly := blk 990 [990]

def tl133 : List Ly := []
def tl132 : List Ly := ly132 :: tl133
def tl131 : List Ly := ly131 :: tl132
def tl130 : List Ly := ly130 :: tl131
def tl129 : List Ly := ly129 :: tl130
def tl128 : List Ly := ly128 :: tl129
def tl127 : List Ly := ly127 :: tl128
def tl126 : List Ly := ly126 :: tl127
def tl125 : List Ly := ly125 :: tl126
def tl124 : List Ly := ly124 :: tl125
def tl123 : List Ly := ly123 :: tl124
def tl122 : List Ly := ly122 :: tl123
def tl121 : List Ly := ly121 :: tl122
def tl120 : List Ly := ly120 :: tl121
def tl119 : List Ly := ly119 :: tl120
def tl118 : List Ly := ly118 :: tl119
def tl117 : List Ly := ly117 :: tl118
def tl116 : List Ly := ly116 :: tl117
def tl115 : List Ly := ly115 :: tl116
def tl114 : List Ly := ly114 :: tl115
def tl113 : List Ly := ly113 :: tl114
def tl112 : List Ly := ly112 :: tl113
def tl111 : List Ly := ly111 :: tl112
def tl110 : List Ly := ly110 :: tl111
def tl109 : List Ly := ly109 :: tl110
def tl108 : List Ly := ly108 :: tl109
def tl107 : List Ly := ly107 :: tl108
def tl106 : List Ly := ly106 :: tl107
def tl105 : List Ly := ly105 :: tl106
def tl104 : List Ly := ly104 :: tl105
def tl103 : List Ly := ly103 :: tl104
def tl102 : List Ly := ly102 :: tl103
def tl101 : List Ly := ly101 :: tl102
def tl100 : List Ly := ly100 :: tl101
def tl99 : List Ly := ly99 :: tl100
def tl98 : List Ly := ly98 :: tl99
def tl97 : List Ly := ly97 :: tl98
def tl96 : List Ly := ly96 :: tl97
def tl95 : List Ly := ly95 :: tl96
def tl94 : List Ly := ly94 :: tl95
def tl93 : List Ly := ly93 :: tl94
def tl92 : List Ly := ly92 :: tl93
def tl91 : List Ly := ly91 :: tl92
def tl90 : List Ly := ly90 :: tl91
def tl89 : List Ly := ly89 :: tl90
def tl88 : List Ly := ly88 :: tl89
def tl87 : List Ly := ly87 :: tl88
def tl86 : List Ly := ly86 :: tl87
def tl85 : List Ly := ly85 :: tl86
def tl84 : List Ly := ly84 :: tl85
def tl83 : List Ly := ly83 :: tl84
def tl82 : List Ly := ly82 :: tl83
def tl81 : List Ly := ly81 :: tl82
def tl80 : List Ly := ly80 :: tl81
def tl79 : List Ly := ly79 :: tl80
def tl78 : List Ly := ly78 :: tl79
def tl77 : List Ly := ly77 :: tl78
def tl76 : List Ly := ly76 :: tl77
def tl75 : List Ly := ly75 :: tl76
def tl74 : List Ly := ly74 :: tl75
def tl73 : List Ly := ly73 :: tl74
def tl72 : List Ly := ly72 :: tl73
def tl71 : List Ly := ly71 :: tl72
def tl70 : List Ly := ly70 :: tl71
def tl69 : List Ly := ly69 :: tl70
def tl68 : List Ly := ly68 :: tl69
def tl67 : List Ly := ly67 :: tl68
def tl66 : List Ly := ly66 :: tl67
def tl65 : List Ly := ly65 :: tl66
def tl64 : List Ly := ly64 :: tl65
def tl63 : List Ly := ly63 :: tl64
def tl62 : List Ly := ly62 :: tl63
def tl61 : List Ly := ly61 :: tl62
def tl60 : List Ly := ly60 :: tl61
def tl59 : List Ly := ly59 :: tl60
def tl58 : List Ly := ly58 :: tl59
def tl57 : List Ly := ly57 :: tl58
def tl56 : List Ly := ly56 :: tl57
def tl55 : List Ly := ly55 :: tl56
def tl54 : List Ly := ly54 :: tl55
def tl53 : List Ly := ly53 :: tl54
def tl52 : List Ly := ly52 :: tl53
def tl51 : List Ly := ly51 :: tl52
def tl50 : List Ly := ly50 :: tl51
def tl49 : List Ly := ly49 :: tl50
def tl48 : List Ly := ly48 :: tl49
def tl47 : List Ly := ly47 :: tl48
def tl46 : List Ly := ly46 :: tl47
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
theorem valid : (E128.L110Five.rows tl0).all (E128.L55Five.allowed 3) = true := by decide +kernel
theorem covers : (E128.L38Five.pairs 3).all (fun p => decide (p ∈ E128.L110Five.rows tl0)) = true := by
  decide +kernel
theorem sorted : E128.L110Five.sortedAt 3 0 tl0 = true := by decide +kernel
theorem heads : ((ly0 :: tl1).map E128.L110Five.Layer.a).Nodup := by decide +kernel

theorem idx0 : E128.L110Five.Indexed 3 0 (ly0 :: tl1) :=
  E128.L110Five.start distinct valid covers sorted
theorem idx1 : E128.L110Five.Indexed 3 1 (ly1 :: tl2) :=
  (E128.L110Five.peel (x := ly0) (xs := tl1) hk idx0).1
theorem idx2 : E128.L110Five.Indexed 3 2 (ly2 :: tl3) :=
  (E128.L110Five.peel (x := ly1) (xs := tl2) hk idx1).1
theorem idx3 : E128.L110Five.Indexed 3 3 (ly3 :: tl4) :=
  (E128.L110Five.peel (x := ly2) (xs := tl3) hk idx2).1
theorem idx4 : E128.L110Five.Indexed 3 4 (ly4 :: tl5) :=
  (E128.L110Five.peel (x := ly3) (xs := tl4) hk idx3).1
theorem idx5 : E128.L110Five.Indexed 3 5 (ly5 :: tl6) :=
  (E128.L110Five.peel (x := ly4) (xs := tl5) hk idx4).1
theorem idx6 : E128.L110Five.Indexed 3 6 (ly6 :: tl7) :=
  (E128.L110Five.peel (x := ly5) (xs := tl6) hk idx5).1
theorem idx7 : E128.L110Five.Indexed 3 7 (ly7 :: tl8) :=
  (E128.L110Five.peel (x := ly6) (xs := tl7) hk idx6).1
theorem idx8 : E128.L110Five.Indexed 3 8 (ly8 :: tl9) :=
  (E128.L110Five.peel (x := ly7) (xs := tl8) hk idx7).1
theorem idx9 : E128.L110Five.Indexed 3 9 (ly9 :: tl10) :=
  (E128.L110Five.peel (x := ly8) (xs := tl9) hk idx8).1
theorem idx10 : E128.L110Five.Indexed 3 10 (ly10 :: tl11) :=
  (E128.L110Five.peel (x := ly9) (xs := tl10) hk idx9).1
theorem idx11 : E128.L110Five.Indexed 3 11 (ly11 :: tl12) :=
  (E128.L110Five.peel (x := ly10) (xs := tl11) hk idx10).1
theorem idx12 : E128.L110Five.Indexed 3 12 (ly12 :: tl13) :=
  (E128.L110Five.peel (x := ly11) (xs := tl12) hk idx11).1
theorem idx13 : E128.L110Five.Indexed 3 13 (ly13 :: tl14) :=
  (E128.L110Five.peel (x := ly12) (xs := tl13) hk idx12).1
theorem idx14 : E128.L110Five.Indexed 3 14 (ly14 :: tl15) :=
  (E128.L110Five.peel (x := ly13) (xs := tl14) hk idx13).1
theorem idx15 : E128.L110Five.Indexed 3 15 (ly15 :: tl16) :=
  (E128.L110Five.peel (x := ly14) (xs := tl15) hk idx14).1
theorem idx16 : E128.L110Five.Indexed 3 16 (ly16 :: tl17) :=
  (E128.L110Five.peel (x := ly15) (xs := tl16) hk idx15).1
theorem idx17 : E128.L110Five.Indexed 3 17 (ly17 :: tl18) :=
  (E128.L110Five.peel (x := ly16) (xs := tl17) hk idx16).1
theorem idx18 : E128.L110Five.Indexed 3 18 (ly18 :: tl19) :=
  (E128.L110Five.peel (x := ly17) (xs := tl18) hk idx17).1
theorem idx19 : E128.L110Five.Indexed 3 19 (ly19 :: tl20) :=
  (E128.L110Five.peel (x := ly18) (xs := tl19) hk idx18).1
theorem idx20 : E128.L110Five.Indexed 3 20 (ly20 :: tl21) :=
  (E128.L110Five.peel (x := ly19) (xs := tl20) hk idx19).1
theorem idx21 : E128.L110Five.Indexed 3 21 (ly21 :: tl22) :=
  (E128.L110Five.peel (x := ly20) (xs := tl21) hk idx20).1
theorem idx22 : E128.L110Five.Indexed 3 22 (ly22 :: tl23) :=
  (E128.L110Five.peel (x := ly21) (xs := tl22) hk idx21).1
theorem idx23 : E128.L110Five.Indexed 3 23 (ly23 :: tl24) :=
  (E128.L110Five.peel (x := ly22) (xs := tl23) hk idx22).1
theorem idx24 : E128.L110Five.Indexed 3 24 (ly24 :: tl25) :=
  (E128.L110Five.peel (x := ly23) (xs := tl24) hk idx23).1
theorem idx25 : E128.L110Five.Indexed 3 25 (ly25 :: tl26) :=
  (E128.L110Five.peel (x := ly24) (xs := tl25) hk idx24).1
theorem idx26 : E128.L110Five.Indexed 3 26 (ly26 :: tl27) :=
  (E128.L110Five.peel (x := ly25) (xs := tl26) hk idx25).1
theorem idx27 : E128.L110Five.Indexed 3 27 (ly27 :: tl28) :=
  (E128.L110Five.peel (x := ly26) (xs := tl27) hk idx26).1
theorem idx28 : E128.L110Five.Indexed 3 28 (ly28 :: tl29) :=
  (E128.L110Five.peel (x := ly27) (xs := tl28) hk idx27).1
theorem idx29 : E128.L110Five.Indexed 3 29 (ly29 :: tl30) :=
  (E128.L110Five.peel (x := ly28) (xs := tl29) hk idx28).1
theorem idx30 : E128.L110Five.Indexed 3 30 (ly30 :: tl31) :=
  (E128.L110Five.peel (x := ly29) (xs := tl30) hk idx29).1
theorem idx31 : E128.L110Five.Indexed 3 31 (ly31 :: tl32) :=
  (E128.L110Five.peel (x := ly30) (xs := tl31) hk idx30).1
theorem idx32 : E128.L110Five.Indexed 3 32 (ly32 :: tl33) :=
  (E128.L110Five.peel (x := ly31) (xs := tl32) hk idx31).1
theorem idx33 : E128.L110Five.Indexed 3 33 (ly33 :: tl34) :=
  (E128.L110Five.peel (x := ly32) (xs := tl33) hk idx32).1
theorem idx34 : E128.L110Five.Indexed 3 34 (ly34 :: tl35) :=
  (E128.L110Five.peel (x := ly33) (xs := tl34) hk idx33).1
theorem idx35 : E128.L110Five.Indexed 3 35 (ly35 :: tl36) :=
  (E128.L110Five.peel (x := ly34) (xs := tl35) hk idx34).1
theorem idx36 : E128.L110Five.Indexed 3 36 (ly36 :: tl37) :=
  (E128.L110Five.peel (x := ly35) (xs := tl36) hk idx35).1
theorem idx37 : E128.L110Five.Indexed 3 37 (ly37 :: tl38) :=
  (E128.L110Five.peel (x := ly36) (xs := tl37) hk idx36).1
theorem idx38 : E128.L110Five.Indexed 3 38 (ly38 :: tl39) :=
  (E128.L110Five.peel (x := ly37) (xs := tl38) hk idx37).1
theorem idx39 : E128.L110Five.Indexed 3 39 (ly39 :: tl40) :=
  (E128.L110Five.peel (x := ly38) (xs := tl39) hk idx38).1
theorem idx40 : E128.L110Five.Indexed 3 40 (ly40 :: tl41) :=
  (E128.L110Five.peel (x := ly39) (xs := tl40) hk idx39).1
theorem idx41 : E128.L110Five.Indexed 3 41 (ly41 :: tl42) :=
  (E128.L110Five.peel (x := ly40) (xs := tl41) hk idx40).1
theorem idx42 : E128.L110Five.Indexed 3 42 (ly42 :: tl43) :=
  (E128.L110Five.peel (x := ly41) (xs := tl42) hk idx41).1
theorem idx43 : E128.L110Five.Indexed 3 43 (ly43 :: tl44) :=
  (E128.L110Five.peel (x := ly42) (xs := tl43) hk idx42).1
theorem idx44 : E128.L110Five.Indexed 3 44 (ly44 :: tl45) :=
  (E128.L110Five.peel (x := ly43) (xs := tl44) hk idx43).1
theorem idx45 : E128.L110Five.Indexed 3 45 (ly45 :: tl46) :=
  (E128.L110Five.peel (x := ly44) (xs := tl45) hk idx44).1
theorem idx46 : E128.L110Five.Indexed 3 46 (ly46 :: tl47) :=
  (E128.L110Five.peel (x := ly45) (xs := tl46) hk idx45).1
theorem idx47 : E128.L110Five.Indexed 3 47 (ly47 :: tl48) :=
  (E128.L110Five.peel (x := ly46) (xs := tl47) hk idx46).1
theorem idx48 : E128.L110Five.Indexed 3 48 (ly48 :: tl49) :=
  (E128.L110Five.peel (x := ly47) (xs := tl48) hk idx47).1
theorem idx49 : E128.L110Five.Indexed 3 49 (ly49 :: tl50) :=
  (E128.L110Five.peel (x := ly48) (xs := tl49) hk idx48).1
theorem idx50 : E128.L110Five.Indexed 3 50 (ly50 :: tl51) :=
  (E128.L110Five.peel (x := ly49) (xs := tl50) hk idx49).1
theorem idx51 : E128.L110Five.Indexed 3 51 (ly51 :: tl52) :=
  (E128.L110Five.peel (x := ly50) (xs := tl51) hk idx50).1
theorem idx52 : E128.L110Five.Indexed 3 52 (ly52 :: tl53) :=
  (E128.L110Five.peel (x := ly51) (xs := tl52) hk idx51).1
theorem idx53 : E128.L110Five.Indexed 3 53 (ly53 :: tl54) :=
  (E128.L110Five.peel (x := ly52) (xs := tl53) hk idx52).1
theorem idx54 : E128.L110Five.Indexed 3 54 (ly54 :: tl55) :=
  (E128.L110Five.peel (x := ly53) (xs := tl54) hk idx53).1
theorem idx55 : E128.L110Five.Indexed 3 55 (ly55 :: tl56) :=
  (E128.L110Five.peel (x := ly54) (xs := tl55) hk idx54).1
theorem idx56 : E128.L110Five.Indexed 3 56 (ly56 :: tl57) :=
  (E128.L110Five.peel (x := ly55) (xs := tl56) hk idx55).1
theorem idx57 : E128.L110Five.Indexed 3 57 (ly57 :: tl58) :=
  (E128.L110Five.peel (x := ly56) (xs := tl57) hk idx56).1
theorem idx58 : E128.L110Five.Indexed 3 58 (ly58 :: tl59) :=
  (E128.L110Five.peel (x := ly57) (xs := tl58) hk idx57).1
theorem idx59 : E128.L110Five.Indexed 3 59 (ly59 :: tl60) :=
  (E128.L110Five.peel (x := ly58) (xs := tl59) hk idx58).1
theorem idx60 : E128.L110Five.Indexed 3 60 (ly60 :: tl61) :=
  (E128.L110Five.peel (x := ly59) (xs := tl60) hk idx59).1
theorem idx61 : E128.L110Five.Indexed 3 61 (ly61 :: tl62) :=
  (E128.L110Five.peel (x := ly60) (xs := tl61) hk idx60).1
theorem idx62 : E128.L110Five.Indexed 3 62 (ly62 :: tl63) :=
  (E128.L110Five.peel (x := ly61) (xs := tl62) hk idx61).1
theorem idx63 : E128.L110Five.Indexed 3 63 (ly63 :: tl64) :=
  (E128.L110Five.peel (x := ly62) (xs := tl63) hk idx62).1
theorem idx64 : E128.L110Five.Indexed 3 64 (ly64 :: tl65) :=
  (E128.L110Five.peel (x := ly63) (xs := tl64) hk idx63).1
theorem idx65 : E128.L110Five.Indexed 3 65 (ly65 :: tl66) :=
  (E128.L110Five.peel (x := ly64) (xs := tl65) hk idx64).1
theorem idx66 : E128.L110Five.Indexed 3 66 (ly66 :: tl67) :=
  (E128.L110Five.peel (x := ly65) (xs := tl66) hk idx65).1
theorem idx67 : E128.L110Five.Indexed 3 67 (ly67 :: tl68) :=
  (E128.L110Five.peel (x := ly66) (xs := tl67) hk idx66).1
theorem idx68 : E128.L110Five.Indexed 3 68 (ly68 :: tl69) :=
  (E128.L110Five.peel (x := ly67) (xs := tl68) hk idx67).1
theorem idx69 : E128.L110Five.Indexed 3 69 (ly69 :: tl70) :=
  (E128.L110Five.peel (x := ly68) (xs := tl69) hk idx68).1
theorem idx70 : E128.L110Five.Indexed 3 70 (ly70 :: tl71) :=
  (E128.L110Five.peel (x := ly69) (xs := tl70) hk idx69).1
theorem idx71 : E128.L110Five.Indexed 3 71 (ly71 :: tl72) :=
  (E128.L110Five.peel (x := ly70) (xs := tl71) hk idx70).1
theorem idx72 : E128.L110Five.Indexed 3 72 (ly72 :: tl73) :=
  (E128.L110Five.peel (x := ly71) (xs := tl72) hk idx71).1
theorem idx73 : E128.L110Five.Indexed 3 73 (ly73 :: tl74) :=
  (E128.L110Five.peel (x := ly72) (xs := tl73) hk idx72).1
theorem idx74 : E128.L110Five.Indexed 3 74 (ly74 :: tl75) :=
  (E128.L110Five.peel (x := ly73) (xs := tl74) hk idx73).1
theorem idx75 : E128.L110Five.Indexed 3 75 (ly75 :: tl76) :=
  (E128.L110Five.peel (x := ly74) (xs := tl75) hk idx74).1
theorem idx76 : E128.L110Five.Indexed 3 76 (ly76 :: tl77) :=
  (E128.L110Five.peel (x := ly75) (xs := tl76) hk idx75).1
theorem idx77 : E128.L110Five.Indexed 3 77 (ly77 :: tl78) :=
  (E128.L110Five.peel (x := ly76) (xs := tl77) hk idx76).1
theorem idx78 : E128.L110Five.Indexed 3 78 (ly78 :: tl79) :=
  (E128.L110Five.peel (x := ly77) (xs := tl78) hk idx77).1
theorem idx79 : E128.L110Five.Indexed 3 79 (ly79 :: tl80) :=
  (E128.L110Five.peel (x := ly78) (xs := tl79) hk idx78).1
theorem idx80 : E128.L110Five.Indexed 3 80 (ly80 :: tl81) :=
  (E128.L110Five.peel (x := ly79) (xs := tl80) hk idx79).1
theorem idx81 : E128.L110Five.Indexed 3 81 (ly81 :: tl82) :=
  (E128.L110Five.peel (x := ly80) (xs := tl81) hk idx80).1
theorem idx82 : E128.L110Five.Indexed 3 82 (ly82 :: tl83) :=
  (E128.L110Five.peel (x := ly81) (xs := tl82) hk idx81).1
theorem idx83 : E128.L110Five.Indexed 3 83 (ly83 :: tl84) :=
  (E128.L110Five.peel (x := ly82) (xs := tl83) hk idx82).1
theorem idx84 : E128.L110Five.Indexed 3 84 (ly84 :: tl85) :=
  (E128.L110Five.peel (x := ly83) (xs := tl84) hk idx83).1
theorem idx85 : E128.L110Five.Indexed 3 85 (ly85 :: tl86) :=
  (E128.L110Five.peel (x := ly84) (xs := tl85) hk idx84).1
theorem idx86 : E128.L110Five.Indexed 3 86 (ly86 :: tl87) :=
  (E128.L110Five.peel (x := ly85) (xs := tl86) hk idx85).1
theorem idx87 : E128.L110Five.Indexed 3 87 (ly87 :: tl88) :=
  (E128.L110Five.peel (x := ly86) (xs := tl87) hk idx86).1
theorem idx88 : E128.L110Five.Indexed 3 88 (ly88 :: tl89) :=
  (E128.L110Five.peel (x := ly87) (xs := tl88) hk idx87).1
theorem idx89 : E128.L110Five.Indexed 3 89 (ly89 :: tl90) :=
  (E128.L110Five.peel (x := ly88) (xs := tl89) hk idx88).1
theorem idx90 : E128.L110Five.Indexed 3 90 (ly90 :: tl91) :=
  (E128.L110Five.peel (x := ly89) (xs := tl90) hk idx89).1
theorem idx91 : E128.L110Five.Indexed 3 91 (ly91 :: tl92) :=
  (E128.L110Five.peel (x := ly90) (xs := tl91) hk idx90).1
theorem idx92 : E128.L110Five.Indexed 3 92 (ly92 :: tl93) :=
  (E128.L110Five.peel (x := ly91) (xs := tl92) hk idx91).1
theorem idx93 : E128.L110Five.Indexed 3 93 (ly93 :: tl94) :=
  (E128.L110Five.peel (x := ly92) (xs := tl93) hk idx92).1
theorem idx94 : E128.L110Five.Indexed 3 94 (ly94 :: tl95) :=
  (E128.L110Five.peel (x := ly93) (xs := tl94) hk idx93).1
theorem idx95 : E128.L110Five.Indexed 3 95 (ly95 :: tl96) :=
  (E128.L110Five.peel (x := ly94) (xs := tl95) hk idx94).1
theorem idx96 : E128.L110Five.Indexed 3 96 (ly96 :: tl97) :=
  (E128.L110Five.peel (x := ly95) (xs := tl96) hk idx95).1
theorem idx97 : E128.L110Five.Indexed 3 97 (ly97 :: tl98) :=
  (E128.L110Five.peel (x := ly96) (xs := tl97) hk idx96).1
theorem idx98 : E128.L110Five.Indexed 3 98 (ly98 :: tl99) :=
  (E128.L110Five.peel (x := ly97) (xs := tl98) hk idx97).1
theorem idx99 : E128.L110Five.Indexed 3 99 (ly99 :: tl100) :=
  (E128.L110Five.peel (x := ly98) (xs := tl99) hk idx98).1
theorem idx100 : E128.L110Five.Indexed 3 100 (ly100 :: tl101) :=
  (E128.L110Five.peel (x := ly99) (xs := tl100) hk idx99).1
theorem idx101 : E128.L110Five.Indexed 3 101 (ly101 :: tl102) :=
  (E128.L110Five.peel (x := ly100) (xs := tl101) hk idx100).1
theorem idx102 : E128.L110Five.Indexed 3 102 (ly102 :: tl103) :=
  (E128.L110Five.peel (x := ly101) (xs := tl102) hk idx101).1
theorem idx103 : E128.L110Five.Indexed 3 103 (ly103 :: tl104) :=
  (E128.L110Five.peel (x := ly102) (xs := tl103) hk idx102).1
theorem idx104 : E128.L110Five.Indexed 3 104 (ly104 :: tl105) :=
  (E128.L110Five.peel (x := ly103) (xs := tl104) hk idx103).1
theorem idx105 : E128.L110Five.Indexed 3 105 (ly105 :: tl106) :=
  (E128.L110Five.peel (x := ly104) (xs := tl105) hk idx104).1
theorem idx106 : E128.L110Five.Indexed 3 106 (ly106 :: tl107) :=
  (E128.L110Five.peel (x := ly105) (xs := tl106) hk idx105).1
theorem idx107 : E128.L110Five.Indexed 3 107 (ly107 :: tl108) :=
  (E128.L110Five.peel (x := ly106) (xs := tl107) hk idx106).1
theorem idx108 : E128.L110Five.Indexed 3 108 (ly108 :: tl109) :=
  (E128.L110Five.peel (x := ly107) (xs := tl108) hk idx107).1
theorem idx109 : E128.L110Five.Indexed 3 109 (ly109 :: tl110) :=
  (E128.L110Five.peel (x := ly108) (xs := tl109) hk idx108).1
theorem idx110 : E128.L110Five.Indexed 3 110 (ly110 :: tl111) :=
  (E128.L110Five.peel (x := ly109) (xs := tl110) hk idx109).1
theorem idx111 : E128.L110Five.Indexed 3 111 (ly111 :: tl112) :=
  (E128.L110Five.peel (x := ly110) (xs := tl111) hk idx110).1
theorem idx112 : E128.L110Five.Indexed 3 112 (ly112 :: tl113) :=
  (E128.L110Five.peel (x := ly111) (xs := tl112) hk idx111).1
theorem idx113 : E128.L110Five.Indexed 3 113 (ly113 :: tl114) :=
  (E128.L110Five.peel (x := ly112) (xs := tl113) hk idx112).1
theorem idx114 : E128.L110Five.Indexed 3 114 (ly114 :: tl115) :=
  (E128.L110Five.peel (x := ly113) (xs := tl114) hk idx113).1
theorem idx115 : E128.L110Five.Indexed 3 115 (ly115 :: tl116) :=
  (E128.L110Five.peel (x := ly114) (xs := tl115) hk idx114).1
theorem idx116 : E128.L110Five.Indexed 3 116 (ly116 :: tl117) :=
  (E128.L110Five.peel (x := ly115) (xs := tl116) hk idx115).1
theorem idx117 : E128.L110Five.Indexed 3 117 (ly117 :: tl118) :=
  (E128.L110Five.peel (x := ly116) (xs := tl117) hk idx116).1
theorem idx118 : E128.L110Five.Indexed 3 118 (ly118 :: tl119) :=
  (E128.L110Five.peel (x := ly117) (xs := tl118) hk idx117).1
theorem idx119 : E128.L110Five.Indexed 3 119 (ly119 :: tl120) :=
  (E128.L110Five.peel (x := ly118) (xs := tl119) hk idx118).1
theorem idx120 : E128.L110Five.Indexed 3 120 (ly120 :: tl121) :=
  (E128.L110Five.peel (x := ly119) (xs := tl120) hk idx119).1
theorem idx121 : E128.L110Five.Indexed 3 121 (ly121 :: tl122) :=
  (E128.L110Five.peel (x := ly120) (xs := tl121) hk idx120).1
theorem idx122 : E128.L110Five.Indexed 3 122 (ly122 :: tl123) :=
  (E128.L110Five.peel (x := ly121) (xs := tl122) hk idx121).1
theorem idx123 : E128.L110Five.Indexed 3 123 (ly123 :: tl124) :=
  (E128.L110Five.peel (x := ly122) (xs := tl123) hk idx122).1
theorem idx124 : E128.L110Five.Indexed 3 124 (ly124 :: tl125) :=
  (E128.L110Five.peel (x := ly123) (xs := tl124) hk idx123).1
theorem idx125 : E128.L110Five.Indexed 3 125 (ly125 :: tl126) :=
  (E128.L110Five.peel (x := ly124) (xs := tl125) hk idx124).1
theorem idx126 : E128.L110Five.Indexed 3 126 (ly126 :: tl127) :=
  (E128.L110Five.peel (x := ly125) (xs := tl126) hk idx125).1
theorem idx127 : E128.L110Five.Indexed 3 127 (ly127 :: tl128) :=
  (E128.L110Five.peel (x := ly126) (xs := tl127) hk idx126).1
theorem idx128 : E128.L110Five.Indexed 3 128 (ly128 :: tl129) :=
  (E128.L110Five.peel (x := ly127) (xs := tl128) hk idx127).1
theorem idx129 : E128.L110Five.Indexed 3 129 (ly129 :: tl130) :=
  (E128.L110Five.peel (x := ly128) (xs := tl129) hk idx128).1
theorem idx130 : E128.L110Five.Indexed 3 130 (ly130 :: tl131) :=
  (E128.L110Five.peel (x := ly129) (xs := tl130) hk idx129).1
theorem idx131 : E128.L110Five.Indexed 3 131 (ly131 :: tl132) :=
  (E128.L110Five.peel (x := ly130) (xs := tl131) hk idx130).1
theorem idx132 : E128.L110Five.Indexed 3 132 (ly132 :: tl133) :=
  (E128.L110Five.peel (x := ly131) (xs := tl132) hk idx131).1

#print axioms tabOK
#print axioms idx132
end
end E128.HF3.K3
