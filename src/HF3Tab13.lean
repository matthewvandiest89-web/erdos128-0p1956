import HF3T13x0
import HF3T13x1

namespace E128.HF3.K13
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def tab : List (List Cell) := [row0, row1, row2, [], row4, row5, [], [], row8, [], row10, [], row12, [], [], [], row16, row17, row18, [], row20, row21, [], [], row24, [], row26, [], row28, [], [], [], row32, row33, row34, [], row36, row37, [], [], row40, [], row42, [], row44, [], [], [], row48, row49, row50, [], row52, row53, [], [], row56, [], row58, [], row60]

theorem tabOK : TabOK ctx tab := by
  unfold tab
  exact tab_cons row0_ok (tab_cons row1_ok (tab_cons row2_ok (tab_cons (r := []) rfl (tab_cons row4_ok (tab_cons row5_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row8_ok (tab_cons (r := []) rfl (tab_cons row10_ok (tab_cons (r := []) rfl (tab_cons row12_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row16_ok (tab_cons row17_ok (tab_cons row18_ok (tab_cons (r := []) rfl (tab_cons row20_ok (tab_cons row21_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row24_ok (tab_cons (r := []) rfl (tab_cons row26_ok (tab_cons (r := []) rfl (tab_cons row28_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row32_ok (tab_cons row33_ok (tab_cons row34_ok (tab_cons (r := []) rfl (tab_cons row36_ok (tab_cons row37_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row40_ok (tab_cons (r := []) rfl (tab_cons row42_ok (tab_cons (r := []) rfl (tab_cons row44_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row48_ok (tab_cons row49_ok (tab_cons row50_ok (tab_cons (r := []) rfl (tab_cons row52_ok (tab_cons row53_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row56_ok (tab_cons (r := []) rfl (tab_cons row58_ok (tab_cons (r := []) rfl (tab_cons row60_ok (tab_nil ctx)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def ly0 : Ly := blk 32 [32, 64]
def ly1 : Ly := blk 1056 [1056, 1088]
def ly2 : Ly := blk 128 [128, 256]
def ly3 : Ly := blk 1152 [1152, 1280]
def ly4 : Ly := blk 160 [160, 320]
def ly5 : Ly := blk 1184 [1184, 1344]
def ly6 : Ly := blk 544 [544, 576]
def ly7 : Ly := blk 1568 [1568, 1600]
def ly8 : Ly := blk 640 [640, 768]
def ly9 : Ly := blk 1664 [1664, 1792]
def ly10 : Ly := blk 672 [672, 832]
def ly11 : Ly := blk 1696 [1696, 1856]
def ly12 : Ly := blk 33 [33, 66]
def ly13 : Ly := blk 129 [129, 258]
def ly14 : Ly := blk 1153 [1153, 1282]
def ly15 : Ly := blk 161 [161, 322]
def ly16 : Ly := blk 257 [130, 257]
def ly17 : Ly := blk 1281 [1154, 1281]
def ly18 : Ly := blk 321 [162, 321]
def ly19 : Ly := blk 1345 [1186, 1345]
def ly20 : Ly := blk 385 [385, 386]
def ly21 : Ly := blk 1409 [1409, 1410]
def ly22 : Ly := blk 513 [513, 514]
def ly23 : Ly := blk 1537 [1537, 1538]
def ly24 : Ly := blk 545 [545, 578]
def ly25 : Ly := blk 577 [546, 577]
def ly26 : Ly := blk 1601 [1570, 1601]
def ly27 : Ly := blk 641 [641, 770]
def ly28 : Ly := blk 1665 [1665, 1794]
def ly29 : Ly := blk 673 [673, 834]
def ly30 : Ly := blk 769 [642, 769]
def ly31 : Ly := blk 1793 [1666, 1793]
def ly32 : Ly := blk 833 [674, 833]
def ly33 : Ly := blk 1857 [1698, 1857]
def ly34 : Ly := blk 897 [897, 898]
def ly35 : Ly := blk 1921 [1921, 1922]
def ly36 : Ly := blk 132 [132, 264]
def ly37 : Ly := blk 164 [164, 328]
def ly38 : Ly := blk 324 [261, 324]
def ly39 : Ly := blk 1348 [1285, 1348]
def ly40 : Ly := blk 388 [388, 392]
def ly41 : Ly := blk 516 [516, 520]
def ly42 : Ly := blk 1540 [1540, 1544]
def ly43 : Ly := blk 548 [548, 584]
def ly44 : Ly := blk 1572 [1572, 1608]
def ly45 : Ly := blk 580 [552, 580]
def ly46 : Ly := blk 1604 [1576, 1604]
def ly47 : Ly := blk 644 [644, 776]
def ly48 : Ly := blk 676 [676, 840]
def ly49 : Ly := blk 772 [648, 772]
def ly50 : Ly := blk 1796 [1672, 1796]
def ly51 : Ly := blk 836 [680, 836]
def ly52 : Ly := blk 1860 [1704, 1860]
def ly53 : Ly := blk 900 [900, 904]
def ly54 : Ly := blk 165 [165, 330]
def ly55 : Ly := blk 389 [389, 394]
def ly56 : Ly := blk 517 [517, 522]
def ly57 : Ly := blk 1541 [1541, 1546]
def ly58 : Ly := blk 549 [549, 586]
def ly59 : Ly := blk 581 [554, 581]
def ly60 : Ly := blk 1605 [1578, 1605]
def ly61 : Ly := blk 645 [645, 778]
def ly62 : Ly := blk 677 [677, 842]
def ly63 : Ly := blk 773 [650, 773]
def ly64 : Ly := blk 1797 [1674, 1797]
def ly65 : Ly := blk 837 [682, 837]
def ly66 : Ly := blk 1861 [1706, 1861]
def ly67 : Ly := blk 901 [901, 906]
def ly68 : Ly := blk 556 [556, 588]
def ly69 : Ly := blk 1580 [1580, 1612]
def ly70 : Ly := blk 652 [652, 780]
def ly71 : Ly := blk 684 [684, 844]
def ly72 : Ly := blk 560 [560, 592]
def ly73 : Ly := blk 656 [656, 784]
def ly74 : Ly := blk 688 [688, 848]
def ly75 : Ly := blk 561 [561, 594]
def ly76 : Ly := blk 657 [657, 786]
def ly77 : Ly := blk 689 [689, 850]
def ly78 : Ly := blk 785 [658, 785]
def ly79 : Ly := blk 849 [690, 849]
def ly80 : Ly := blk 913 [913, 914]
def ly81 : Ly := blk 660 [660, 792]
def ly82 : Ly := blk 692 [692, 856]
def ly83 : Ly := blk 852 [789, 852]
def ly84 : Ly := blk 916 [916, 920]
def ly85 : Ly := blk 693 [693, 858]
def ly86 : Ly := blk 917 [917, 922]
def ly87 : Ly := blk 0 [0]
def ly88 : Ly := blk 1024 [1024]
def ly89 : Ly := blk 384 [384]
def ly90 : Ly := blk 1408 [1408]
def ly91 : Ly := blk 512 [512]
def ly92 : Ly := blk 1536 [1536]
def ly93 : Ly := blk 896 [896]
def ly94 : Ly := blk 1920 [1920]
def ly95 : Ly := blk 65 [65]
def ly96 : Ly := blk 1089 [1089]
def ly97 : Ly := blk 260 [260]
def ly98 : Ly := blk 1284 [1284]
def ly99 : Ly := blk 325 [325]
def ly100 : Ly := blk 1349 [1349]
def ly101 : Ly := blk 396 [396]
def ly102 : Ly := blk 524 [524]
def ly103 : Ly := blk 1548 [1548]
def ly104 : Ly := blk 908 [908]
def ly105 : Ly := blk 528 [528]
def ly106 : Ly := blk 912 [912]
def ly107 : Ly := blk 593 [593]
def ly108 : Ly := blk 788 [788]
def ly109 : Ly := blk 853 [853]
def ly110 : Ly := blk 924 [924]

def tl111 : List Ly := []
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
theorem valid : (E128.L110Five.rows tl0).all (E128.L55Five.allowed 13) = true := by decide +kernel
theorem covers : (E128.L38Five.pairs 13).all (fun p => decide (p ∈ E128.L110Five.rows tl0)) = true := by
  decide +kernel
theorem sorted : E128.L110Five.sortedAt 13 0 tl0 = true := by decide +kernel
theorem heads : ((ly0 :: tl1).map E128.L110Five.Layer.a).Nodup := by decide +kernel

theorem idx0 : E128.L110Five.Indexed 13 0 (ly0 :: tl1) :=
  E128.L110Five.start distinct valid covers sorted
theorem idx1 : E128.L110Five.Indexed 13 1 (ly1 :: tl2) :=
  (E128.L110Five.peel (x := ly0) (xs := tl1) hk idx0).1
theorem idx2 : E128.L110Five.Indexed 13 2 (ly2 :: tl3) :=
  (E128.L110Five.peel (x := ly1) (xs := tl2) hk idx1).1
theorem idx3 : E128.L110Five.Indexed 13 3 (ly3 :: tl4) :=
  (E128.L110Five.peel (x := ly2) (xs := tl3) hk idx2).1
theorem idx4 : E128.L110Five.Indexed 13 4 (ly4 :: tl5) :=
  (E128.L110Five.peel (x := ly3) (xs := tl4) hk idx3).1
theorem idx5 : E128.L110Five.Indexed 13 5 (ly5 :: tl6) :=
  (E128.L110Five.peel (x := ly4) (xs := tl5) hk idx4).1
theorem idx6 : E128.L110Five.Indexed 13 6 (ly6 :: tl7) :=
  (E128.L110Five.peel (x := ly5) (xs := tl6) hk idx5).1
theorem idx7 : E128.L110Five.Indexed 13 7 (ly7 :: tl8) :=
  (E128.L110Five.peel (x := ly6) (xs := tl7) hk idx6).1
theorem idx8 : E128.L110Five.Indexed 13 8 (ly8 :: tl9) :=
  (E128.L110Five.peel (x := ly7) (xs := tl8) hk idx7).1
theorem idx9 : E128.L110Five.Indexed 13 9 (ly9 :: tl10) :=
  (E128.L110Five.peel (x := ly8) (xs := tl9) hk idx8).1
theorem idx10 : E128.L110Five.Indexed 13 10 (ly10 :: tl11) :=
  (E128.L110Five.peel (x := ly9) (xs := tl10) hk idx9).1
theorem idx11 : E128.L110Five.Indexed 13 11 (ly11 :: tl12) :=
  (E128.L110Five.peel (x := ly10) (xs := tl11) hk idx10).1
theorem idx12 : E128.L110Five.Indexed 13 12 (ly12 :: tl13) :=
  (E128.L110Five.peel (x := ly11) (xs := tl12) hk idx11).1
theorem idx13 : E128.L110Five.Indexed 13 13 (ly13 :: tl14) :=
  (E128.L110Five.peel (x := ly12) (xs := tl13) hk idx12).1
theorem idx14 : E128.L110Five.Indexed 13 14 (ly14 :: tl15) :=
  (E128.L110Five.peel (x := ly13) (xs := tl14) hk idx13).1
theorem idx15 : E128.L110Five.Indexed 13 15 (ly15 :: tl16) :=
  (E128.L110Five.peel (x := ly14) (xs := tl15) hk idx14).1
theorem idx16 : E128.L110Five.Indexed 13 16 (ly16 :: tl17) :=
  (E128.L110Five.peel (x := ly15) (xs := tl16) hk idx15).1
theorem idx17 : E128.L110Five.Indexed 13 17 (ly17 :: tl18) :=
  (E128.L110Five.peel (x := ly16) (xs := tl17) hk idx16).1
theorem idx18 : E128.L110Five.Indexed 13 18 (ly18 :: tl19) :=
  (E128.L110Five.peel (x := ly17) (xs := tl18) hk idx17).1
theorem idx19 : E128.L110Five.Indexed 13 19 (ly19 :: tl20) :=
  (E128.L110Five.peel (x := ly18) (xs := tl19) hk idx18).1
theorem idx20 : E128.L110Five.Indexed 13 20 (ly20 :: tl21) :=
  (E128.L110Five.peel (x := ly19) (xs := tl20) hk idx19).1
theorem idx21 : E128.L110Five.Indexed 13 21 (ly21 :: tl22) :=
  (E128.L110Five.peel (x := ly20) (xs := tl21) hk idx20).1
theorem idx22 : E128.L110Five.Indexed 13 22 (ly22 :: tl23) :=
  (E128.L110Five.peel (x := ly21) (xs := tl22) hk idx21).1
theorem idx23 : E128.L110Five.Indexed 13 23 (ly23 :: tl24) :=
  (E128.L110Five.peel (x := ly22) (xs := tl23) hk idx22).1
theorem idx24 : E128.L110Five.Indexed 13 24 (ly24 :: tl25) :=
  (E128.L110Five.peel (x := ly23) (xs := tl24) hk idx23).1
theorem idx25 : E128.L110Five.Indexed 13 25 (ly25 :: tl26) :=
  (E128.L110Five.peel (x := ly24) (xs := tl25) hk idx24).1
theorem idx26 : E128.L110Five.Indexed 13 26 (ly26 :: tl27) :=
  (E128.L110Five.peel (x := ly25) (xs := tl26) hk idx25).1
theorem idx27 : E128.L110Five.Indexed 13 27 (ly27 :: tl28) :=
  (E128.L110Five.peel (x := ly26) (xs := tl27) hk idx26).1
theorem idx28 : E128.L110Five.Indexed 13 28 (ly28 :: tl29) :=
  (E128.L110Five.peel (x := ly27) (xs := tl28) hk idx27).1
theorem idx29 : E128.L110Five.Indexed 13 29 (ly29 :: tl30) :=
  (E128.L110Five.peel (x := ly28) (xs := tl29) hk idx28).1
theorem idx30 : E128.L110Five.Indexed 13 30 (ly30 :: tl31) :=
  (E128.L110Five.peel (x := ly29) (xs := tl30) hk idx29).1
theorem idx31 : E128.L110Five.Indexed 13 31 (ly31 :: tl32) :=
  (E128.L110Five.peel (x := ly30) (xs := tl31) hk idx30).1
theorem idx32 : E128.L110Five.Indexed 13 32 (ly32 :: tl33) :=
  (E128.L110Five.peel (x := ly31) (xs := tl32) hk idx31).1
theorem idx33 : E128.L110Five.Indexed 13 33 (ly33 :: tl34) :=
  (E128.L110Five.peel (x := ly32) (xs := tl33) hk idx32).1
theorem idx34 : E128.L110Five.Indexed 13 34 (ly34 :: tl35) :=
  (E128.L110Five.peel (x := ly33) (xs := tl34) hk idx33).1
theorem idx35 : E128.L110Five.Indexed 13 35 (ly35 :: tl36) :=
  (E128.L110Five.peel (x := ly34) (xs := tl35) hk idx34).1
theorem idx36 : E128.L110Five.Indexed 13 36 (ly36 :: tl37) :=
  (E128.L110Five.peel (x := ly35) (xs := tl36) hk idx35).1
theorem idx37 : E128.L110Five.Indexed 13 37 (ly37 :: tl38) :=
  (E128.L110Five.peel (x := ly36) (xs := tl37) hk idx36).1
theorem idx38 : E128.L110Five.Indexed 13 38 (ly38 :: tl39) :=
  (E128.L110Five.peel (x := ly37) (xs := tl38) hk idx37).1
theorem idx39 : E128.L110Five.Indexed 13 39 (ly39 :: tl40) :=
  (E128.L110Five.peel (x := ly38) (xs := tl39) hk idx38).1
theorem idx40 : E128.L110Five.Indexed 13 40 (ly40 :: tl41) :=
  (E128.L110Five.peel (x := ly39) (xs := tl40) hk idx39).1
theorem idx41 : E128.L110Five.Indexed 13 41 (ly41 :: tl42) :=
  (E128.L110Five.peel (x := ly40) (xs := tl41) hk idx40).1
theorem idx42 : E128.L110Five.Indexed 13 42 (ly42 :: tl43) :=
  (E128.L110Five.peel (x := ly41) (xs := tl42) hk idx41).1
theorem idx43 : E128.L110Five.Indexed 13 43 (ly43 :: tl44) :=
  (E128.L110Five.peel (x := ly42) (xs := tl43) hk idx42).1
theorem idx44 : E128.L110Five.Indexed 13 44 (ly44 :: tl45) :=
  (E128.L110Five.peel (x := ly43) (xs := tl44) hk idx43).1
theorem idx45 : E128.L110Five.Indexed 13 45 (ly45 :: tl46) :=
  (E128.L110Five.peel (x := ly44) (xs := tl45) hk idx44).1
theorem idx46 : E128.L110Five.Indexed 13 46 (ly46 :: tl47) :=
  (E128.L110Five.peel (x := ly45) (xs := tl46) hk idx45).1
theorem idx47 : E128.L110Five.Indexed 13 47 (ly47 :: tl48) :=
  (E128.L110Five.peel (x := ly46) (xs := tl47) hk idx46).1
theorem idx48 : E128.L110Five.Indexed 13 48 (ly48 :: tl49) :=
  (E128.L110Five.peel (x := ly47) (xs := tl48) hk idx47).1
theorem idx49 : E128.L110Five.Indexed 13 49 (ly49 :: tl50) :=
  (E128.L110Five.peel (x := ly48) (xs := tl49) hk idx48).1
theorem idx50 : E128.L110Five.Indexed 13 50 (ly50 :: tl51) :=
  (E128.L110Five.peel (x := ly49) (xs := tl50) hk idx49).1
theorem idx51 : E128.L110Five.Indexed 13 51 (ly51 :: tl52) :=
  (E128.L110Five.peel (x := ly50) (xs := tl51) hk idx50).1
theorem idx52 : E128.L110Five.Indexed 13 52 (ly52 :: tl53) :=
  (E128.L110Five.peel (x := ly51) (xs := tl52) hk idx51).1
theorem idx53 : E128.L110Five.Indexed 13 53 (ly53 :: tl54) :=
  (E128.L110Five.peel (x := ly52) (xs := tl53) hk idx52).1
theorem idx54 : E128.L110Five.Indexed 13 54 (ly54 :: tl55) :=
  (E128.L110Five.peel (x := ly53) (xs := tl54) hk idx53).1
theorem idx55 : E128.L110Five.Indexed 13 55 (ly55 :: tl56) :=
  (E128.L110Five.peel (x := ly54) (xs := tl55) hk idx54).1
theorem idx56 : E128.L110Five.Indexed 13 56 (ly56 :: tl57) :=
  (E128.L110Five.peel (x := ly55) (xs := tl56) hk idx55).1
theorem idx57 : E128.L110Five.Indexed 13 57 (ly57 :: tl58) :=
  (E128.L110Five.peel (x := ly56) (xs := tl57) hk idx56).1
theorem idx58 : E128.L110Five.Indexed 13 58 (ly58 :: tl59) :=
  (E128.L110Five.peel (x := ly57) (xs := tl58) hk idx57).1
theorem idx59 : E128.L110Five.Indexed 13 59 (ly59 :: tl60) :=
  (E128.L110Five.peel (x := ly58) (xs := tl59) hk idx58).1
theorem idx60 : E128.L110Five.Indexed 13 60 (ly60 :: tl61) :=
  (E128.L110Five.peel (x := ly59) (xs := tl60) hk idx59).1
theorem idx61 : E128.L110Five.Indexed 13 61 (ly61 :: tl62) :=
  (E128.L110Five.peel (x := ly60) (xs := tl61) hk idx60).1
theorem idx62 : E128.L110Five.Indexed 13 62 (ly62 :: tl63) :=
  (E128.L110Five.peel (x := ly61) (xs := tl62) hk idx61).1
theorem idx63 : E128.L110Five.Indexed 13 63 (ly63 :: tl64) :=
  (E128.L110Five.peel (x := ly62) (xs := tl63) hk idx62).1
theorem idx64 : E128.L110Five.Indexed 13 64 (ly64 :: tl65) :=
  (E128.L110Five.peel (x := ly63) (xs := tl64) hk idx63).1
theorem idx65 : E128.L110Five.Indexed 13 65 (ly65 :: tl66) :=
  (E128.L110Five.peel (x := ly64) (xs := tl65) hk idx64).1
theorem idx66 : E128.L110Five.Indexed 13 66 (ly66 :: tl67) :=
  (E128.L110Five.peel (x := ly65) (xs := tl66) hk idx65).1
theorem idx67 : E128.L110Five.Indexed 13 67 (ly67 :: tl68) :=
  (E128.L110Five.peel (x := ly66) (xs := tl67) hk idx66).1
theorem idx68 : E128.L110Five.Indexed 13 68 (ly68 :: tl69) :=
  (E128.L110Five.peel (x := ly67) (xs := tl68) hk idx67).1
theorem idx69 : E128.L110Five.Indexed 13 69 (ly69 :: tl70) :=
  (E128.L110Five.peel (x := ly68) (xs := tl69) hk idx68).1
theorem idx70 : E128.L110Five.Indexed 13 70 (ly70 :: tl71) :=
  (E128.L110Five.peel (x := ly69) (xs := tl70) hk idx69).1
theorem idx71 : E128.L110Five.Indexed 13 71 (ly71 :: tl72) :=
  (E128.L110Five.peel (x := ly70) (xs := tl71) hk idx70).1
theorem idx72 : E128.L110Five.Indexed 13 72 (ly72 :: tl73) :=
  (E128.L110Five.peel (x := ly71) (xs := tl72) hk idx71).1
theorem idx73 : E128.L110Five.Indexed 13 73 (ly73 :: tl74) :=
  (E128.L110Five.peel (x := ly72) (xs := tl73) hk idx72).1
theorem idx74 : E128.L110Five.Indexed 13 74 (ly74 :: tl75) :=
  (E128.L110Five.peel (x := ly73) (xs := tl74) hk idx73).1
theorem idx75 : E128.L110Five.Indexed 13 75 (ly75 :: tl76) :=
  (E128.L110Five.peel (x := ly74) (xs := tl75) hk idx74).1
theorem idx76 : E128.L110Five.Indexed 13 76 (ly76 :: tl77) :=
  (E128.L110Five.peel (x := ly75) (xs := tl76) hk idx75).1
theorem idx77 : E128.L110Five.Indexed 13 77 (ly77 :: tl78) :=
  (E128.L110Five.peel (x := ly76) (xs := tl77) hk idx76).1
theorem idx78 : E128.L110Five.Indexed 13 78 (ly78 :: tl79) :=
  (E128.L110Five.peel (x := ly77) (xs := tl78) hk idx77).1
theorem idx79 : E128.L110Five.Indexed 13 79 (ly79 :: tl80) :=
  (E128.L110Five.peel (x := ly78) (xs := tl79) hk idx78).1
theorem idx80 : E128.L110Five.Indexed 13 80 (ly80 :: tl81) :=
  (E128.L110Five.peel (x := ly79) (xs := tl80) hk idx79).1
theorem idx81 : E128.L110Five.Indexed 13 81 (ly81 :: tl82) :=
  (E128.L110Five.peel (x := ly80) (xs := tl81) hk idx80).1
theorem idx82 : E128.L110Five.Indexed 13 82 (ly82 :: tl83) :=
  (E128.L110Five.peel (x := ly81) (xs := tl82) hk idx81).1
theorem idx83 : E128.L110Five.Indexed 13 83 (ly83 :: tl84) :=
  (E128.L110Five.peel (x := ly82) (xs := tl83) hk idx82).1
theorem idx84 : E128.L110Five.Indexed 13 84 (ly84 :: tl85) :=
  (E128.L110Five.peel (x := ly83) (xs := tl84) hk idx83).1
theorem idx85 : E128.L110Five.Indexed 13 85 (ly85 :: tl86) :=
  (E128.L110Five.peel (x := ly84) (xs := tl85) hk idx84).1
theorem idx86 : E128.L110Five.Indexed 13 86 (ly86 :: tl87) :=
  (E128.L110Five.peel (x := ly85) (xs := tl86) hk idx85).1
theorem idx87 : E128.L110Five.Indexed 13 87 (ly87 :: tl88) :=
  (E128.L110Five.peel (x := ly86) (xs := tl87) hk idx86).1
theorem idx88 : E128.L110Five.Indexed 13 88 (ly88 :: tl89) :=
  (E128.L110Five.peel (x := ly87) (xs := tl88) hk idx87).1
theorem idx89 : E128.L110Five.Indexed 13 89 (ly89 :: tl90) :=
  (E128.L110Five.peel (x := ly88) (xs := tl89) hk idx88).1
theorem idx90 : E128.L110Five.Indexed 13 90 (ly90 :: tl91) :=
  (E128.L110Five.peel (x := ly89) (xs := tl90) hk idx89).1
theorem idx91 : E128.L110Five.Indexed 13 91 (ly91 :: tl92) :=
  (E128.L110Five.peel (x := ly90) (xs := tl91) hk idx90).1
theorem idx92 : E128.L110Five.Indexed 13 92 (ly92 :: tl93) :=
  (E128.L110Five.peel (x := ly91) (xs := tl92) hk idx91).1
theorem idx93 : E128.L110Five.Indexed 13 93 (ly93 :: tl94) :=
  (E128.L110Five.peel (x := ly92) (xs := tl93) hk idx92).1
theorem idx94 : E128.L110Five.Indexed 13 94 (ly94 :: tl95) :=
  (E128.L110Five.peel (x := ly93) (xs := tl94) hk idx93).1
theorem idx95 : E128.L110Five.Indexed 13 95 (ly95 :: tl96) :=
  (E128.L110Five.peel (x := ly94) (xs := tl95) hk idx94).1
theorem idx96 : E128.L110Five.Indexed 13 96 (ly96 :: tl97) :=
  (E128.L110Five.peel (x := ly95) (xs := tl96) hk idx95).1
theorem idx97 : E128.L110Five.Indexed 13 97 (ly97 :: tl98) :=
  (E128.L110Five.peel (x := ly96) (xs := tl97) hk idx96).1
theorem idx98 : E128.L110Five.Indexed 13 98 (ly98 :: tl99) :=
  (E128.L110Five.peel (x := ly97) (xs := tl98) hk idx97).1
theorem idx99 : E128.L110Five.Indexed 13 99 (ly99 :: tl100) :=
  (E128.L110Five.peel (x := ly98) (xs := tl99) hk idx98).1
theorem idx100 : E128.L110Five.Indexed 13 100 (ly100 :: tl101) :=
  (E128.L110Five.peel (x := ly99) (xs := tl100) hk idx99).1
theorem idx101 : E128.L110Five.Indexed 13 101 (ly101 :: tl102) :=
  (E128.L110Five.peel (x := ly100) (xs := tl101) hk idx100).1
theorem idx102 : E128.L110Five.Indexed 13 102 (ly102 :: tl103) :=
  (E128.L110Five.peel (x := ly101) (xs := tl102) hk idx101).1
theorem idx103 : E128.L110Five.Indexed 13 103 (ly103 :: tl104) :=
  (E128.L110Five.peel (x := ly102) (xs := tl103) hk idx102).1
theorem idx104 : E128.L110Five.Indexed 13 104 (ly104 :: tl105) :=
  (E128.L110Five.peel (x := ly103) (xs := tl104) hk idx103).1
theorem idx105 : E128.L110Five.Indexed 13 105 (ly105 :: tl106) :=
  (E128.L110Five.peel (x := ly104) (xs := tl105) hk idx104).1
theorem idx106 : E128.L110Five.Indexed 13 106 (ly106 :: tl107) :=
  (E128.L110Five.peel (x := ly105) (xs := tl106) hk idx105).1
theorem idx107 : E128.L110Five.Indexed 13 107 (ly107 :: tl108) :=
  (E128.L110Five.peel (x := ly106) (xs := tl107) hk idx106).1
theorem idx108 : E128.L110Five.Indexed 13 108 (ly108 :: tl109) :=
  (E128.L110Five.peel (x := ly107) (xs := tl108) hk idx107).1
theorem idx109 : E128.L110Five.Indexed 13 109 (ly109 :: tl110) :=
  (E128.L110Five.peel (x := ly108) (xs := tl109) hk idx108).1
theorem idx110 : E128.L110Five.Indexed 13 110 (ly110 :: tl111) :=
  (E128.L110Five.peel (x := ly109) (xs := tl110) hk idx109).1

#print axioms tabOK
#print axioms idx110
end
end E128.HF3.K13
