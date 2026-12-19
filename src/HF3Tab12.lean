import HF3T12x0
import HF3T12x1

namespace E128.HF3.K12
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def tab : List (List Cell) := [row0, row1, row2, row3, row4, row5, [], [], row8, [], row10, [], row12, [], [], [], row16, row17, row18, row19, row20, row21, [], [], row24, [], row26, [], row28, [], [], [], row32, row33, row34, row35, row36, row37, [], [], row40, [], row42, [], row44, [], [], [], row48, row49, row50, row51, row52, row53, [], [], row56, [], row58, [], row60]

theorem tabOK : TabOK ctx tab := by
  unfold tab
  exact tab_cons row0_ok (tab_cons row1_ok (tab_cons row2_ok (tab_cons row3_ok (tab_cons row4_ok (tab_cons row5_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row8_ok (tab_cons (r := []) rfl (tab_cons row10_ok (tab_cons (r := []) rfl (tab_cons row12_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row16_ok (tab_cons row17_ok (tab_cons row18_ok (tab_cons row19_ok (tab_cons row20_ok (tab_cons row21_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row24_ok (tab_cons (r := []) rfl (tab_cons row26_ok (tab_cons (r := []) rfl (tab_cons row28_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row32_ok (tab_cons row33_ok (tab_cons row34_ok (tab_cons row35_ok (tab_cons row36_ok (tab_cons row37_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row40_ok (tab_cons (r := []) rfl (tab_cons row42_ok (tab_cons (r := []) rfl (tab_cons row44_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row48_ok (tab_cons row49_ok (tab_cons row50_ok (tab_cons row51_ok (tab_cons row52_ok (tab_cons row53_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row56_ok (tab_cons (r := []) rfl (tab_cons row58_ok (tab_cons (r := []) rfl (tab_cons row60_ok (tab_nil ctx)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def ly0 : Ly := blk 97 [97, 98, 161, 164, 322, 328, 388, 392]
def ly1 : Ly := blk 321 [131, 162, 259, 261, 321, 324, 385, 386]
def ly2 : Ly := blk 1345 [1155, 1186, 1283, 1285, 1345, 1348, 1409, 1410]
def ly3 : Ly := blk 577 [546, 548, 577, 584, 641, 648, 770, 772]
def ly4 : Ly := blk 1601 [1570, 1572, 1601, 1608, 1665, 1672, 1794, 1796]
def ly5 : Ly := blk 609 [609, 610, 673, 676, 834, 840, 900, 904]
def ly6 : Ly := blk 833 [612, 616, 674, 680, 833, 836, 897, 898]
def ly7 : Ly := blk 1857 [1636, 1640, 1698, 1704, 1857, 1860, 1921, 1922]
def ly8 : Ly := blk 547 [547, 549, 579, 586, 645, 652, 778, 780]
def ly9 : Ly := blk 643 [554, 556, 581, 588, 643, 650, 771, 773]
def ly10 : Ly := blk 1667 [1578, 1580, 1605, 1612, 1667, 1674, 1795, 1797]
def ly11 : Ly := blk 675 [613, 618, 675, 684, 835, 844, 901, 906]
def ly12 : Ly := blk 625 [625, 626, 689, 692, 850, 856, 916, 920]
def ly13 : Ly := blk 849 [659, 690, 787, 789, 849, 852, 913, 914]
def ly14 : Ly := blk 32 [32, 64, 128, 256]
def ly15 : Ly := blk 1056 [1056, 1088, 1152, 1280]
def ly16 : Ly := blk 96 [96, 160, 320, 384]
def ly17 : Ly := blk 1120 [1120, 1184, 1344, 1408]
def ly18 : Ly := blk 544 [544, 576, 640, 768]
def ly19 : Ly := blk 1568 [1568, 1600, 1664, 1792]
def ly20 : Ly := blk 608 [608, 672, 832, 896]
def ly21 : Ly := blk 1632 [1632, 1696, 1856, 1920]
def ly22 : Ly := blk 33 [33, 66, 132, 264]
def ly23 : Ly := blk 65 [65, 129, 258, 260]
def ly24 : Ly := blk 1089 [1089, 1153, 1282, 1284]
def ly25 : Ly := blk 513 [513, 514, 516, 520]
def ly26 : Ly := blk 1537 [1537, 1538, 1540, 1544]
def ly27 : Ly := blk 545 [545, 578, 644, 776]
def ly28 : Ly := blk 769 [552, 580, 642, 769]
def ly29 : Ly := blk 1793 [1576, 1604, 1666, 1793]
def ly30 : Ly := blk 99 [99, 165, 330, 396]
def ly31 : Ly := blk 163 [163, 323, 389, 394]
def ly32 : Ly := blk 515 [515, 517, 522, 524]
def ly33 : Ly := blk 1539 [1539, 1541, 1546, 1548]
def ly34 : Ly := blk 611 [611, 677, 842, 908]
def ly35 : Ly := blk 899 [620, 682, 837, 899]
def ly36 : Ly := blk 1923 [1644, 1706, 1861, 1923]
def ly37 : Ly := blk 560 [560, 592, 656, 784]
def ly38 : Ly := blk 624 [624, 688, 848, 912]
def ly39 : Ly := blk 561 [561, 594, 660, 792]
def ly40 : Ly := blk 593 [593, 657, 786, 788]
def ly41 : Ly := blk 627 [627, 693, 858, 924]
def ly42 : Ly := blk 691 [691, 851, 917, 922]
def ly43 : Ly := blk 257 [130, 257]
def ly44 : Ly := blk 1281 [1154, 1281]
def ly45 : Ly := blk 387 [325, 387]
def ly46 : Ly := blk 1411 [1349, 1411]
def ly47 : Ly := blk 785 [658, 785]
def ly48 : Ly := blk 915 [853, 915]
def ly49 : Ly := blk 0 [0]
def ly50 : Ly := blk 1024 [1024]
def ly51 : Ly := blk 512 [512]
def ly52 : Ly := blk 1536 [1536]
def ly53 : Ly := blk 528 [528]

def tl54 : List Ly := []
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
theorem valid : (E128.L110Five.rows tl0).all (E128.L55Five.allowed 12) = true := by decide +kernel
theorem covers : (E128.L38Five.pairs 12).all (fun p => decide (p ∈ E128.L110Five.rows tl0)) = true := by
  decide +kernel
theorem sorted : E128.L110Five.sortedAt 12 0 tl0 = true := by decide +kernel
theorem heads : ((ly0 :: tl1).map E128.L110Five.Layer.a).Nodup := by decide +kernel

theorem idx0 : E128.L110Five.Indexed 12 0 (ly0 :: tl1) :=
  E128.L110Five.start distinct valid covers sorted
theorem idx1 : E128.L110Five.Indexed 12 1 (ly1 :: tl2) :=
  (E128.L110Five.peel (x := ly0) (xs := tl1) hk idx0).1
theorem idx2 : E128.L110Five.Indexed 12 2 (ly2 :: tl3) :=
  (E128.L110Five.peel (x := ly1) (xs := tl2) hk idx1).1
theorem idx3 : E128.L110Five.Indexed 12 3 (ly3 :: tl4) :=
  (E128.L110Five.peel (x := ly2) (xs := tl3) hk idx2).1
theorem idx4 : E128.L110Five.Indexed 12 4 (ly4 :: tl5) :=
  (E128.L110Five.peel (x := ly3) (xs := tl4) hk idx3).1
theorem idx5 : E128.L110Five.Indexed 12 5 (ly5 :: tl6) :=
  (E128.L110Five.peel (x := ly4) (xs := tl5) hk idx4).1
theorem idx6 : E128.L110Five.Indexed 12 6 (ly6 :: tl7) :=
  (E128.L110Five.peel (x := ly5) (xs := tl6) hk idx5).1
theorem idx7 : E128.L110Five.Indexed 12 7 (ly7 :: tl8) :=
  (E128.L110Five.peel (x := ly6) (xs := tl7) hk idx6).1
theorem idx8 : E128.L110Five.Indexed 12 8 (ly8 :: tl9) :=
  (E128.L110Five.peel (x := ly7) (xs := tl8) hk idx7).1
theorem idx9 : E128.L110Five.Indexed 12 9 (ly9 :: tl10) :=
  (E128.L110Five.peel (x := ly8) (xs := tl9) hk idx8).1
theorem idx10 : E128.L110Five.Indexed 12 10 (ly10 :: tl11) :=
  (E128.L110Five.peel (x := ly9) (xs := tl10) hk idx9).1
theorem idx11 : E128.L110Five.Indexed 12 11 (ly11 :: tl12) :=
  (E128.L110Five.peel (x := ly10) (xs := tl11) hk idx10).1
theorem idx12 : E128.L110Five.Indexed 12 12 (ly12 :: tl13) :=
  (E128.L110Five.peel (x := ly11) (xs := tl12) hk idx11).1
theorem idx13 : E128.L110Five.Indexed 12 13 (ly13 :: tl14) :=
  (E128.L110Five.peel (x := ly12) (xs := tl13) hk idx12).1
theorem idx14 : E128.L110Five.Indexed 12 14 (ly14 :: tl15) :=
  (E128.L110Five.peel (x := ly13) (xs := tl14) hk idx13).1
theorem idx15 : E128.L110Five.Indexed 12 15 (ly15 :: tl16) :=
  (E128.L110Five.peel (x := ly14) (xs := tl15) hk idx14).1
theorem idx16 : E128.L110Five.Indexed 12 16 (ly16 :: tl17) :=
  (E128.L110Five.peel (x := ly15) (xs := tl16) hk idx15).1
theorem idx17 : E128.L110Five.Indexed 12 17 (ly17 :: tl18) :=
  (E128.L110Five.peel (x := ly16) (xs := tl17) hk idx16).1
theorem idx18 : E128.L110Five.Indexed 12 18 (ly18 :: tl19) :=
  (E128.L110Five.peel (x := ly17) (xs := tl18) hk idx17).1
theorem idx19 : E128.L110Five.Indexed 12 19 (ly19 :: tl20) :=
  (E128.L110Five.peel (x := ly18) (xs := tl19) hk idx18).1
theorem idx20 : E128.L110Five.Indexed 12 20 (ly20 :: tl21) :=
  (E128.L110Five.peel (x := ly19) (xs := tl20) hk idx19).1
theorem idx21 : E128.L110Five.Indexed 12 21 (ly21 :: tl22) :=
  (E128.L110Five.peel (x := ly20) (xs := tl21) hk idx20).1
theorem idx22 : E128.L110Five.Indexed 12 22 (ly22 :: tl23) :=
  (E128.L110Five.peel (x := ly21) (xs := tl22) hk idx21).1
theorem idx23 : E128.L110Five.Indexed 12 23 (ly23 :: tl24) :=
  (E128.L110Five.peel (x := ly22) (xs := tl23) hk idx22).1
theorem idx24 : E128.L110Five.Indexed 12 24 (ly24 :: tl25) :=
  (E128.L110Five.peel (x := ly23) (xs := tl24) hk idx23).1
theorem idx25 : E128.L110Five.Indexed 12 25 (ly25 :: tl26) :=
  (E128.L110Five.peel (x := ly24) (xs := tl25) hk idx24).1
theorem idx26 : E128.L110Five.Indexed 12 26 (ly26 :: tl27) :=
  (E128.L110Five.peel (x := ly25) (xs := tl26) hk idx25).1
theorem idx27 : E128.L110Five.Indexed 12 27 (ly27 :: tl28) :=
  (E128.L110Five.peel (x := ly26) (xs := tl27) hk idx26).1
theorem idx28 : E128.L110Five.Indexed 12 28 (ly28 :: tl29) :=
  (E128.L110Five.peel (x := ly27) (xs := tl28) hk idx27).1
theorem idx29 : E128.L110Five.Indexed 12 29 (ly29 :: tl30) :=
  (E128.L110Five.peel (x := ly28) (xs := tl29) hk idx28).1
theorem idx30 : E128.L110Five.Indexed 12 30 (ly30 :: tl31) :=
  (E128.L110Five.peel (x := ly29) (xs := tl30) hk idx29).1
theorem idx31 : E128.L110Five.Indexed 12 31 (ly31 :: tl32) :=
  (E128.L110Five.peel (x := ly30) (xs := tl31) hk idx30).1
theorem idx32 : E128.L110Five.Indexed 12 32 (ly32 :: tl33) :=
  (E128.L110Five.peel (x := ly31) (xs := tl32) hk idx31).1
theorem idx33 : E128.L110Five.Indexed 12 33 (ly33 :: tl34) :=
  (E128.L110Five.peel (x := ly32) (xs := tl33) hk idx32).1
theorem idx34 : E128.L110Five.Indexed 12 34 (ly34 :: tl35) :=
  (E128.L110Five.peel (x := ly33) (xs := tl34) hk idx33).1
theorem idx35 : E128.L110Five.Indexed 12 35 (ly35 :: tl36) :=
  (E128.L110Five.peel (x := ly34) (xs := tl35) hk idx34).1
theorem idx36 : E128.L110Five.Indexed 12 36 (ly36 :: tl37) :=
  (E128.L110Five.peel (x := ly35) (xs := tl36) hk idx35).1
theorem idx37 : E128.L110Five.Indexed 12 37 (ly37 :: tl38) :=
  (E128.L110Five.peel (x := ly36) (xs := tl37) hk idx36).1
theorem idx38 : E128.L110Five.Indexed 12 38 (ly38 :: tl39) :=
  (E128.L110Five.peel (x := ly37) (xs := tl38) hk idx37).1
theorem idx39 : E128.L110Five.Indexed 12 39 (ly39 :: tl40) :=
  (E128.L110Five.peel (x := ly38) (xs := tl39) hk idx38).1
theorem idx40 : E128.L110Five.Indexed 12 40 (ly40 :: tl41) :=
  (E128.L110Five.peel (x := ly39) (xs := tl40) hk idx39).1
theorem idx41 : E128.L110Five.Indexed 12 41 (ly41 :: tl42) :=
  (E128.L110Five.peel (x := ly40) (xs := tl41) hk idx40).1
theorem idx42 : E128.L110Five.Indexed 12 42 (ly42 :: tl43) :=
  (E128.L110Five.peel (x := ly41) (xs := tl42) hk idx41).1
theorem idx43 : E128.L110Five.Indexed 12 43 (ly43 :: tl44) :=
  (E128.L110Five.peel (x := ly42) (xs := tl43) hk idx42).1
theorem idx44 : E128.L110Five.Indexed 12 44 (ly44 :: tl45) :=
  (E128.L110Five.peel (x := ly43) (xs := tl44) hk idx43).1
theorem idx45 : E128.L110Five.Indexed 12 45 (ly45 :: tl46) :=
  (E128.L110Five.peel (x := ly44) (xs := tl45) hk idx44).1
theorem idx46 : E128.L110Five.Indexed 12 46 (ly46 :: tl47) :=
  (E128.L110Five.peel (x := ly45) (xs := tl46) hk idx45).1
theorem idx47 : E128.L110Five.Indexed 12 47 (ly47 :: tl48) :=
  (E128.L110Five.peel (x := ly46) (xs := tl47) hk idx46).1
theorem idx48 : E128.L110Five.Indexed 12 48 (ly48 :: tl49) :=
  (E128.L110Five.peel (x := ly47) (xs := tl48) hk idx47).1
theorem idx49 : E128.L110Five.Indexed 12 49 (ly49 :: tl50) :=
  (E128.L110Five.peel (x := ly48) (xs := tl49) hk idx48).1
theorem idx50 : E128.L110Five.Indexed 12 50 (ly50 :: tl51) :=
  (E128.L110Five.peel (x := ly49) (xs := tl50) hk idx49).1
theorem idx51 : E128.L110Five.Indexed 12 51 (ly51 :: tl52) :=
  (E128.L110Five.peel (x := ly50) (xs := tl51) hk idx50).1
theorem idx52 : E128.L110Five.Indexed 12 52 (ly52 :: tl53) :=
  (E128.L110Five.peel (x := ly51) (xs := tl52) hk idx51).1
theorem idx53 : E128.L110Five.Indexed 12 53 (ly53 :: tl54) :=
  (E128.L110Five.peel (x := ly52) (xs := tl53) hk idx52).1

#print axioms tabOK
#print axioms idx53
end
end E128.HF3.K12
