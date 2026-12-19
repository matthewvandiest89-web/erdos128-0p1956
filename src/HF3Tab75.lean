import HF3T75x0

namespace E128.HF3.K75
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def tab : List (List Cell) := [row0, row1, row2, [], row4, [], row6, [], row8, [], row10, [], row12, [], row14, [], row16, [], row18, [], row20, [], row22, [], row24, [], row26, [], row28, [], row30, [], row32, row33, row34, [], row36, [], row38, [], row40, [], row42, [], row44, [], row46, [], row48, [], row50, [], row52, [], row54, [], row56, [], row58, [], row60, [], row62]

theorem tabOK : TabOK ctx tab := by
  unfold tab
  exact tab_cons row0_ok (tab_cons row1_ok (tab_cons row2_ok (tab_cons (r := []) rfl (tab_cons row4_ok (tab_cons (r := []) rfl (tab_cons row6_ok (tab_cons (r := []) rfl (tab_cons row8_ok (tab_cons (r := []) rfl (tab_cons row10_ok (tab_cons (r := []) rfl (tab_cons row12_ok (tab_cons (r := []) rfl (tab_cons row14_ok (tab_cons (r := []) rfl (tab_cons row16_ok (tab_cons (r := []) rfl (tab_cons row18_ok (tab_cons (r := []) rfl (tab_cons row20_ok (tab_cons (r := []) rfl (tab_cons row22_ok (tab_cons (r := []) rfl (tab_cons row24_ok (tab_cons (r := []) rfl (tab_cons row26_ok (tab_cons (r := []) rfl (tab_cons row28_ok (tab_cons (r := []) rfl (tab_cons row30_ok (tab_cons (r := []) rfl (tab_cons row32_ok (tab_cons row33_ok (tab_cons row34_ok (tab_cons (r := []) rfl (tab_cons row36_ok (tab_cons (r := []) rfl (tab_cons row38_ok (tab_cons (r := []) rfl (tab_cons row40_ok (tab_cons (r := []) rfl (tab_cons row42_ok (tab_cons (r := []) rfl (tab_cons row44_ok (tab_cons (r := []) rfl (tab_cons row46_ok (tab_cons (r := []) rfl (tab_cons row48_ok (tab_cons (r := []) rfl (tab_cons row50_ok (tab_cons (r := []) rfl (tab_cons row52_ok (tab_cons (r := []) rfl (tab_cons row54_ok (tab_cons (r := []) rfl (tab_cons row56_ok (tab_cons (r := []) rfl (tab_cons row58_ok (tab_cons (r := []) rfl (tab_cons row60_ok (tab_cons (r := []) rfl (tab_cons row62_ok (tab_nil ctx)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def ly0 : Ly := blk 194 [194, 196, 322, 328, 388, 392, 578, 592, 644, 656, 776, 784]
def ly1 : Ly := blk 386 [262, 324, 386, 518, 522, 524, 580, 584, 642, 648, 770, 772]
def ly2 : Ly := blk 1410 [1286, 1348, 1410, 1542, 1546, 1548, 1604, 1608, 1666, 1672, 1794, 1796]
def ly3 : Ly := blk 450 [450, 452, 456, 706, 708, 720, 834, 840, 848, 900, 904, 912]
def ly4 : Ly := blk 326 [326, 390, 394, 582, 586, 646, 652, 658, 778, 780, 786, 788]
def ly5 : Ly := blk 454 [454, 458, 460, 710, 722, 724, 842, 850, 856, 908, 916, 920]
def ly6 : Ly := blk 838 [590, 654, 714, 716, 782, 790, 838, 844, 852, 902, 906, 914]
def ly7 : Ly := blk 192 [192, 320, 384, 576, 640, 768]
def ly8 : Ly := blk 1216 [1216, 1344, 1408, 1600, 1664, 1792]
def ly9 : Ly := blk 193 [193, 321, 385, 577, 641, 769]
def ly10 : Ly := blk 1217 [1217, 1345, 1409, 1601, 1665, 1793]
def ly11 : Ly := blk 130 [130, 258, 260, 514, 516, 520]
def ly12 : Ly := blk 1154 [1154, 1282, 1284, 1538, 1540, 1544]
def ly13 : Ly := blk 198 [198, 330, 396, 594, 660, 792]
def ly14 : Ly := blk 966 [966, 970, 972, 978, 980, 984]
def ly15 : Ly := blk 718 [718, 846, 854, 910, 918, 922]
def ly16 : Ly := blk 64 [64, 128, 256, 512]
def ly17 : Ly := blk 1088 [1088, 1152, 1280, 1536]
def ly18 : Ly := blk 448 [448, 704, 832, 896]
def ly19 : Ly := blk 1472 [1472, 1728, 1856, 1920]
def ly20 : Ly := blk 65 [65, 129, 257, 513]
def ly21 : Ly := blk 1089 [1089, 1153, 1281, 1537]
def ly22 : Ly := blk 449 [449, 705, 833, 897]
def ly23 : Ly := blk 1473 [1473, 1729, 1857, 1921]
def ly24 : Ly := blk 66 [66, 132, 264, 528]
def ly25 : Ly := blk 898 [526, 712, 836, 898]
def ly26 : Ly := blk 1922 [1550, 1736, 1860, 1922]
def ly27 : Ly := blk 962 [962, 964, 968, 976]
def ly28 : Ly := blk 462 [462, 726, 858, 924]
def ly29 : Ly := blk 974 [974, 982, 986, 988]
def ly30 : Ly := blk 774 [588, 650, 774]
def ly31 : Ly := blk 1798 [1612, 1674, 1798]
def ly32 : Ly := blk 0 [0]
def ly33 : Ly := blk 1024 [1024]
def ly34 : Ly := blk 32 [32]
def ly35 : Ly := blk 1056 [1056]
def ly36 : Ly := blk 960 [960]
def ly37 : Ly := blk 1984 [1984]
def ly38 : Ly := blk 33 [33]
def ly39 : Ly := blk 961 [961]
def ly40 : Ly := blk 1985 [1985]
def ly41 : Ly := blk 990 [990]

def tl42 : List Ly := []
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
theorem valid : (E128.L110Five.rows tl0).all (E128.L55Five.allowed 75) = true := by decide +kernel
theorem covers : (E128.L38Five.pairs 75).all (fun p => decide (p ∈ E128.L110Five.rows tl0)) = true := by
  decide +kernel
theorem sorted : E128.L110Five.sortedAt 75 0 tl0 = true := by decide +kernel
theorem heads : ((ly0 :: tl1).map E128.L110Five.Layer.a).Nodup := by decide +kernel

theorem idx0 : E128.L110Five.Indexed 75 0 (ly0 :: tl1) :=
  E128.L110Five.start distinct valid covers sorted
theorem idx1 : E128.L110Five.Indexed 75 1 (ly1 :: tl2) :=
  (E128.L110Five.peel (x := ly0) (xs := tl1) hk idx0).1
theorem idx2 : E128.L110Five.Indexed 75 2 (ly2 :: tl3) :=
  (E128.L110Five.peel (x := ly1) (xs := tl2) hk idx1).1
theorem idx3 : E128.L110Five.Indexed 75 3 (ly3 :: tl4) :=
  (E128.L110Five.peel (x := ly2) (xs := tl3) hk idx2).1
theorem idx4 : E128.L110Five.Indexed 75 4 (ly4 :: tl5) :=
  (E128.L110Five.peel (x := ly3) (xs := tl4) hk idx3).1
theorem idx5 : E128.L110Five.Indexed 75 5 (ly5 :: tl6) :=
  (E128.L110Five.peel (x := ly4) (xs := tl5) hk idx4).1
theorem idx6 : E128.L110Five.Indexed 75 6 (ly6 :: tl7) :=
  (E128.L110Five.peel (x := ly5) (xs := tl6) hk idx5).1
theorem idx7 : E128.L110Five.Indexed 75 7 (ly7 :: tl8) :=
  (E128.L110Five.peel (x := ly6) (xs := tl7) hk idx6).1
theorem idx8 : E128.L110Five.Indexed 75 8 (ly8 :: tl9) :=
  (E128.L110Five.peel (x := ly7) (xs := tl8) hk idx7).1
theorem idx9 : E128.L110Five.Indexed 75 9 (ly9 :: tl10) :=
  (E128.L110Five.peel (x := ly8) (xs := tl9) hk idx8).1
theorem idx10 : E128.L110Five.Indexed 75 10 (ly10 :: tl11) :=
  (E128.L110Five.peel (x := ly9) (xs := tl10) hk idx9).1
theorem idx11 : E128.L110Five.Indexed 75 11 (ly11 :: tl12) :=
  (E128.L110Five.peel (x := ly10) (xs := tl11) hk idx10).1
theorem idx12 : E128.L110Five.Indexed 75 12 (ly12 :: tl13) :=
  (E128.L110Five.peel (x := ly11) (xs := tl12) hk idx11).1
theorem idx13 : E128.L110Five.Indexed 75 13 (ly13 :: tl14) :=
  (E128.L110Five.peel (x := ly12) (xs := tl13) hk idx12).1
theorem idx14 : E128.L110Five.Indexed 75 14 (ly14 :: tl15) :=
  (E128.L110Five.peel (x := ly13) (xs := tl14) hk idx13).1
theorem idx15 : E128.L110Five.Indexed 75 15 (ly15 :: tl16) :=
  (E128.L110Five.peel (x := ly14) (xs := tl15) hk idx14).1
theorem idx16 : E128.L110Five.Indexed 75 16 (ly16 :: tl17) :=
  (E128.L110Five.peel (x := ly15) (xs := tl16) hk idx15).1
theorem idx17 : E128.L110Five.Indexed 75 17 (ly17 :: tl18) :=
  (E128.L110Five.peel (x := ly16) (xs := tl17) hk idx16).1
theorem idx18 : E128.L110Five.Indexed 75 18 (ly18 :: tl19) :=
  (E128.L110Five.peel (x := ly17) (xs := tl18) hk idx17).1
theorem idx19 : E128.L110Five.Indexed 75 19 (ly19 :: tl20) :=
  (E128.L110Five.peel (x := ly18) (xs := tl19) hk idx18).1
theorem idx20 : E128.L110Five.Indexed 75 20 (ly20 :: tl21) :=
  (E128.L110Five.peel (x := ly19) (xs := tl20) hk idx19).1
theorem idx21 : E128.L110Five.Indexed 75 21 (ly21 :: tl22) :=
  (E128.L110Five.peel (x := ly20) (xs := tl21) hk idx20).1
theorem idx22 : E128.L110Five.Indexed 75 22 (ly22 :: tl23) :=
  (E128.L110Five.peel (x := ly21) (xs := tl22) hk idx21).1
theorem idx23 : E128.L110Five.Indexed 75 23 (ly23 :: tl24) :=
  (E128.L110Five.peel (x := ly22) (xs := tl23) hk idx22).1
theorem idx24 : E128.L110Five.Indexed 75 24 (ly24 :: tl25) :=
  (E128.L110Five.peel (x := ly23) (xs := tl24) hk idx23).1
theorem idx25 : E128.L110Five.Indexed 75 25 (ly25 :: tl26) :=
  (E128.L110Five.peel (x := ly24) (xs := tl25) hk idx24).1
theorem idx26 : E128.L110Five.Indexed 75 26 (ly26 :: tl27) :=
  (E128.L110Five.peel (x := ly25) (xs := tl26) hk idx25).1
theorem idx27 : E128.L110Five.Indexed 75 27 (ly27 :: tl28) :=
  (E128.L110Five.peel (x := ly26) (xs := tl27) hk idx26).1
theorem idx28 : E128.L110Five.Indexed 75 28 (ly28 :: tl29) :=
  (E128.L110Five.peel (x := ly27) (xs := tl28) hk idx27).1
theorem idx29 : E128.L110Five.Indexed 75 29 (ly29 :: tl30) :=
  (E128.L110Five.peel (x := ly28) (xs := tl29) hk idx28).1
theorem idx30 : E128.L110Five.Indexed 75 30 (ly30 :: tl31) :=
  (E128.L110Five.peel (x := ly29) (xs := tl30) hk idx29).1
theorem idx31 : E128.L110Five.Indexed 75 31 (ly31 :: tl32) :=
  (E128.L110Five.peel (x := ly30) (xs := tl31) hk idx30).1
theorem idx32 : E128.L110Five.Indexed 75 32 (ly32 :: tl33) :=
  (E128.L110Five.peel (x := ly31) (xs := tl32) hk idx31).1
theorem idx33 : E128.L110Five.Indexed 75 33 (ly33 :: tl34) :=
  (E128.L110Five.peel (x := ly32) (xs := tl33) hk idx32).1
theorem idx34 : E128.L110Five.Indexed 75 34 (ly34 :: tl35) :=
  (E128.L110Five.peel (x := ly33) (xs := tl34) hk idx33).1
theorem idx35 : E128.L110Five.Indexed 75 35 (ly35 :: tl36) :=
  (E128.L110Five.peel (x := ly34) (xs := tl35) hk idx34).1
theorem idx36 : E128.L110Five.Indexed 75 36 (ly36 :: tl37) :=
  (E128.L110Five.peel (x := ly35) (xs := tl36) hk idx35).1
theorem idx37 : E128.L110Five.Indexed 75 37 (ly37 :: tl38) :=
  (E128.L110Five.peel (x := ly36) (xs := tl37) hk idx36).1
theorem idx38 : E128.L110Five.Indexed 75 38 (ly38 :: tl39) :=
  (E128.L110Five.peel (x := ly37) (xs := tl38) hk idx37).1
theorem idx39 : E128.L110Five.Indexed 75 39 (ly39 :: tl40) :=
  (E128.L110Five.peel (x := ly38) (xs := tl39) hk idx38).1
theorem idx40 : E128.L110Five.Indexed 75 40 (ly40 :: tl41) :=
  (E128.L110Five.peel (x := ly39) (xs := tl40) hk idx39).1
theorem idx41 : E128.L110Five.Indexed 75 41 (ly41 :: tl42) :=
  (E128.L110Five.peel (x := ly40) (xs := tl41) hk idx40).1

#print axioms tabOK
#print axioms idx41
end
end E128.HF3.K75
