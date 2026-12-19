import HF3T236x0

namespace E128.HF3.K236
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

def tab : List (List Cell) := [row0, row1, row2, row3, row4, row5, [], [], row8, [], row10, [], [], [], [], [], row16, [], [], [], row20, [], [], [], row24, [], [], [], [], [], [], [], row32, row33, row34, row35, row36, row37, [], [], row40, [], row42, [], [], [], [], [], row48, [], [], [], row52, [], [], [], row56]

theorem tabOK : TabOK ctx tab := by
  unfold tab
  exact tab_cons row0_ok (tab_cons row1_ok (tab_cons row2_ok (tab_cons row3_ok (tab_cons row4_ok (tab_cons row5_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row8_ok (tab_cons (r := []) rfl (tab_cons row10_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row16_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row20_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row24_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row32_ok (tab_cons row33_ok (tab_cons row34_ok (tab_cons row35_ok (tab_cons row36_ok (tab_cons row37_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row40_ok (tab_cons (r := []) rfl (tab_cons row42_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row48_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row52_ok (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons (r := []) rfl (tab_cons row56_ok (tab_nil ctx)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def ly0 : Ly := blk 97 [97, 98, 161, 164, 322, 328, 644, 656, 776, 784]
def ly1 : Ly := blk 321 [131, 162, 259, 321, 517, 522, 641, 648, 770, 772]
def ly2 : Ly := blk 1345 [1155, 1186, 1283, 1345, 1541, 1546, 1665, 1672, 1794, 1796]
def ly3 : Ly := blk 32 [32, 64, 128, 256, 512]
def ly4 : Ly := blk 1056 [1056, 1088, 1152, 1280, 1536]
def ly5 : Ly := blk 96 [96, 160, 320, 640, 768]
def ly6 : Ly := blk 1120 [1120, 1184, 1344, 1664, 1792]
def ly7 : Ly := blk 33 [33, 66, 132, 264, 528]
def ly8 : Ly := blk 65 [65, 129, 258, 516, 520]
def ly9 : Ly := blk 1089 [1089, 1153, 1282, 1540, 1544]
def ly10 : Ly := blk 257 [130, 257, 260, 513, 514]
def ly11 : Ly := blk 1281 [1154, 1281, 1284, 1537, 1538]
def ly12 : Ly := blk 769 [261, 324, 515, 642, 769]
def ly13 : Ly := blk 1793 [1285, 1348, 1539, 1666, 1793]
def ly14 : Ly := blk 99 [99, 165, 330, 660, 792]
def ly15 : Ly := blk 163 [163, 323, 645, 778, 788]
def ly16 : Ly := blk 643 [325, 643, 650, 771, 773]
def ly17 : Ly := blk 1667 [1349, 1667, 1674, 1795, 1797]
def ly18 : Ly := blk 0 [0]
def ly19 : Ly := blk 1024 [1024]

def tl20 : List Ly := []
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
theorem valid : (E128.L110Five.rows tl0).all (E128.L55Five.allowed 236) = true := by decide +kernel
theorem covers : (E128.L38Five.pairs 236).all (fun p => decide (p ∈ E128.L110Five.rows tl0)) = true := by
  decide +kernel
theorem sorted : E128.L110Five.sortedAt 236 0 tl0 = true := by decide +kernel
theorem heads : ((ly0 :: tl1).map E128.L110Five.Layer.a).Nodup := by decide +kernel

theorem idx0 : E128.L110Five.Indexed 236 0 (ly0 :: tl1) :=
  E128.L110Five.start distinct valid covers sorted
theorem idx1 : E128.L110Five.Indexed 236 1 (ly1 :: tl2) :=
  (E128.L110Five.peel (x := ly0) (xs := tl1) hk idx0).1
theorem idx2 : E128.L110Five.Indexed 236 2 (ly2 :: tl3) :=
  (E128.L110Five.peel (x := ly1) (xs := tl2) hk idx1).1
theorem idx3 : E128.L110Five.Indexed 236 3 (ly3 :: tl4) :=
  (E128.L110Five.peel (x := ly2) (xs := tl3) hk idx2).1
theorem idx4 : E128.L110Five.Indexed 236 4 (ly4 :: tl5) :=
  (E128.L110Five.peel (x := ly3) (xs := tl4) hk idx3).1
theorem idx5 : E128.L110Five.Indexed 236 5 (ly5 :: tl6) :=
  (E128.L110Five.peel (x := ly4) (xs := tl5) hk idx4).1
theorem idx6 : E128.L110Five.Indexed 236 6 (ly6 :: tl7) :=
  (E128.L110Five.peel (x := ly5) (xs := tl6) hk idx5).1
theorem idx7 : E128.L110Five.Indexed 236 7 (ly7 :: tl8) :=
  (E128.L110Five.peel (x := ly6) (xs := tl7) hk idx6).1
theorem idx8 : E128.L110Five.Indexed 236 8 (ly8 :: tl9) :=
  (E128.L110Five.peel (x := ly7) (xs := tl8) hk idx7).1
theorem idx9 : E128.L110Five.Indexed 236 9 (ly9 :: tl10) :=
  (E128.L110Five.peel (x := ly8) (xs := tl9) hk idx8).1
theorem idx10 : E128.L110Five.Indexed 236 10 (ly10 :: tl11) :=
  (E128.L110Five.peel (x := ly9) (xs := tl10) hk idx9).1
theorem idx11 : E128.L110Five.Indexed 236 11 (ly11 :: tl12) :=
  (E128.L110Five.peel (x := ly10) (xs := tl11) hk idx10).1
theorem idx12 : E128.L110Five.Indexed 236 12 (ly12 :: tl13) :=
  (E128.L110Five.peel (x := ly11) (xs := tl12) hk idx11).1
theorem idx13 : E128.L110Five.Indexed 236 13 (ly13 :: tl14) :=
  (E128.L110Five.peel (x := ly12) (xs := tl13) hk idx12).1
theorem idx14 : E128.L110Five.Indexed 236 14 (ly14 :: tl15) :=
  (E128.L110Five.peel (x := ly13) (xs := tl14) hk idx13).1
theorem idx15 : E128.L110Five.Indexed 236 15 (ly15 :: tl16) :=
  (E128.L110Five.peel (x := ly14) (xs := tl15) hk idx14).1
theorem idx16 : E128.L110Five.Indexed 236 16 (ly16 :: tl17) :=
  (E128.L110Five.peel (x := ly15) (xs := tl16) hk idx15).1
theorem idx17 : E128.L110Five.Indexed 236 17 (ly17 :: tl18) :=
  (E128.L110Five.peel (x := ly16) (xs := tl17) hk idx16).1
theorem idx18 : E128.L110Five.Indexed 236 18 (ly18 :: tl19) :=
  (E128.L110Five.peel (x := ly17) (xs := tl18) hk idx17).1
theorem idx19 : E128.L110Five.Indexed 236 19 (ly19 :: tl20) :=
  (E128.L110Five.peel (x := ly18) (xs := tl19) hk idx18).1

#print axioms tabOK
#print axioms idx19
end
end E128.HF3.K236
