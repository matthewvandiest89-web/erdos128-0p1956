import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 180 test pairs, 76 leaders, 5262 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K76
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 30721 .leaf) 32 31745 .leaf) 33 33793 (.fork (.fork .leaf 64 11265 .leaf) 65 15361 .leaf)) 66 18945 (.fork (.fork (.fork .leaf 96 12289 .leaf) 97 16385 .leaf) 98 19457 (.fork (.fork .leaf 99 23553 .leaf) 128 11267 .leaf))) 129 15363 (.fork (.fork (.fork (.fork .leaf 130 35329 .leaf) 131 19971 .leaf) 132 18947 (.fork (.fork .leaf 160 12291 .leaf) 161 16387 .leaf)) 162 19969 (.fork (.fork (.fork .leaf 163 36353 .leaf) 164 19459 .leaf) 165 23555 (.fork .leaf 256 13313 .leaf)))) 257 16897 (.fork (.fork (.fork (.fork (.fork .leaf 258 2049 .leaf) 259 4609 .leaf) 260 2051 (.fork (.fork .leaf 261 4611 .leaf) 264 26625 .leaf)) 320 1 (.fork (.fork (.fork .leaf 321 1025 .leaf) 322 3073 .leaf) 323 5633 (.fork (.fork .leaf 324 3587 .leaf) 325 6147 .leaf))) 328 7169 (.fork (.fork (.fork (.fork .leaf 330 9217 .leaf) 384 3 .leaf) 385 1027 (.fork (.fork .leaf 386 3585 .leaf) 387 6145 .leaf)) 388 3075 (.fork (.fork (.fork .leaf 389 5635 .leaf) 392 7171 .leaf) 394 27649 (.fork .leaf 396 9219 .leaf))))) 512 13314 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 513 16898 .leaf) 514 2050 .leaf) 515 4610 (.fork (.fork .leaf 516 2053 .leaf) 517 4613 .leaf)) 520 36865 (.fork (.fork (.fork .leaf 522 7682 .leaf) 524 7685 .leaf) 528 26626 (.fork (.fork .leaf 576 2 .leaf) 577 1026 .leaf))) 578 3074 (.fork (.fork (.fork (.fork .leaf 579 5634 .leaf) 580 3589 .leaf) 581 6149 (.fork (.fork .leaf 584 7681 .leaf) 586 28161 .leaf)) 588 28674 (.fork (.fork (.fork .leaf 592 7170 .leaf) 594 9218 .leaf) 640 5 (.fork .leaf 641 1029 .leaf)))) 642 3586 (.fork (.fork (.fork (.fork (.fork .leaf 643 6146 .leaf) 644 3077 .leaf) 645 5637 (.fork (.fork .leaf 648 7683 .leaf) 650 28673 .leaf)) 652 28163 (.fork (.fork (.fork .leaf 656 7173 .leaf) 658 27650 .leaf) 660 9221 (.fork .leaf 768 32769 .leaf))) 769 34305 (.fork (.fork (.fork (.fork .leaf 770 20993 .leaf) 771 24065 .leaf) 772 20995 (.fork (.fork .leaf 773 24067 .leaf) 776 27137 .leaf)) 778 9729 (.fork (.fork (.fork .leaf 780 9731 .leaf) 784 27138 .leaf) 786 9730 (.fork .leaf 788 9733 .leaf)))))) 792 37889 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 832 14337 .leaf) 833 17921 .leaf) 834 22017 (.fork (.fork .leaf 835 25089 .leaf) 836 22531 .leaf)) 837 25603 (.fork (.fork (.fork .leaf 840 8705 .leaf) 842 10241 .leaf) 844 10755 (.fork (.fork .leaf 848 8706 .leaf) 850 10242 .leaf))) 852 10757 (.fork (.fork (.fork (.fork .leaf 856 29697 .leaf) 858 30209 .leaf) 896 14339 (.fork (.fork .leaf 897 17923 .leaf) 898 22529 .leaf)) 899 25601 (.fork (.fork (.fork .leaf 900 22019 .leaf) 901 25091 .leaf) 904 8707 (.fork .leaf 906 10753 .leaf)))) 908 10243 (.fork (.fork (.fork (.fork (.fork .leaf 912 8709 .leaf) 914 10754 .leaf) 916 10245 (.fork (.fork .leaf 920 29699 .leaf) 922 38401 .leaf)) 924 30211 (.fork (.fork (.fork .leaf 1024 31233 .leaf) 1056 32257 .leaf) 1088 11777 (.fork .leaf 1089 15873 .leaf))) 1120 12801 (.fork (.fork (.fork (.fork .leaf 1152 11779 .leaf) 1153 15875 .leaf) 1154 35841 (.fork (.fork .leaf 1155 20483 .leaf) 1184 12803 .leaf)) 1186 20481 (.fork (.fork (.fork .leaf 1280 13825 .leaf) 1281 17409 .leaf) 1282 2561 (.fork .leaf 1283 5121 .leaf))))) 1284 2563 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1285 5123 .leaf) 1344 513 .leaf) 1345 1537 (.fork (.fork .leaf 1348 4099 .leaf) 1349 6659 .leaf)) 1408 515 (.fork (.fork (.fork .leaf 1409 1539 .leaf) 1410 4097 .leaf) 1411 6657 (.fork (.fork .leaf 1536 13826 .leaf) 1537 17410 .leaf))) 1538 2562 (.fork (.fork (.fork (.fork .leaf 1539 5122 .leaf) 1540 2565 .leaf) 1541 5125 (.fork (.fork .leaf 1544 37377 .leaf) 1546 8194 .leaf)) 1548 8197 (.fork (.fork (.fork .leaf 1600 514 .leaf) 1601 1538 .leaf) 1604 4101 (.fork .leaf 1605 6661 .leaf)))) 1608 8193 (.fork (.fork (.fork (.fork (.fork .leaf 1612 29186 .leaf) 1664 517 .leaf) 1665 1541 (.fork (.fork .leaf 1666 4098 .leaf) 1667 6658 .leaf)) 1672 8195 (.fork (.fork (.fork .leaf 1674 29185 .leaf) 1792 33281 .leaf) 1793 34817 (.fork .leaf 1794 21505 .leaf))) 1795 24577 (.fork (.fork (.fork (.fork .leaf 1796 21507 .leaf) 1797 24579 .leaf) 1856 14849 (.fork (.fork .leaf 1857 18433 .leaf) 1860 23043 .leaf)) 1861 26115 (.fork (.fork (.fork .leaf 1920 14851 .leaf) 1921 18435 .leaf) 1922 23041 (.fork .leaf 1923 26113 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 3 4
def lift0 (l r : Bool) : P :=
  Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 76).all (oneTest 76 position a0) = true := by
  apply reduce_all
  decide +kernel

def a1 : P5 := Equiv.swap 1 2
def lift1 (l r : Bool) : P :=
  Equiv.swap 1 2 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing1 : frames a1 := by
  intro l r
  refine ⟨lift1 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests1 : (pairs 76).all (oneTest 76 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 76 data (motion a0) :=
  single_checks (by decide : 76 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 76 data (motion a1) :=
  single_checks (by decide : 76 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 76 data :=
  built (by decide : 76 < 1024) gen0 gen1
def allData := replaceOne 76 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K76
