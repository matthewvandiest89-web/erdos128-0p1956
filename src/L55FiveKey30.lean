import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 158 test pairs, 51 leaders, 3096 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K30
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 22017 .leaf) 32 1025 .leaf) 33 3073 (.fork .leaf 64 1028 .leaf)) 65 16385 (.fork (.fork (.fork .leaf 66 3076 .leaf) 96 14337 .leaf) 97 3585 (.fork .leaf 98 3588 .leaf))) 99 17409 (.fork (.fork (.fork (.fork .leaf 128 1029 .leaf) 129 4097 .leaf) 130 4104 (.fork .leaf 131 5125 .leaf)) 132 3077 (.fork (.fork (.fork .leaf 256 1026 .leaf) 257 4098 .leaf) 258 4100 (.fork .leaf 259 5122 .leaf)))) 260 16386 (.fork (.fork (.fork (.fork (.fork .leaf 264 3074 .leaf) 384 14338 .leaf) 385 5121 (.fork .leaf 386 5124 .leaf)) 387 24065 (.fork (.fork (.fork .leaf 388 3589 .leaf) 392 3586 .leaf) 396 17410 (.fork .leaf 512 23041 .leaf))) 513 6145 (.fork (.fork (.fork (.fork .leaf 514 6148 .leaf) 515 17921 .leaf) 516 6149 (.fork .leaf 520 6146 .leaf)) 524 17922 (.fork (.fork (.fork .leaf 528 25089 .leaf) 544 2049 .leaf) 545 7169 (.fork .leaf 546 7684 .leaf))))) 547 10241 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 548 5 .leaf) 552 2 .leaf) 556 10754 (.fork .leaf 560 11777 .leaf)) 561 12289 (.fork (.fork (.fork .leaf 576 2052 .leaf) 577 7681 .leaf) 578 7172 (.fork .leaf 579 10244 .leaf))) 580 8 (.fork (.fork (.fork (.fork .leaf 584 6 .leaf) 588 10758 .leaf) 592 11780 (.fork .leaf 593 20993 .leaf)) 594 12292 (.fork (.fork (.fork .leaf 608 15361 .leaf) 609 8705 .leaf) 610 8708 (.fork .leaf 611 18945 .leaf)))) 612 9221 (.fork (.fork (.fork (.fork (.fork .leaf 616 9218 .leaf) 620 19458 .leaf) 624 20481 (.fork .leaf 625 12801 .leaf)) 626 12804 (.fork (.fork (.fork .leaf 627 21505 .leaf) 640 2053 .leaf) 641 1 (.fork .leaf 642 9 .leaf))) 643 10753 (.fork (.fork (.fork (.fork .leaf 644 7173 .leaf) 648 7682 .leaf) 652 10245 (.fork .leaf 656 11781 .leaf)) 657 13313 (.fork (.fork (.fork .leaf 658 13320 .leaf) 659 13829 .leaf) 660 12293 (.fork .leaf 768 2050 .leaf)))))) 769 3 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 770 4 .leaf) 771 10755 .leaf) 772 7685 (.fork .leaf 776 7170 .leaf)) 780 10242 (.fork (.fork (.fork .leaf 784 11778 .leaf) 785 13314 .leaf) 786 13316 (.fork .leaf 787 13826 .leaf))) 788 20994 (.fork (.fork (.fork (.fork .leaf 792 12290 .leaf) 896 15362 .leaf) 897 9217 (.fork .leaf 898 9220 .leaf)) 899 19457 (.fork (.fork (.fork .leaf 900 8709 .leaf) 904 8706 .leaf) 908 18946 (.fork .leaf 912 20482 .leaf)))) 913 13825 (.fork (.fork (.fork (.fork (.fork .leaf 914 13828 .leaf) 915 25601 .leaf) 916 12805 (.fork .leaf 920 12802 .leaf)) 924 21506 (.fork (.fork (.fork .leaf 1024 22529 .leaf) 1056 1537 .leaf) 1088 1540 (.fork .leaf 1089 16897 .leaf))) 1120 14849 (.fork (.fork (.fork (.fork .leaf 1152 1541 .leaf) 1153 4609 .leaf) 1154 4616 (.fork .leaf 1155 5637 .leaf)) 1280 1538 (.fork (.fork (.fork .leaf 1281 4610 .leaf) 1282 4612 .leaf) 1283 5634 (.fork .leaf 1284 16898 .leaf))))) 1408 14850 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1409 5633 .leaf) 1410 5636 .leaf) 1411 24577 (.fork .leaf 1536 23553 .leaf)) 1537 6657 (.fork (.fork (.fork .leaf 1538 6660 .leaf) 1539 18433 .leaf) 1540 6661 (.fork .leaf 1544 6658 .leaf))) 1548 18434 (.fork (.fork (.fork (.fork .leaf 1568 2561 .leaf) 1570 8196 .leaf) 1572 517 (.fork .leaf 1576 514 .leaf)) 1580 11266 (.fork (.fork (.fork .leaf 1600 2564 .leaf) 1601 8193 .leaf) 1604 520 (.fork .leaf 1608 518 .leaf)))) 1612 11270 (.fork (.fork (.fork (.fork (.fork .leaf 1632 15873 .leaf) 1636 9733 .leaf) 1640 9730 (.fork .leaf 1644 19970 .leaf)) 1664 2565 (.fork (.fork (.fork .leaf 1665 513 .leaf) 1666 521 .leaf) 1667 11265 (.fork .leaf 1672 8194 .leaf))) 1792 2562 (.fork (.fork (.fork (.fork .leaf 1793 515 .leaf) 1794 516 .leaf) 1795 11267 (.fork .leaf 1796 8197 .leaf)) 1920 15874 (.fork (.fork .leaf 1921 9729 .leaf) 1922 9732 (.fork .leaf 1923 19969 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3
def lift0 (l r : Bool) : P :=
  Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 30).all (oneTest 30 position a0) = true := by
  apply reduce_all
  decide +kernel

def a1 : P5 := Equiv.swap 2 3
def lift1 (l r : Bool) : P :=
  Equiv.swap 2 3 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing1 : frames a1 := by
  intro l r
  refine ⟨lift1 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests1 : (pairs 30).all (oneTest 30 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 30 data (motion a0) :=
  single_checks (by decide : 30 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 30 data (motion a1) :=
  single_checks (by decide : 30 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 30 data :=
  built (by decide : 30 < 1024) gen0 gen1
def allData := replaceOne 30 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K30
