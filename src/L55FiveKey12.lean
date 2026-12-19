import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 245 test pairs, 54 leaders, 5022 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K12
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 25089 .leaf) 32 7169 (.fork .leaf 33 11265 .leaf)) 64 7173 (.fork (.fork .leaf 65 11777 .leaf) 66 11269 (.fork .leaf 96 8193 .leaf))) 97 1 (.fork (.fork (.fork .leaf 98 5 .leaf) 99 15361 (.fork .leaf 128 7170 .leaf)) 129 11778 (.fork (.fork .leaf 130 22018 .leaf) 131 514 (.fork .leaf 132 11266 .leaf)))) 160 8194 (.fork (.fork (.fork (.fork .leaf 161 3 .leaf) 162 517 (.fork .leaf 163 15873 .leaf)) 164 2 (.fork (.fork .leaf 165 15362 .leaf) 256 7172 (.fork .leaf 257 22017 .leaf))) 258 11784 (.fork (.fork (.fork .leaf 259 521 .leaf) 260 11780 (.fork .leaf 261 516 .leaf)) 264 11268 (.fork (.fork .leaf 320 8200 .leaf) 321 513 .leaf)))) 322 8 (.fork (.fork (.fork (.fork (.fork .leaf 323 15877 .leaf) 324 518 (.fork .leaf 325 23042 .leaf)) 328 9 (.fork (.fork .leaf 330 15368 .leaf) 384 8196 (.fork .leaf 385 515 .leaf))) 386 520 (.fork (.fork (.fork .leaf 387 23041 .leaf) 388 6 (.fork .leaf 389 15874 .leaf)) 392 4 (.fork (.fork .leaf 394 15876 .leaf) 396 15364 (.fork .leaf 512 26113 .leaf)))) 513 12801 (.fork (.fork (.fork (.fork .leaf 514 12805 .leaf) 515 16385 (.fork .leaf 516 12802 .leaf)) 517 16386 (.fork (.fork .leaf 520 12804 .leaf) 522 16392 (.fork .leaf 524 16388 .leaf))) 528 27137 (.fork (.fork (.fork .leaf 544 9217 .leaf) 545 13825 (.fork .leaf 546 1541 .leaf)) 547 4097 (.fork (.fork .leaf 548 1538 .leaf) 549 4099 .leaf))))) 552 14340 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 554 4616 .leaf) 556 4614 (.fork .leaf 560 18945 .leaf)) 561 19969 (.fork (.fork .leaf 576 9221 .leaf) 577 1537 (.fork .leaf 578 13829 .leaf))) 579 4101 (.fork (.fork (.fork .leaf 580 14338 .leaf) 581 4611 (.fork .leaf 584 1545 .leaf)) 586 4104 (.fork (.fork .leaf 588 4612 .leaf) 592 18949 (.fork .leaf 593 20481 .leaf)))) 594 19973 (.fork (.fork (.fork (.fork .leaf 608 10241 .leaf) 609 2561 (.fork .leaf 610 2565 .leaf)) 611 17409 (.fork (.fork .leaf 612 3074 .leaf) 613 5635 (.fork .leaf 616 3081 .leaf))) 618 5640 (.fork (.fork (.fork .leaf 620 17924 .leaf) 624 19457 (.fork .leaf 625 6145 .leaf)) 626 6149 (.fork (.fork .leaf 627 20993 .leaf) 640 9218 .leaf)))) 641 1539 (.fork (.fork (.fork (.fork (.fork .leaf 642 14341 .leaf) 643 4609 (.fork .leaf 644 13826 .leaf)) 645 4098 (.fork (.fork .leaf 648 1540 .leaf) 650 4617 (.fork .leaf 652 4102 .leaf))) 656 18946 (.fork (.fork (.fork .leaf 657 20482 .leaf) 658 24066 (.fork .leaf 659 6658 .leaf)) 660 19970 (.fork (.fork .leaf 672 10242 .leaf) 673 2563 .leaf))) 674 3077 (.fork (.fork (.fork (.fork .leaf 675 5633 .leaf) 676 2562 (.fork .leaf 677 17410 .leaf)) 680 3076 (.fork (.fork .leaf 682 17928 .leaf) 684 5638 (.fork .leaf 688 19458 .leaf))) 689 6147 (.fork (.fork (.fork .leaf 690 6661 .leaf) 691 21505 (.fork .leaf 692 6146 .leaf)) 693 20994 (.fork (.fork .leaf 768 9220 .leaf) 769 14337 .leaf)))))) 770 1544 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 771 4613 .leaf) 772 1542 (.fork .leaf 773 4610 .leaf)) 776 13828 (.fork (.fork .leaf 778 4105 .leaf) 780 4100 (.fork .leaf 784 18948 .leaf))) 785 24065 (.fork (.fork (.fork .leaf 786 20488 .leaf) 787 6665 (.fork .leaf 788 20484 .leaf)) 789 6660 (.fork (.fork .leaf 792 19972 .leaf) 832 10248 (.fork .leaf 833 3073 .leaf)))) 834 2568 (.fork (.fork (.fork (.fork .leaf 835 5637 .leaf) 836 3078 (.fork .leaf 837 17922 .leaf)) 840 2569 (.fork (.fork .leaf 842 17416 .leaf) 844 5636 (.fork .leaf 848 19464 .leaf))) 849 6657 (.fork (.fork (.fork .leaf 850 6152 .leaf) 851 21509 (.fork .leaf 852 6662 .leaf)) 853 24578 (.fork (.fork .leaf 856 6153 .leaf) 858 21000 .leaf)))) 896 10244 (.fork (.fork (.fork (.fork (.fork .leaf 897 3075 .leaf) 898 3080 (.fork .leaf 899 17921 .leaf)) 900 2566 (.fork (.fork .leaf 901 5634 .leaf) 904 2564 (.fork .leaf 906 5641 .leaf))) 908 17412 (.fork (.fork (.fork .leaf 912 19460 .leaf) 913 6659 (.fork .leaf 914 6664 .leaf)) 915 24577 (.fork (.fork .leaf 916 6150 .leaf) 917 21506 (.fork .leaf 920 6148 .leaf)))) 922 21508 (.fork (.fork (.fork (.fork .leaf 924 20996 .leaf) 1024 25601 (.fork .leaf 1056 7681 .leaf)) 1088 7685 (.fork (.fork .leaf 1089 12289 .leaf) 1120 8705 (.fork .leaf 1152 7682 .leaf))) 1153 12290 (.fork (.fork (.fork .leaf 1154 22530 .leaf) 1155 1026 (.fork .leaf 1184 8706 .leaf)) 1186 1029 (.fork (.fork .leaf 1280 7684 .leaf) 1281 22529 .leaf))))) 1282 12296 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1283 1033 .leaf) 1284 12292 (.fork .leaf 1285 1028 .leaf)) 1344 8712 (.fork (.fork .leaf 1345 1025 .leaf) 1348 1030 (.fork .leaf 1349 23554 .leaf))) 1408 8708 (.fork (.fork (.fork .leaf 1409 1027 .leaf) 1410 1032 (.fork .leaf 1411 23553 .leaf)) 1536 26625 (.fork (.fork .leaf 1537 13313 .leaf) 1538 13317 (.fork .leaf 1539 16897 .leaf)))) 1540 13314 (.fork (.fork (.fork (.fork .leaf 1541 16898 .leaf) 1544 13316 (.fork .leaf 1546 16904 .leaf)) 1548 16900 (.fork (.fork .leaf 1568 9729 .leaf) 1570 2053 (.fork .leaf 1572 2050 .leaf))) 1576 14852 (.fork (.fork (.fork .leaf 1578 5128 .leaf) 1580 5126 (.fork .leaf 1600 9733 .leaf)) 1601 2049 (.fork (.fork .leaf 1604 14850 .leaf) 1605 5123 .leaf)))) 1608 2057 (.fork (.fork (.fork (.fork (.fork .leaf 1612 5124 .leaf) 1632 10753 (.fork .leaf 1636 3586 .leaf)) 1640 3593 (.fork (.fork .leaf 1644 18436 .leaf) 1664 9730 (.fork .leaf 1665 2051 .leaf))) 1666 14853 (.fork (.fork (.fork .leaf 1667 5121 .leaf) 1672 2052 (.fork .leaf 1674 5129 .leaf)) 1696 10754 (.fork (.fork .leaf 1698 3589 .leaf) 1704 3588 .leaf))) 1706 18440 (.fork (.fork (.fork (.fork .leaf 1792 9732 .leaf) 1793 14849 (.fork .leaf 1794 2056 .leaf)) 1795 5125 (.fork (.fork .leaf 1796 2054 .leaf) 1797 5122 (.fork .leaf 1856 10760 .leaf))) 1857 3585 (.fork (.fork (.fork .leaf 1860 3590 .leaf) 1861 18434 (.fork .leaf 1920 10756 .leaf)) 1921 3587 (.fork (.fork .leaf 1922 3592 .leaf) 1923 18433 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3
def lift0 (l r : Bool) : P :=
  Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 12).all (oneTest 12 position a0) = true := by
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

theorem tests1 : (pairs 12).all (oneTest 12 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 12 data (motion a0) :=
  single_checks (by decide : 12 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 12 data (motion a1) :=
  single_checks (by decide : 12 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 12 data :=
  built (by decide : 12 < 1024) gen0 gen1
def allData := replaceOne 12 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K12
