import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 236 test pairs, 93 leaders, 8237 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K11
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 31233 .leaf) 32 32257 (.fork .leaf 33 37377 .leaf)) 64 3585 (.fork (.fork .leaf 65 7681 .leaf) 66 11777 (.fork .leaf 128 3588 .leaf))) 129 7684 (.fork (.fork (.fork .leaf 130 12289 .leaf) 132 11780 (.fork .leaf 192 4609 .leaf)) 193 8705 (.fork (.fork .leaf 194 1 .leaf) 196 5 .leaf))) 198 18945 (.fork (.fork (.fork (.fork .leaf 256 3586 .leaf) 257 7682 (.fork .leaf 258 12290 .leaf)) 260 12292 (.fork (.fork .leaf 262 13314 .leaf) 264 11778 (.fork .leaf 320 4610 .leaf))) 321 8706 (.fork (.fork (.fork .leaf 322 3 .leaf) 324 13316 (.fork .leaf 326 19457 .leaf)) 328 2 (.fork (.fork .leaf 330 18946 .leaf) 384 4612 .leaf)))) 385 8708 (.fork (.fork (.fork (.fork (.fork .leaf 386 13313 .leaf) 388 4 (.fork .leaf 390 19460 .leaf)) 392 6 (.fork (.fork .leaf 394 19458 .leaf) 396 18948 (.fork .leaf 448 33281 .leaf))) 449 37889 (.fork (.fork (.fork .leaf 450 14337 .leaf) 452 14340 (.fork .leaf 454 19969 .leaf)) 456 14338 (.fork (.fork .leaf 458 19970 .leaf) 460 19972 .leaf))) 462 41473 (.fork (.fork (.fork (.fork .leaf 512 34305 .leaf) 513 38913 (.fork .leaf 514 14849 .leaf)) 516 14852 (.fork (.fork .leaf 518 20481 .leaf) 520 14850 (.fork .leaf 522 20482 .leaf))) 524 20484 (.fork (.fork (.fork .leaf 526 41985 .leaf) 528 44545 (.fork .leaf 544 35329 .leaf)) 545 39937 (.fork (.fork .leaf 546 15873 .leaf) 548 15876 .leaf))))) 550 21505 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 552 15874 .leaf) 554 21506 (.fork .leaf 556 21508 .leaf)) 558 43009 (.fork (.fork .leaf 560 45057 .leaf) 561 46081 (.fork .leaf 576 5633 .leaf))) 577 9729 (.fork (.fork (.fork .leaf 578 16897 .leaf) 580 517 (.fork .leaf 582 2049 .leaf)) 584 514 (.fork (.fork .leaf 586 2051 .leaf) 588 23044 .leaf))) 590 24577 (.fork (.fork (.fork (.fork .leaf 592 25601 .leaf) 593 26625 (.fork .leaf 594 27649 .leaf)) 640 5636 (.fork (.fork .leaf 641 9732 .leaf) 642 513 (.fork .leaf 644 16900 .leaf))) 646 2053 (.fork (.fork (.fork .leaf 648 518 .leaf) 650 23042 (.fork .leaf 652 2052 .leaf)) 654 24580 (.fork (.fork .leaf 656 25604 .leaf) 657 26628 .leaf)))) 658 28161 (.fork (.fork (.fork (.fork (.fork .leaf 660 27652 .leaf) 704 6657 (.fork .leaf 705 10753 .leaf)) 706 1537 (.fork (.fork .leaf 708 1541 .leaf) 710 22529 (.fork .leaf 712 17410 .leaf))) 714 2563 (.fork (.fork (.fork .leaf 716 2564 .leaf) 718 25089 (.fork .leaf 720 26113 .leaf)) 721 27137 (.fork (.fork .leaf 722 3073 .leaf) 724 3077 .leaf))) 726 29697 (.fork (.fork (.fork (.fork .leaf 768 5634 .leaf) 769 9730 (.fork .leaf 770 515 .leaf)) 772 516 (.fork (.fork .leaf 774 23041 .leaf) 776 16898 .leaf)) 778 2050 (.fork (.fork (.fork .leaf 780 2054 .leaf) 782 24578 (.fork .leaf 784 25602 .leaf)) 785 26626 (.fork (.fork .leaf 786 28162 .leaf) 788 28164 .leaf)))))) 790 28674 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 792 27650 .leaf) 832 6658 (.fork .leaf 833 10754 .leaf)) 834 1539 (.fork (.fork .leaf 836 17412 .leaf) 838 2561 (.fork .leaf 840 1538 .leaf))) 842 22530 (.fork (.fork (.fork .leaf 844 2566 .leaf) 846 25090 (.fork .leaf 848 26114 .leaf)) 849 27138 (.fork (.fork .leaf 850 3075 .leaf) 852 28676 .leaf))) 854 30209 (.fork (.fork (.fork (.fork .leaf 856 3074 .leaf) 858 29698 (.fork .leaf 896 6660 .leaf)) 897 10756 (.fork (.fork .leaf 898 17409 .leaf) 900 1540 (.fork .leaf 902 2565 .leaf))) 904 1542 (.fork (.fork (.fork .leaf 906 2562 .leaf) 908 22532 (.fork .leaf 910 25092 .leaf)) 912 26116 (.fork (.fork .leaf 913 27140 .leaf) 914 28673 .leaf)))) 916 3076 (.fork (.fork (.fork (.fork (.fork .leaf 918 30212 .leaf) 920 3078 (.fork .leaf 922 30210 .leaf)) 924 29700 (.fork (.fork .leaf 960 36353 .leaf) 961 40449 (.fork .leaf 962 18433 .leaf))) 964 18436 (.fork (.fork (.fork .leaf 966 24065 .leaf) 968 18434 (.fork .leaf 970 24066 .leaf)) 972 24068 (.fork (.fork .leaf 974 44033 .leaf) 976 45569 .leaf))) 977 46593 (.fork (.fork (.fork (.fork .leaf 978 29185 .leaf) 980 29188 (.fork .leaf 982 30721 .leaf)) 984 29186 (.fork (.fork .leaf 986 30722 .leaf) 988 30724 .leaf)) 990 47105 (.fork (.fork (.fork .leaf 1024 31745 .leaf) 1056 32769 (.fork .leaf 1088 4097 .leaf)) 1089 8193 (.fork (.fork .leaf 1152 4100 .leaf) 1153 8196 .leaf))))) 1154 12801 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1216 5121 .leaf) 1217 9217 (.fork .leaf 1280 4098 .leaf)) 1281 8194 (.fork (.fork .leaf 1282 12802 .leaf) 1284 12804 (.fork .leaf 1286 13826 .leaf))) 1344 5122 (.fork (.fork (.fork .leaf 1345 9218 .leaf) 1348 13828 (.fork .leaf 1408 5124 .leaf)) 1409 9220 (.fork (.fork .leaf 1410 13825 .leaf) 1472 33793 .leaf))) 1473 38401 (.fork (.fork (.fork (.fork .leaf 1536 34817 .leaf) 1537 39425 (.fork .leaf 1538 15361 .leaf)) 1540 15364 (.fork (.fork .leaf 1542 20993 .leaf) 1544 15362 (.fork .leaf 1546 20994 .leaf))) 1548 20996 (.fork (.fork (.fork .leaf 1550 42497 .leaf) 1568 35841 (.fork .leaf 1570 16385 .leaf)) 1572 16388 (.fork (.fork .leaf 1574 22017 .leaf) 1576 16386 .leaf)))) 1578 22018 (.fork (.fork (.fork (.fork (.fork .leaf 1580 22020 .leaf) 1582 43521 (.fork .leaf 1600 6145 .leaf)) 1601 10241 (.fork (.fork .leaf 1604 1029 .leaf) 1608 1026 (.fork .leaf 1612 23556 .leaf))) 1664 6148 (.fork (.fork (.fork .leaf 1665 10244 .leaf) 1666 1025 (.fork .leaf 1672 1030 .leaf)) 1674 23554 (.fork (.fork .leaf 1728 7169 .leaf) 1729 11265 .leaf))) 1736 17922 (.fork (.fork (.fork (.fork .leaf 1792 6146 .leaf) 1793 10242 (.fork .leaf 1794 1027 .leaf)) 1796 1028 (.fork (.fork .leaf 1798 23553 .leaf) 1856 7170 .leaf)) 1857 11266 (.fork (.fork (.fork .leaf 1860 17924 .leaf) 1920 7172 (.fork .leaf 1921 11268 .leaf)) 1922 17921 (.fork (.fork .leaf 1984 36865 .leaf) 1985 40961 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 1 3 * Equiv.swap 2 3
def lift0 (l r : Bool) : P :=
  Equiv.swap 1 3 * Equiv.swap 2 3 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 11).all (oneTest 11 position a0) = true := by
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

theorem tests1 : (pairs 11).all (oneTest 11 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 11 data (motion a0) :=
  single_checks (by decide : 11 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 11 data (motion a1) :=
  single_checks (by decide : 11 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 11 data :=
  built (by decide : 11 < 1024) gen0 gen1
def allData := replaceOne 11 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K11
