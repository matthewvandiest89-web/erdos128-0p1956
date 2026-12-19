import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 210 test pairs, 42 leaders, 2864 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K75
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 16385 .leaf) 32 17409 (.fork .leaf 33 19457 .leaf)) 64 8193 (.fork (.fork .leaf 65 10241 .leaf) 66 12289 .leaf)) 128 8200 (.fork (.fork (.fork .leaf 129 10248 .leaf) 130 5633 (.fork .leaf 132 12296 .leaf)) 192 3585 (.fork (.fork .leaf 193 4609 .leaf) 194 1 .leaf))) 196 36 (.fork (.fork (.fork (.fork .leaf 198 6657 .leaf) 256 8196 (.fork .leaf 257 10244 .leaf)) 258 5637 (.fork (.fork .leaf 260 5640 .leaf) 262 517 .leaf)) 264 12292 (.fork (.fork (.fork .leaf 320 3589 .leaf) 321 4613 .leaf) 322 20 (.fork (.fork .leaf 324 533 .leaf) 326 2049 .leaf)))) 328 5 (.fork (.fork (.fork (.fork (.fork .leaf 330 6661 .leaf) 384 3592 (.fork .leaf 385 4616 .leaf)) 386 513 (.fork (.fork .leaf 388 8 .leaf) 390 2069 .leaf)) 392 18 (.fork (.fork (.fork .leaf 394 2053 .leaf) 396 6664 .leaf) 448 9217 (.fork (.fork .leaf 449 11265 .leaf) 450 1537 .leaf))) 452 1557 (.fork (.fork (.fork (.fork .leaf 454 2561 .leaf) 456 1541 (.fork .leaf 458 2565 .leaf)) 460 2581 (.fork (.fork .leaf 462 14337 .leaf) 512 8194 .leaf)) 513 10242 (.fork (.fork (.fork .leaf 514 5634 .leaf) 516 5642 .leaf) 518 514 (.fork (.fork .leaf 520 5636 .leaf) 522 518 .leaf))))) 524 537 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 526 12802 .leaf) 528 12290 (.fork .leaf 576 3586 .leaf)) 577 4610 (.fork (.fork .leaf 578 41 .leaf) 580 522 .leaf)) 582 2051 (.fork (.fork (.fork .leaf 584 516 .leaf) 586 2068 (.fork .leaf 588 15362 .leaf)) 590 3113 (.fork (.fork .leaf 592 2 .leaf) 594 6658 .leaf))) 640 3594 (.fork (.fork (.fork (.fork .leaf 641 4618 .leaf) 642 515 (.fork .leaf 644 10 .leaf)) 646 2058 (.fork (.fork .leaf 648 524 .leaf) 650 15365 .leaf)) 652 2056 (.fork (.fork (.fork .leaf 654 3082 .leaf) 656 37 .leaf) 658 2050 (.fork (.fork .leaf 660 6666 .leaf) 704 9218 .leaf)))) 705 11266 (.fork (.fork (.fork (.fork (.fork .leaf 706 1539 .leaf) 708 1546 (.fork .leaf 710 2563 .leaf)) 712 12804 (.fork (.fork .leaf 714 3092 .leaf) 716 3080 .leaf)) 718 7681 (.fork (.fork (.fork .leaf 720 1538 .leaf) 722 2562 .leaf) 724 2570 (.fork (.fork .leaf 726 14338 .leaf) 768 3588 .leaf))) 769 4612 (.fork (.fork (.fork (.fork .leaf 770 532 .leaf) 772 520 (.fork .leaf 774 15361 .leaf)) 776 4 (.fork (.fork .leaf 778 2052 .leaf) 780 2060 .leaf)) 782 3076 (.fork (.fork (.fork .leaf 784 9 .leaf) 786 2054 .leaf) 788 2073 (.fork (.fork .leaf 790 3081 .leaf) 792 6660 .leaf)))))) 832 9220 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 833 11268 .leaf) 834 1556 (.fork .leaf 836 12808 .leaf)) 838 3073 (.fork (.fork .leaf 840 1540 .leaf) 842 2573 .leaf)) 844 3090 (.fork (.fork (.fork .leaf 846 7685 .leaf) 848 1542 (.fork .leaf 850 2566 .leaf)) 852 3109 (.fork (.fork .leaf 854 7682 .leaf) 856 2564 .leaf))) 858 14340 (.fork (.fork (.fork (.fork .leaf 896 9224 .leaf) 897 11272 (.fork .leaf 898 12801 .leaf)) 900 1544 (.fork (.fork .leaf 902 3108 .leaf) 904 1548 .leaf)) 906 3077 (.fork (.fork (.fork .leaf 908 2568 .leaf) 910 7688 .leaf) 912 1561 (.fork (.fork .leaf 914 3074 .leaf) 916 2577 .leaf)))) 918 7690 (.fork (.fork (.fork (.fork (.fork .leaf 920 2572 .leaf) 922 7684 (.fork .leaf 924 14344 .leaf)) 960 18433 (.fork (.fork .leaf 961 19969 .leaf) 962 13825 .leaf)) 964 13832 (.fork (.fork (.fork .leaf 966 7169 .leaf) 968 13828 .leaf) 970 7173 (.fork (.fork .leaf 972 7176 .leaf) 974 14849 .leaf))) 976 13826 (.fork (.fork (.fork (.fork .leaf 978 7170 .leaf) 980 7178 (.fork .leaf 982 14850 .leaf)) 984 7172 (.fork (.fork .leaf 986 14852 .leaf) 988 14856 .leaf)) 990 20993 (.fork (.fork (.fork .leaf 1024 16897 .leaf) 1056 17921 .leaf) 1088 8705 (.fork (.fork .leaf 1089 10753 .leaf) 1152 8712 .leaf))))) 1153 10760 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1154 6145 .leaf) 1216 4097 (.fork .leaf 1217 5121 .leaf)) 1280 8708 (.fork (.fork .leaf 1281 10756 .leaf) 1282 6149 .leaf)) 1284 6152 (.fork (.fork (.fork .leaf 1286 1029 .leaf) 1344 4101 .leaf) 1345 5125 (.fork (.fork .leaf 1348 1045 .leaf) 1408 4104 .leaf))) 1409 5128 (.fork (.fork (.fork (.fork .leaf 1410 1025 .leaf) 1472 9729 (.fork .leaf 1473 11777 .leaf)) 1536 8706 (.fork (.fork .leaf 1537 10754 .leaf) 1538 6146 .leaf)) 1540 6154 (.fork (.fork (.fork .leaf 1542 1026 .leaf) 1544 6148 .leaf) 1546 1030 (.fork (.fork .leaf 1548 1049 .leaf) 1550 13314 .leaf)))) 1600 4098 (.fork (.fork (.fork (.fork (.fork .leaf 1601 5122 .leaf) 1604 1034 (.fork .leaf 1608 1028 .leaf)) 1612 15874 (.fork (.fork .leaf 1664 4106 .leaf) 1665 5130 .leaf)) 1666 1027 (.fork (.fork (.fork .leaf 1672 1036 .leaf) 1674 15877 .leaf) 1728 9730 (.fork (.fork .leaf 1729 11778 .leaf) 1736 13316 .leaf))) 1792 4100 (.fork (.fork (.fork (.fork .leaf 1793 5124 .leaf) 1794 1044 (.fork .leaf 1796 1032 .leaf)) 1798 15873 (.fork (.fork .leaf 1856 9732 .leaf) 1857 11780 .leaf)) 1860 13320 (.fork (.fork (.fork .leaf 1920 9736 .leaf) 1921 11784 .leaf) 1922 13313 (.fork (.fork .leaf 1984 18945 .leaf) 1985 20481 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4
def lift0 (l r : Bool) : P :=
  Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 75).all (oneTest 75 position a0) = true := by
  apply reduce_all
  decide +kernel

def a1 : P5 := Equiv.swap 3 4
def lift1 (l r : Bool) : P :=
  Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing1 : frames a1 := by
  intro l r
  refine ⟨lift1 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests1 : (pairs 75).all (oneTest 75 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 75 data (motion a0) :=
  single_checks (by decide : 75 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 75 data (motion a1) :=
  single_checks (by decide : 75 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 75 data :=
  built (by decide : 75 < 1024) gen0 gen1
def allData := replaceOne 75 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K75
