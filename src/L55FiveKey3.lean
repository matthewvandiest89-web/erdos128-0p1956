import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 287 test pairs, 133 leaders, 14306 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K3
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 48129 .leaf) 32 49153 .leaf) 33 54273 (.fork .leaf 64 15361 .leaf)) 65 20481 (.fork (.fork .leaf 66 25089 .leaf) 128 15363 (.fork .leaf 129 20483 .leaf))) 130 58369 (.fork (.fork (.fork (.fork .leaf 132 25091 .leaf) 192 50177 .leaf) 193 54785 (.fork .leaf 194 25601 .leaf)) 196 25603 (.fork (.fork .leaf 198 59393 .leaf) 256 16385 (.fork .leaf 257 21505 .leaf)))) 258 2049 (.fork (.fork (.fork (.fork (.fork .leaf 260 2051 .leaf) 262 30209 .leaf) 264 33281 (.fork .leaf 288 17409 .leaf)) 289 22529 (.fork (.fork .leaf 290 3073 .leaf) 292 3075 (.fork .leaf 294 31233 .leaf))) 296 33793 (.fork (.fork (.fork (.fork .leaf 297 38401 .leaf) 320 1 .leaf) 321 1025 (.fork .leaf 322 4097 .leaf)) 324 4611 (.fork (.fork .leaf 326 6145 .leaf) 328 6657 (.fork .leaf 329 8705 .leaf))))) 330 10753 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 384 3 .leaf) 385 1027 .leaf) 386 4609 (.fork .leaf 388 4099 .leaf)) 390 6147 (.fork (.fork .leaf 392 6659 .leaf) 393 8707 (.fork .leaf 394 41985 .leaf))) 396 10755 (.fork (.fork (.fork (.fork .leaf 448 18433 .leaf) 449 23041 .leaf) 450 5633 (.fork .leaf 452 5635 .leaf)) 454 32257 (.fork (.fork .leaf 456 34305 .leaf) 457 38913 (.fork .leaf 458 11265 .leaf)))) 460 11267 (.fork (.fork (.fork (.fork (.fork .leaf 462 44033 .leaf) 512 16386 .leaf) 513 21506 (.fork .leaf 514 2050 .leaf)) 516 2053 (.fork (.fork .leaf 518 30210 .leaf) 520 62465 (.fork .leaf 521 34818 .leaf))) 522 7170 (.fork (.fork (.fork (.fork .leaf 524 7173 .leaf) 526 35842 .leaf) 528 33282 (.fork .leaf 544 17410 .leaf)) 545 22530 (.fork (.fork .leaf 546 3074 .leaf) 548 3077 (.fork .leaf 550 31234 .leaf)))))) 552 34817 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 553 63489 .leaf) 554 9218 .leaf) 556 9221 (.fork .leaf 558 39426 .leaf)) 560 33794 (.fork (.fork .leaf 561 38402 .leaf) 576 2 (.fork .leaf 577 1026 .leaf))) 578 4098 (.fork (.fork (.fork (.fork .leaf 580 4613 .leaf) 582 6146 .leaf) 584 7169 (.fork .leaf 585 9217 .leaf)) 586 42497 (.fork (.fork .leaf 588 43010 .leaf) 590 11778 (.fork .leaf 592 6658 .leaf)))) 593 8706 (.fork (.fork (.fork (.fork (.fork .leaf 594 10754 .leaf) 640 5 .leaf) 641 1029 (.fork .leaf 642 4610 .leaf)) 644 4101 (.fork (.fork .leaf 646 6149 .leaf) 648 7171 (.fork .leaf 649 9219 .leaf))) 650 43009 (.fork (.fork (.fork (.fork .leaf 652 42499 .leaf) 654 11781 .leaf) 656 6661 (.fork .leaf 657 8709 .leaf)) 658 41986 (.fork (.fork .leaf 660 10757 .leaf) 704 18434 (.fork .leaf 705 23042 .leaf))))) 706 5634 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 708 5637 .leaf) 710 32258 .leaf) 712 35841 (.fork .leaf 713 39425 .leaf)) 714 11777 (.fork (.fork .leaf 716 11779 .leaf) 718 64001 (.fork .leaf 720 34306 .leaf))) 721 38914 (.fork (.fork (.fork (.fork .leaf 722 11266 .leaf) 724 11269 .leaf) 726 44034 (.fork .leaf 768 51201 .leaf)) 769 55809 (.fork (.fork .leaf 770 26113 .leaf) 772 26115 (.fork .leaf 774 59905 .leaf)))) 776 36865 (.fork (.fork (.fork (.fork (.fork .leaf 777 40449 .leaf) 778 12289 .leaf) 780 12291 (.fork .leaf 782 44545 .leaf)) 784 36866 (.fork (.fork .leaf 785 40450 .leaf) 786 12290 (.fork .leaf 788 12293 .leaf))) 790 44546 (.fork (.fork (.fork (.fork .leaf 792 64513 .leaf) 800 52225 .leaf) 801 56833 (.fork .leaf 802 27137 .leaf)) 804 27139 (.fork (.fork .leaf 806 60929 .leaf) 808 37377 (.fork .leaf 809 40961 .leaf))))))) 810 12801 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 812 12803 .leaf) 814 45057 .leaf) 816 37378 (.fork .leaf 817 40962 .leaf)) 818 12802 (.fork (.fork .leaf 820 12805 .leaf) 822 45058 (.fork .leaf 824 65025 .leaf))) 825 66049 (.fork (.fork (.fork (.fork .leaf 832 19457 .leaf) 833 24065 .leaf) 834 28161 (.fork .leaf 836 28675 .leaf)) 838 32769 (.fork (.fork .leaf 840 8193 .leaf) 841 10241 (.fork .leaf 842 13313 .leaf)))) 844 13827 (.fork (.fork (.fork (.fork (.fork .leaf 846 14849 .leaf) 848 8194 .leaf) 849 10242 (.fork .leaf 850 13314 .leaf)) 852 13829 (.fork (.fork .leaf 854 14850 .leaf) 856 46081 (.fork .leaf 857 46593 .leaf))) 858 47105 (.fork (.fork (.fork (.fork .leaf 896 19459 .leaf) 897 24067 .leaf) 898 28673 (.fork .leaf 900 28163 .leaf)) 902 32771 (.fork (.fork .leaf 904 8195 .leaf) 905 10243 (.fork .leaf 906 13825 .leaf))))) 908 13315 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 910 14851 .leaf) 912 8197 .leaf) 913 10245 (.fork .leaf 914 13826 .leaf)) 916 13317 (.fork (.fork .leaf 918 14853 .leaf) 920 46083 (.fork .leaf 921 46595 .leaf))) 922 67073 (.fork (.fork (.fork (.fork .leaf 924 47107 .leaf) 960 53249 .leaf) 961 57345 (.fork .leaf 962 29697 .leaf)) 964 29699 (.fork (.fork .leaf 966 61953 .leaf) 968 37889 (.fork .leaf 969 41473 .leaf)))) 970 14337 (.fork (.fork (.fork (.fork (.fork .leaf 972 14339 .leaf) 974 45569 .leaf) 976 37890 (.fork .leaf 977 41474 .leaf)) 978 14338 (.fork (.fork .leaf 980 14341 .leaf) 982 45570 (.fork .leaf 984 65537 .leaf))) 985 66561 (.fork (.fork (.fork (.fork .leaf 986 47617 .leaf) 988 47619 .leaf) 990 67585 (.fork .leaf 1024 48641 .leaf)) 1056 49665 (.fork (.fork .leaf 1088 15873 .leaf) 1089 20993 (.fork .leaf 1152 15875 .leaf)))))) 1153 20995 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1154 58881 .leaf) 1216 50689 .leaf) 1217 55297 (.fork .leaf 1280 16897 .leaf)) 1281 22017 (.fork (.fork .leaf 1282 2561 .leaf) 1284 2563 (.fork .leaf 1286 30721 .leaf))) 1312 17921 (.fork (.fork (.fork (.fork .leaf 1314 3585 .leaf) 1316 3587 .leaf) 1318 31745 (.fork .leaf 1344 513 .leaf)) 1345 1537 (.fork (.fork .leaf 1348 5123 .leaf) 1408 515 (.fork .leaf 1409 1539 .leaf)))) 1410 5121 (.fork (.fork (.fork (.fork (.fork .leaf 1472 18945 .leaf) 1473 23553 .leaf) 1536 16898 (.fork .leaf 1537 22018 .leaf)) 1538 2562 (.fork (.fork .leaf 1540 2565 .leaf) 1542 30722 (.fork .leaf 1544 62977 .leaf))) 1545 35330 (.fork (.fork (.fork (.fork .leaf 1546 7682 .leaf) 1548 7685 .leaf) 1550 36354 (.fork .leaf 1568 17922 .leaf)) 1570 3586 (.fork (.fork .leaf 1572 3589 .leaf) 1574 31746 (.fork .leaf 1576 35329 .leaf))))) 1578 9730 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1580 9733 .leaf) 1582 39938 .leaf) 1600 514 (.fork .leaf 1601 1538 .leaf)) 1604 5125 (.fork (.fork .leaf 1608 7681 .leaf) 1609 9729 (.fork .leaf 1612 43522 .leaf))) 1664 517 (.fork (.fork (.fork (.fork .leaf 1665 1541 .leaf) 1666 5122 .leaf) 1672 7683 (.fork .leaf 1673 9731 .leaf)) 1674 43521 (.fork (.fork .leaf 1728 18946 .leaf) 1729 23554 (.fork .leaf 1736 36353 .leaf)))) 1737 39937 (.fork (.fork (.fork (.fork (.fork .leaf 1792 51713 .leaf) 1793 56321 .leaf) 1794 26625 (.fork .leaf 1796 26627 .leaf)) 1798 60417 (.fork (.fork .leaf 1824 52737 .leaf) 1826 27649 (.fork .leaf 1828 27651 .leaf))) 1830 61441 (.fork (.fork (.fork (.fork .leaf 1856 19969 .leaf) 1857 24577 .leaf) 1860 29187 (.fork .leaf 1920 19971 .leaf)) 1921 24579 (.fork (.fork .leaf 1922 29185 .leaf) 1984 53761 (.fork .leaf 1985 57857 .leaf))))))))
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

theorem tests0 : (pairs 3).all (oneTest 3 position a0) = true := by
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

theorem tests1 : (pairs 3).all (oneTest 3 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 3 data (motion a0) :=
  single_checks (by decide : 3 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 3 data (motion a1) :=
  single_checks (by decide : 3 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 3 data :=
  built (by decide : 3 < 1024) gen0 gen1
def allData := replaceOne 3 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K3
