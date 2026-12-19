import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 395 test pairs, 81 leaders, 11324 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K1
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 37377 .leaf) 32 31233 (.fork .leaf 33 33281 .leaf)) 64 31234 (.fork (.fork .leaf 65 39425 .leaf) 66 33282 .leaf)) 128 23553 (.fork (.fork (.fork .leaf 129 5633 .leaf) 130 5640 .leaf) 132 25601 (.fork (.fork .leaf 160 3585 .leaf) 161 6657 .leaf))) 162 7176 (.fork (.fork (.fork (.fork .leaf 164 10753 .leaf) 165 13313 .leaf) 192 3592 (.fork (.fork .leaf 193 7169 .leaf) 194 6664 .leaf)) 196 10760 (.fork (.fork (.fork .leaf 197 28673 .leaf) 198 13320 .leaf) 256 23556 (.fork (.fork .leaf 257 5636 .leaf) 258 5637 .leaf)))) 260 26113 (.fork (.fork (.fork (.fork (.fork .leaf 261 12 .leaf) 262 5 (.fork .leaf 264 25604 .leaf)) 288 3588 (.fork (.fork .leaf 289 6660 .leaf) 290 7173 .leaf)) 292 1 (.fork (.fork (.fork .leaf 293 13825 .leaf) 294 14344 .leaf) 296 10756 (.fork (.fork .leaf 297 13316 .leaf) 320 3589 .leaf))) 321 7172 (.fork (.fork (.fork (.fork .leaf 322 6661 .leaf) 324 8 .leaf) 325 14337 (.fork (.fork .leaf 326 13829 .leaf) 328 10757 .leaf)) 329 28676 (.fork (.fork (.fork .leaf 330 13317 .leaf) 384 24577 .leaf) 385 8193 (.fork (.fork .leaf 386 8197 .leaf) 388 11265 .leaf))))) 389 1537 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 390 1544 .leaf) 392 11269 (.fork .leaf 393 1548 .leaf)) 394 1541 (.fork (.fork .leaf 396 29185 .leaf) 416 4609 .leaf)) 417 9217 (.fork (.fork (.fork .leaf 418 9733 .leaf) 420 1025 .leaf) 421 2049 (.fork (.fork .leaf 422 2568 .leaf) 424 1036 .leaf))) 425 2060 (.fork (.fork (.fork (.fork .leaf 426 2565 .leaf) 428 19457 .leaf) 429 20481 (.fork (.fork .leaf 448 4613 .leaf) 449 9729 .leaf)) 450 9221 (.fork (.fork (.fork .leaf 452 1032 .leaf) 453 2561 .leaf) 454 2056 (.fork (.fork .leaf 456 1029 .leaf) 457 2572 .leaf)))) 458 2053 (.fork (.fork (.fork (.fork (.fork .leaf 460 19461 .leaf) 461 30721 .leaf) 462 20485 (.fork (.fork .leaf 512 23554 .leaf) 513 5641 .leaf)) 514 5634 (.fork (.fork (.fork .leaf 516 26114 .leaf) 517 16 .leaf) 518 2 (.fork (.fork .leaf 520 26116 .leaf) 521 9 .leaf))) 522 6 (.fork (.fork (.fork (.fork .leaf 524 27138 .leaf) 525 11785 .leaf) 526 11778 (.fork (.fork .leaf 528 25602 .leaf) 544 3593 .leaf)) 545 6665 (.fork (.fork (.fork .leaf 546 7170 .leaf) 548 3 .leaf) 549 13827 (.fork (.fork .leaf 550 14352 .leaf) 552 4 .leaf)))))) 553 13828 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 554 14345 .leaf) 556 15369 (.fork .leaf 557 16393 .leaf)) 558 16905 (.fork (.fork .leaf 560 10761 .leaf) 561 13321 .leaf)) 576 3586 (.fork (.fork (.fork .leaf 577 7177 .leaf) 578 6658 .leaf) 580 17 (.fork (.fork .leaf 581 14338 .leaf) 582 13826 .leaf))) 584 13 (.fork (.fork (.fork (.fork .leaf 585 14340 .leaf) 586 13830 .leaf) 588 15362 (.fork (.fork .leaf 589 16898 .leaf) 590 16386 .leaf)) 592 10754 (.fork (.fork (.fork .leaf 593 28674 .leaf) 594 13314 .leaf) 640 24578 (.fork (.fork .leaf 641 8195 .leaf) 642 8194 .leaf)))) 644 11267 (.fork (.fork (.fork (.fork (.fork .leaf 645 1539 .leaf) 646 1553 (.fork .leaf 648 27140 .leaf)) 649 15364 (.fork (.fork .leaf 650 15365 .leaf) 652 29697 .leaf)) 653 3075 (.fork (.fork (.fork .leaf 654 3089 .leaf) 656 11266 .leaf) 657 1552 (.fork (.fork .leaf 658 1538 .leaf) 660 29186 .leaf))) 672 4611 (.fork (.fork (.fork (.fork .leaf 673 9219 .leaf) 674 9730 .leaf) 676 1027 (.fork (.fork .leaf 677 2051 .leaf) 678 2577 .leaf)) 680 11780 (.fork (.fork (.fork .leaf 681 16388 .leaf) 682 16901 .leaf) 684 3073 (.fork (.fork .leaf 685 20993 .leaf) 686 21507 .leaf))))) 688 1040 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 689 2064 .leaf) 690 2562 (.fork .leaf 692 19459 .leaf)) 693 20483 (.fork (.fork .leaf 704 4610 .leaf) 705 9731 .leaf)) 706 9218 (.fork (.fork (.fork .leaf 708 1041 .leaf) 709 2563 .leaf) 710 2065 (.fork (.fork .leaf 712 11781 .leaf) 713 16900 .leaf))) 714 16389 (.fork (.fork (.fork (.fork .leaf 716 3080 .leaf) 717 21505 .leaf) 718 21000 (.fork (.fork .leaf 720 1026 .leaf) 721 2576 .leaf)) 722 2050 (.fork (.fork (.fork .leaf 724 19458 .leaf) 725 30722 .leaf) 726 20482 (.fork (.fork .leaf 768 24580 .leaf) 769 8196 .leaf)))) 770 8198 (.fork (.fork (.fork (.fork (.fork .leaf 772 27137 .leaf) 773 15361 .leaf) 774 15368 (.fork (.fork .leaf 776 11268 .leaf) 777 1540 .leaf)) 778 1549 (.fork (.fork (.fork .leaf 780 29700 .leaf) 781 3076 .leaf) 782 3085 (.fork (.fork .leaf 784 11270 .leaf) 785 1545 .leaf))) 786 1542 (.fork (.fork (.fork (.fork .leaf 788 29698 .leaf) 789 3081 .leaf) 790 3078 (.fork (.fork .leaf 792 29188 .leaf) 800 4612 .leaf)) 801 9220 (.fork (.fork (.fork .leaf 802 9734 .leaf) 804 11777 .leaf) 805 16385 (.fork (.fork .leaf 806 16904 .leaf) 808 1028 .leaf))))))) 809 2052 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 810 2573 .leaf) 812 3084 (.fork .leaf 813 20996 .leaf)) 814 21508 (.fork (.fork .leaf 816 1033 .leaf) 817 2057 .leaf)) 818 2566 (.fork (.fork (.fork .leaf 820 3088 .leaf) 821 21001 .leaf) 822 21506 (.fork (.fork .leaf 824 19460 .leaf) 825 20484 .leaf))) 832 4614 (.fork (.fork (.fork (.fork .leaf 833 9732 .leaf) 834 9222 .leaf) 836 11784 (.fork (.fork .leaf 837 16897 .leaf) 838 16392 .leaf)) 840 1037 (.fork (.fork (.fork .leaf 841 2564 .leaf) 842 2061 .leaf) 844 3077 (.fork (.fork .leaf 845 21516 .leaf) 846 20997 .leaf)))) 848 1030 (.fork (.fork (.fork (.fork (.fork .leaf 849 2569 .leaf) 850 2054 (.fork .leaf 852 3074 .leaf)) 853 21510 (.fork (.fork .leaf 854 20994 .leaf) 856 19462 .leaf)) 857 30724 (.fork (.fork (.fork .leaf 858 20486 .leaf) 896 38401 .leaf) 897 33793 (.fork (.fork .leaf 898 33794 .leaf) 900 28161 .leaf))) 901 17921 (.fork (.fork (.fork (.fork .leaf 902 17928 .leaf) 904 28164 .leaf) 905 17924 (.fork (.fork .leaf 906 17925 .leaf) 908 30209 .leaf)) 909 22017 (.fork (.fork (.fork .leaf 910 22021 .leaf) 912 28162 .leaf) 913 17929 (.fork (.fork .leaf 914 17922 .leaf) 916 30210 .leaf))))) 917 22019 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 918 22018 .leaf) 920 30212 (.fork .leaf 921 22020 .leaf)) 922 22022 (.fork (.fork .leaf 924 40449 .leaf) 928 32257 .leaf)) 929 34817 (.fork (.fork (.fork .leaf 930 35330 .leaf) 932 12801 .leaf) 933 18433 (.fork (.fork .leaf 934 18952 .leaf) 936 12804 .leaf))) 937 18436 (.fork (.fork (.fork (.fork .leaf 938 18949 .leaf) 940 19969 .leaf) 941 22529 (.fork (.fork .leaf 942 23045 .leaf) 944 12809 .leaf)) 945 18441 (.fork (.fork (.fork .leaf 946 18946 .leaf) 948 19971 .leaf) 949 22531 (.fork (.fork .leaf 950 23042 .leaf) 952 19972 .leaf)))) 953 22532 (.fork (.fork (.fork (.fork (.fork .leaf 954 23046 .leaf) 956 36353 .leaf) 957 36865 (.fork (.fork .leaf 960 32258 .leaf) 961 35329 .leaf)) 962 34818 (.fork (.fork (.fork .leaf 964 12808 .leaf) 965 18945 .leaf) 966 18440 (.fork (.fork .leaf 968 12805 .leaf) 969 18948 .leaf))) 970 18437 (.fork (.fork (.fork (.fork .leaf 972 19973 .leaf) 973 23041 .leaf) 974 22533 (.fork (.fork .leaf 976 12802 .leaf) 977 18953 .leaf)) 978 18434 (.fork (.fork (.fork .leaf 980 19970 .leaf) 981 23043 .leaf) 982 22530 (.fork (.fork .leaf 984 19974 .leaf) 985 23044 .leaf)))))) 986 22534 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 988 36354 .leaf) 989 40961 (.fork .leaf 990 36866 .leaf)) 1024 37889 (.fork (.fork .leaf 1056 31745 .leaf) 1088 31746 .leaf)) 1089 39937 (.fork (.fork (.fork .leaf 1152 24065 .leaf) 1153 6145 .leaf) 1154 6152 (.fork (.fork .leaf 1184 4097 .leaf) 1186 7688 .leaf))) 1216 4104 (.fork (.fork (.fork (.fork .leaf 1217 7681 .leaf) 1280 24068 .leaf) 1281 6148 (.fork (.fork .leaf 1282 6149 .leaf) 1284 26625 .leaf)) 1285 524 (.fork (.fork (.fork .leaf 1286 517 .leaf) 1312 4100 .leaf) 1314 7685 (.fork (.fork .leaf 1316 513 .leaf) 1318 14856 .leaf)))) 1344 4101 (.fork (.fork (.fork (.fork (.fork .leaf 1345 7684 .leaf) 1348 520 (.fork .leaf 1349 14849 .leaf)) 1408 25089 (.fork (.fork .leaf 1409 8705 .leaf) 1410 8709 .leaf)) 1440 5121 (.fork (.fork (.fork .leaf 1442 10245 .leaf) 1472 5125 .leaf) 1473 10241 (.fork (.fork .leaf 1536 24066 .leaf) 1537 6153 .leaf))) 1538 6146 (.fork (.fork (.fork (.fork .leaf 1540 26626 .leaf) 1541 528 .leaf) 1542 514 (.fork (.fork .leaf 1544 26628 .leaf) 1545 521 .leaf)) 1546 518 (.fork (.fork (.fork .leaf 1548 27650 .leaf) 1549 12297 .leaf) 1550 12290 (.fork (.fork .leaf 1568 4105 .leaf) 1570 7682 .leaf))))) 1572 515 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1574 14864 .leaf) 1576 516 (.fork .leaf 1578 14857 .leaf)) 1580 15881 (.fork (.fork .leaf 1582 17417 .leaf) 1600 4098 .leaf)) 1601 7689 (.fork (.fork (.fork .leaf 1604 529 .leaf) 1605 14850 .leaf) 1608 525 (.fork (.fork .leaf 1609 14852 .leaf) 1612 15874 .leaf))) 1613 17410 (.fork (.fork (.fork (.fork .leaf 1664 25090 .leaf) 1665 8707 .leaf) 1666 8706 (.fork (.fork .leaf 1672 27652 .leaf) 1673 15876 .leaf)) 1674 15877 (.fork (.fork (.fork .leaf 1696 5123 .leaf) 1698 10242 .leaf) 1704 12292 (.fork (.fork .leaf 1706 17413 .leaf) 1728 5122 .leaf)))) 1729 10243 (.fork (.fork (.fork (.fork (.fork .leaf 1736 12293 .leaf) 1737 17412 .leaf) 1792 25092 (.fork (.fork .leaf 1793 8708 .leaf) 1794 8710 .leaf)) 1796 27649 (.fork (.fork (.fork .leaf 1797 15873 .leaf) 1798 15880 .leaf) 1824 5124 (.fork (.fork .leaf 1826 10246 .leaf) 1828 12289 .leaf))) 1830 17416 (.fork (.fork (.fork (.fork .leaf 1856 5126 .leaf) 1857 10244 .leaf) 1860 12296 (.fork (.fork .leaf 1861 17409 .leaf) 1920 38913 .leaf)) 1921 34305 (.fork (.fork (.fork .leaf 1922 34306 .leaf) 1952 32769 .leaf) 1954 35842 (.fork (.fork .leaf 1984 32770 .leaf) 1985 35841 .leaf))))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 4
def lift0 (l r : Bool) : P :=
  Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 1).all (oneTest 1 position a0) = true := by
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

theorem tests1 : (pairs 1).all (oneTest 1 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 1 data (motion a0) :=
  single_checks (by decide : 1 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 1 data (motion a1) :=
  single_checks (by decide : 1 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 1 data :=
  built (by decide : 1 < 1024) gen0 gen1
def allData := replaceOne 1 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K1
