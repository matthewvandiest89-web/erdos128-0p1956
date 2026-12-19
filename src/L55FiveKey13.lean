import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 198 test pairs, 111 leaders, 10044 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K13
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 44545 .leaf) 32 1 (.fork .leaf 33 6145 .leaf)) 64 2 (.fork (.fork .leaf 65 48641 .leaf) 66 6146 .leaf)) 128 1025 (.fork (.fork (.fork .leaf 129 6657 .leaf) 130 8194 .leaf) 132 18433 (.fork (.fork .leaf 160 2049 .leaf) 161 7681 .leaf))) 162 9218 (.fork (.fork (.fork (.fork .leaf 164 18945 .leaf) 165 27649 .leaf) 256 1026 (.fork (.fork .leaf 257 8193 .leaf) 258 6658 .leaf)) 260 49665 (.fork (.fork (.fork .leaf 261 19458 .leaf) 264 18434 .leaf) 320 2050 (.fork (.fork .leaf 321 9217 .leaf) 322 7682 .leaf)))) 324 19457 (.fork (.fork (.fork (.fork (.fork .leaf 325 50689 .leaf) 328 18946 (.fork .leaf 330 27650 .leaf)) 384 45569 (.fork (.fork .leaf 385 10241 .leaf) 386 10242 .leaf)) 388 20481 (.fork (.fork (.fork .leaf 389 28161 .leaf) 392 20482 .leaf) 394 28162 (.fork (.fork .leaf 396 51713 .leaf) 512 46593 .leaf))) 513 11265 (.fork (.fork (.fork (.fork .leaf 514 11266 .leaf) 516 20993 .leaf) 517 28673 (.fork (.fork .leaf 520 20994 .leaf) 522 28674 .leaf)) 524 52225 (.fork (.fork (.fork .leaf 528 53761 .leaf) 544 3073 .leaf) 545 12289 (.fork (.fork .leaf 546 12802 .leaf) 548 22017 .leaf))))) 549 29697 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 552 23042 .leaf) 554 30210 (.fork .leaf 556 34817 .leaf)) 560 36865 (.fork (.fork .leaf 561 38401 .leaf) 576 3074 .leaf)) 577 12801 (.fork (.fork (.fork .leaf 578 12290 .leaf) 580 23041 .leaf) 581 30209 (.fork (.fork .leaf 584 22018 .leaf) 586 29698 .leaf))) 588 34818 (.fork (.fork (.fork (.fork .leaf 592 36866 .leaf) 593 54785 .leaf) 594 38402 (.fork (.fork .leaf 640 4097 .leaf) 641 13825 .leaf)) 642 15362 (.fork (.fork (.fork .leaf 644 24065 .leaf) 645 31233 .leaf) 648 25090 (.fork (.fork .leaf 650 32258 .leaf) 652 35841 .leaf)))) 656 37377 (.fork (.fork (.fork (.fork (.fork .leaf 657 38913 .leaf) 658 39938 (.fork .leaf 660 41473 .leaf)) 672 5121 (.fork (.fork .leaf 673 14849 .leaf) 674 16386 .leaf)) 676 24577 (.fork (.fork (.fork .leaf 677 31745 .leaf) 680 26114 .leaf) 682 33282 (.fork (.fork .leaf 684 36353 .leaf) 688 37889 .leaf))) 689 39425 (.fork (.fork (.fork (.fork .leaf 690 40450 .leaf) 692 41985 .leaf) 693 43521 (.fork (.fork .leaf 768 4098 .leaf) 769 15361 .leaf)) 770 13826 (.fork (.fork (.fork .leaf 772 25089 .leaf) 773 32257 .leaf) 776 24066 (.fork (.fork .leaf 778 31234 .leaf) 780 35842 .leaf)))))) 784 37378 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 785 39937 .leaf) 786 38914 (.fork .leaf 788 55297 .leaf)) 789 42498 (.fork (.fork .leaf 792 41474 .leaf) 832 5122 .leaf)) 833 16385 (.fork (.fork (.fork .leaf 834 14850 .leaf) 836 26113 .leaf) 837 33281 (.fork (.fork .leaf 840 24578 .leaf) 842 31746 .leaf))) 844 36354 (.fork (.fork (.fork (.fork .leaf 848 37890 .leaf) 849 40449 .leaf) 850 39426 (.fork (.fork .leaf 852 42497 .leaf) 853 55809 .leaf)) 856 41986 (.fork (.fork (.fork .leaf 858 43522 .leaf) 896 47617 .leaf) 897 17409 (.fork (.fork .leaf 898 17410 .leaf) 900 27137 .leaf)))) 901 34305 (.fork (.fork (.fork (.fork (.fork .leaf 904 27138 .leaf) 906 34306 (.fork .leaf 908 53249 .leaf)) 912 54273 (.fork (.fork .leaf 913 40961 .leaf) 914 40962 .leaf)) 916 43009 (.fork (.fork (.fork .leaf 917 44033 .leaf) 920 43010 .leaf) 922 44034 (.fork (.fork .leaf 924 56321 .leaf) 1024 45057 .leaf))) 1056 513 (.fork (.fork (.fork (.fork .leaf 1088 514 .leaf) 1089 49153 .leaf) 1152 1537 (.fork (.fork .leaf 1153 7169 .leaf) 1154 8706 .leaf)) 1184 2561 (.fork (.fork (.fork .leaf 1186 9730 .leaf) 1280 1538 .leaf) 1281 8705 (.fork (.fork .leaf 1282 7170 .leaf) 1284 50177 .leaf))))) 1285 19970 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1344 2562 .leaf) 1345 9729 (.fork .leaf 1348 19969 .leaf)) 1349 51201 (.fork (.fork .leaf 1408 46081 .leaf) 1409 10753 .leaf)) 1410 10754 (.fork (.fork (.fork .leaf 1536 47105 .leaf) 1537 11777 .leaf) 1538 11778 (.fork (.fork .leaf 1540 21505 .leaf) 1541 29185 .leaf))) 1544 21506 (.fork (.fork (.fork (.fork .leaf 1546 29186 .leaf) 1548 52737 .leaf) 1568 3585 (.fork (.fork .leaf 1570 13314 .leaf) 1572 22529 .leaf)) 1576 23554 (.fork (.fork (.fork .leaf 1578 30722 .leaf) 1580 35329 .leaf) 1600 3586 (.fork (.fork .leaf 1601 13313 .leaf) 1604 23553 .leaf)))) 1605 30721 (.fork (.fork (.fork (.fork (.fork .leaf 1608 22530 .leaf) 1612 35330 .leaf) 1664 4609 (.fork (.fork .leaf 1665 14337 .leaf) 1666 15874 .leaf)) 1672 25602 (.fork (.fork (.fork .leaf 1674 32770 .leaf) 1696 5633 .leaf) 1698 16898 (.fork (.fork .leaf 1704 26626 .leaf) 1706 33794 .leaf))) 1792 4610 (.fork (.fork (.fork (.fork .leaf 1793 15873 .leaf) 1794 14338 .leaf) 1796 25601 (.fork (.fork .leaf 1797 32769 .leaf) 1856 5634 .leaf)) 1857 16897 (.fork (.fork (.fork .leaf 1860 26625 .leaf) 1861 33793 .leaf) 1920 48129 (.fork (.fork .leaf 1921 17921 .leaf) 1922 17922 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 0 1 * Equiv.swap 2 3
def lift0 (l r : Bool) : P :=
  Equiv.swap 0 1 * Equiv.swap 2 3 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 13).all (oneTest 13 position a0) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a0) steps

theorem gen0 : GoodMove 13 data (motion a0) :=
  single_checks (by decide : 13 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem valid : Valid 13 data :=
  built (by decide : 13 < 1024) gen0 gen0
def allData := replaceOne 13 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K13
