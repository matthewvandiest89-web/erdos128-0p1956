import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 157 test pairs, 109 leaders, 7171 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K77
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 24577 .leaf) 32 25601 .leaf) 33 32769 (.fork .leaf 64 26625 .leaf)) 65 33281 (.fork (.fork (.fork .leaf 66 38913 .leaf) 128 27649 .leaf) 129 34305 (.fork .leaf 130 39425 .leaf))) 132 44033 (.fork (.fork (.fork (.fork .leaf 160 28673 .leaf) 161 35329 .leaf) 162 40449 (.fork .leaf 164 44545 .leaf)) 165 47617 (.fork (.fork (.fork .leaf 256 1 .leaf) 257 3073 .leaf) 258 6145 (.fork .leaf 260 8705 .leaf)))) 261 11265 (.fork (.fork (.fork (.fork (.fork .leaf 264 13825 .leaf) 320 1025 .leaf) 321 4097 (.fork .leaf 322 7169 .leaf)) 324 9729 (.fork (.fork (.fork .leaf 325 12289 .leaf) 328 14337 .leaf) 330 18945 (.fork .leaf 384 2049 .leaf))) 385 5121 (.fork (.fork (.fork (.fork .leaf 386 7681 .leaf) 388 10753 .leaf) 389 13313 (.fork .leaf 392 14849 .leaf)) 394 19457 (.fork (.fork (.fork .leaf 396 22529 .leaf) 512 2 .leaf) 513 3074 (.fork .leaf 514 6146 .leaf))))) 516 8706 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 517 11266 .leaf) 520 50689 .leaf) 522 15362 (.fork .leaf 524 16386 .leaf)) 528 13826 (.fork (.fork (.fork .leaf 576 1026 .leaf) 577 4098 .leaf) 578 7170 (.fork .leaf 580 9730 .leaf))) 581 12290 (.fork (.fork (.fork (.fork .leaf 584 15361 .leaf) 586 51713 .leaf) 588 19970 (.fork .leaf 592 14338 .leaf)) 594 18946 (.fork (.fork (.fork .leaf 640 2050 .leaf) 641 5122 .leaf) 642 7682 (.fork .leaf 644 10754 .leaf)))) 645 13314 (.fork (.fork (.fork (.fork (.fork .leaf 648 16385 .leaf) 650 19969 .leaf) 652 52225 (.fork .leaf 656 14850 .leaf)) 658 19458 (.fork (.fork (.fork .leaf 660 22530 .leaf) 768 29697 .leaf) 769 35841 (.fork .leaf 770 41473 .leaf))) 772 45057 (.fork (.fork (.fork (.fork .leaf 773 48129 .leaf) 776 17409 .leaf) 778 20993 (.fork .leaf 780 23041 .leaf)) 784 17410 (.fork (.fork .leaf 786 20994 .leaf) 788 23042 (.fork .leaf 792 52737 .leaf)))))) 832 30721 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 833 36865 .leaf) 834 42497 .leaf) 836 46081 (.fork .leaf 837 49153 .leaf)) 840 17921 (.fork (.fork (.fork .leaf 842 21505 .leaf) 844 23553 .leaf) 848 17922 (.fork .leaf 850 21506 .leaf))) 852 23554 (.fork (.fork (.fork (.fork .leaf 856 53249 .leaf) 858 54273 .leaf) 896 31745 (.fork .leaf 897 37889 .leaf)) 898 43009 (.fork (.fork (.fork .leaf 900 47105 .leaf) 901 50177 .leaf) 904 18433 (.fork .leaf 906 22017 .leaf)))) 908 24065 (.fork (.fork (.fork (.fork (.fork .leaf 912 18434 .leaf) 914 22018 .leaf) 916 24066 (.fork .leaf 920 53761 .leaf)) 922 54785 (.fork (.fork (.fork .leaf 924 55297 .leaf) 1024 25089 .leaf) 1056 26113 (.fork .leaf 1088 27137 .leaf))) 1089 33793 (.fork (.fork (.fork (.fork .leaf 1152 28161 .leaf) 1153 34817 .leaf) 1154 39937 (.fork .leaf 1184 29185 .leaf)) 1186 40961 (.fork (.fork (.fork .leaf 1280 513 .leaf) 1281 3585 .leaf) 1282 6657 (.fork .leaf 1284 9217 .leaf))))) 1285 11777 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1344 1537 .leaf) 1345 4609 .leaf) 1348 10241 (.fork .leaf 1349 12801 .leaf)) 1408 2561 (.fork (.fork (.fork .leaf 1409 5633 .leaf) 1410 8193 .leaf) 1536 514 (.fork .leaf 1537 3586 .leaf))) 1538 6658 (.fork (.fork (.fork (.fork .leaf 1540 9218 .leaf) 1541 11778 .leaf) 1544 51201 (.fork .leaf 1546 15874 .leaf)) 1548 16898 (.fork (.fork (.fork .leaf 1600 1538 .leaf) 1601 4610 .leaf) 1604 10242 (.fork .leaf 1605 12802 .leaf)))) 1608 15873 (.fork (.fork (.fork (.fork (.fork .leaf 1612 20482 .leaf) 1664 2562 .leaf) 1665 5634 (.fork .leaf 1666 8194 .leaf)) 1672 16897 (.fork (.fork (.fork .leaf 1674 20481 .leaf) 1792 30209 .leaf) 1793 36353 (.fork .leaf 1794 41985 .leaf))) 1796 45569 (.fork (.fork (.fork (.fork .leaf 1797 48641 .leaf) 1856 31233 .leaf) 1857 37377 (.fork .leaf 1860 46593 .leaf)) 1861 49665 (.fork (.fork .leaf 1920 32257 .leaf) 1921 38401 (.fork .leaf 1922 43521 .leaf)))))))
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

theorem tests0 : (pairs 77).all (oneTest 77 position a0) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a0) steps

theorem gen0 : GoodMove 77 data (motion a0) :=
  single_checks (by decide : 77 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem valid : Valid 77 data :=
  built (by decide : 77 < 1024) gen0 gen0
def allData := replaceOne 77 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K77
