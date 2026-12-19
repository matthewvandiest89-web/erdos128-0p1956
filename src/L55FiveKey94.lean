import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 122 test pairs, 91 leaders, 4682 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K94
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 15873 .leaf) 32 16897 (.fork .leaf 33 24065 .leaf)) 64 17921 (.fork (.fork .leaf 65 24577 .leaf) 66 30209 (.fork .leaf 96 18945 .leaf))) 97 25601 (.fork (.fork (.fork .leaf 98 30721 .leaf) 99 34817 (.fork .leaf 128 1 .leaf)) 129 2049 (.fork (.fork .leaf 130 4097 .leaf) 131 6145 (.fork .leaf 132 8193 .leaf)))) 256 2 (.fork (.fork (.fork (.fork .leaf 257 2050 .leaf) 258 4098 (.fork .leaf 259 6146 .leaf)) 260 38913 (.fork (.fork .leaf 264 8194 .leaf) 384 19969 (.fork .leaf 385 26113 .leaf))) 386 31233 (.fork (.fork (.fork .leaf 387 35329 .leaf) 388 8705 (.fork .leaf 392 8706 .leaf)) 396 39937 (.fork (.fork .leaf 512 20993 .leaf) 513 27137 .leaf)))) 514 32257 (.fork (.fork (.fork (.fork (.fork .leaf 515 36353 .leaf) 516 9217 (.fork .leaf 520 9218 .leaf)) 524 40449 (.fork (.fork .leaf 528 43009 .leaf) 576 22017 (.fork .leaf 577 28161 .leaf))) 578 33281 (.fork (.fork (.fork .leaf 579 37377 .leaf) 580 10241 (.fork .leaf 584 10242 .leaf)) 588 41473 (.fork (.fork .leaf 592 43521 .leaf) 594 44545 (.fork .leaf 640 1025 .leaf)))) 641 3073 (.fork (.fork (.fork (.fork .leaf 642 5121 .leaf) 643 7169 (.fork .leaf 644 11265 .leaf)) 648 11778 (.fork (.fork .leaf 652 13313 .leaf) 656 13825 (.fork .leaf 658 14337 .leaf))) 660 14849 (.fork (.fork (.fork .leaf 768 1026 .leaf) 769 3074 (.fork .leaf 770 5122 .leaf)) 771 7170 (.fork (.fork .leaf 772 11777 .leaf) 776 11266 .leaf))))) 780 13314 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 784 13826 .leaf) 786 14338 (.fork .leaf 788 45569 .leaf)) 792 14850 (.fork (.fork .leaf 896 23041 .leaf) 897 29185 (.fork .leaf 898 33793 .leaf))) 899 37889 (.fork (.fork (.fork .leaf 900 12801 .leaf) 904 12802 (.fork .leaf 908 42497 .leaf)) 912 44033 (.fork (.fork .leaf 914 45057 .leaf) 916 15361 (.fork .leaf 920 15362 .leaf)))) 924 46081 (.fork (.fork (.fork (.fork .leaf 1024 16385 .leaf) 1056 17409 (.fork .leaf 1088 18433 .leaf)) 1089 25089 (.fork (.fork .leaf 1120 19457 .leaf) 1152 513 (.fork .leaf 1153 2561 .leaf))) 1154 4609 (.fork (.fork (.fork .leaf 1155 6657 .leaf) 1280 514 (.fork .leaf 1281 2562 .leaf)) 1282 4610 (.fork (.fork .leaf 1283 6658 .leaf) 1284 39425 .leaf)))) 1408 20481 (.fork (.fork (.fork (.fork (.fork .leaf 1409 26625 .leaf) 1410 31745 (.fork .leaf 1411 35841 .leaf)) 1536 21505 (.fork (.fork .leaf 1537 27649 .leaf) 1538 32769 (.fork .leaf 1539 36865 .leaf))) 1540 9729 (.fork (.fork (.fork .leaf 1544 9730 .leaf) 1548 40961 (.fork .leaf 1600 22529 .leaf)) 1601 28673 (.fork (.fork .leaf 1604 10753 .leaf) 1608 10754 .leaf))) 1612 41985 (.fork (.fork (.fork (.fork .leaf 1664 1537 .leaf) 1665 3585 (.fork .leaf 1666 5633 .leaf)) 1667 7681 (.fork (.fork .leaf 1672 12290 .leaf) 1792 1538 (.fork .leaf 1793 3586 .leaf))) 1794 5634 (.fork (.fork (.fork .leaf 1795 7682 .leaf) 1796 12289 (.fork .leaf 1920 23553 .leaf)) 1921 29697 (.fork (.fork .leaf 1922 34305 .leaf) 1923 38401 .leaf))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 2 3
def lift0 (l r : Bool) : P :=
  Equiv.swap 2 3 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 94).all (oneTest 94 position a0) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a0) steps

theorem gen0 : GoodMove 94 data (motion a0) :=
  single_checks (by decide : 94 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem valid : Valid 94 data :=
  built (by decide : 94 < 1024) gen0 gen0
def allData := replaceOne 94 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K94
