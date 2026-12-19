import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 141 test pairs, 86 leaders, 5281 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K86
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 28161 .leaf) 32 1 .leaf) 33 4097 (.fork .leaf 64 2 .leaf)) 65 33281 (.fork (.fork .leaf 66 4098 .leaf) 96 29185 (.fork .leaf 97 4609 .leaf))) 98 4610 (.fork (.fork (.fork (.fork .leaf 99 34305 .leaf) 128 30209 .leaf) 129 5121 (.fork .leaf 130 5122 .leaf)) 131 34817 (.fork (.fork .leaf 132 37889 .leaf) 256 1025 (.fork .leaf 257 6145 .leaf)))) 258 8706 (.fork (.fork (.fork (.fork (.fork .leaf 259 13825 .leaf) 260 16385 .leaf) 264 18945 (.fork .leaf 288 2049 .leaf)) 289 7169 (.fork (.fork .leaf 290 9730 .leaf) 291 14849 (.fork .leaf 292 17409 .leaf))) 296 19457 (.fork (.fork (.fork (.fork .leaf 297 23553 .leaf) 384 3073 .leaf) 385 7681 (.fork .leaf 386 10754 .leaf)) 387 15361 (.fork (.fork .leaf 388 18433 .leaf) 392 19969 (.fork .leaf 393 24065 .leaf))))) 396 26625 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 512 1026 .leaf) 513 8705 .leaf) 514 6146 (.fork .leaf 515 13826 .leaf)) 516 16386 (.fork (.fork .leaf 520 39937 .leaf) 521 20482 (.fork .leaf 524 21506 .leaf))) 528 18946 (.fork (.fork (.fork (.fork .leaf 576 2050 .leaf) 577 9729 .leaf) 578 7170 (.fork .leaf 579 14850 .leaf)) 580 17410 (.fork (.fork .leaf 584 20481 .leaf) 585 40961 (.fork .leaf 588 24578 .leaf)))) 592 19458 (.fork (.fork (.fork (.fork (.fork .leaf 594 23554 .leaf) 640 3074 .leaf) 641 10753 (.fork .leaf 642 7682 .leaf)) 643 15362 (.fork (.fork .leaf 644 18434 .leaf) 648 21505 (.fork .leaf 649 24577 .leaf))) 652 41985 (.fork (.fork (.fork .leaf 656 19970 .leaf) 658 24066 (.fork .leaf 660 26626 .leaf)) 768 31233 (.fork (.fork .leaf 769 11777 .leaf) 770 11778 (.fork .leaf 771 35841 .leaf)))))) 772 38401 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 776 22529 .leaf) 777 25601 .leaf) 780 27137 (.fork .leaf 784 22530 .leaf)) 786 25602 (.fork (.fork .leaf 788 27138 .leaf) 792 42497 (.fork .leaf 896 32257 .leaf))) 897 12801 (.fork (.fork (.fork (.fork .leaf 898 12802 .leaf) 899 36865 .leaf) 900 39425 (.fork .leaf 904 23041 .leaf)) 905 26113 (.fork (.fork .leaf 908 27649 .leaf) 912 23042 (.fork .leaf 914 26114 .leaf)))) 916 27650 (.fork (.fork (.fork (.fork (.fork .leaf 920 43009 .leaf) 924 43521 .leaf) 1024 28673 (.fork .leaf 1056 513 .leaf)) 1088 514 (.fork (.fork .leaf 1089 33793 .leaf) 1120 29697 (.fork .leaf 1152 30721 .leaf))) 1153 5633 (.fork (.fork (.fork (.fork .leaf 1154 5634 .leaf) 1155 35329 .leaf) 1280 1537 (.fork .leaf 1281 6657 .leaf)) 1282 9218 (.fork (.fork .leaf 1283 14337 .leaf) 1284 16897 (.fork .leaf 1312 2561 .leaf))))) 1314 10242 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 1316 17921 .leaf) 1408 3585 .leaf) 1409 8193 (.fork .leaf 1410 11266 .leaf)) 1411 15873 (.fork (.fork .leaf 1536 1538 .leaf) 1537 9217 (.fork .leaf 1538 6658 .leaf))) 1539 14338 (.fork (.fork (.fork (.fork .leaf 1540 16898 .leaf) 1544 40449 .leaf) 1545 20994 (.fork .leaf 1548 22018 .leaf)) 1600 2562 (.fork (.fork .leaf 1601 10241 .leaf) 1604 17922 (.fork .leaf 1608 20993 .leaf)))) 1609 41473 (.fork (.fork (.fork (.fork (.fork .leaf 1612 25090 .leaf) 1664 3586 .leaf) 1665 11265 (.fork .leaf 1666 8194 .leaf)) 1667 15874 (.fork (.fork .leaf 1672 22017 .leaf) 1673 25089 (.fork .leaf 1792 31745 .leaf))) 1793 12289 (.fork (.fork (.fork .leaf 1794 12290 .leaf) 1795 36353 (.fork .leaf 1796 38913 .leaf)) 1920 32769 (.fork (.fork .leaf 1921 13313 .leaf) 1922 13314 (.fork .leaf 1923 37377 .leaf)))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 0 1 * Equiv.swap 3 4
def lift0 (l r : Bool) : P :=
  Equiv.swap 0 1 * Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 86).all (oneTest 86 position a0) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a0) steps

theorem gen0 : GoodMove 86 data (motion a0) :=
  single_checks (by decide : 86 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem valid : Valid 86 data :=
  built (by decide : 86 < 1024) gen0 gen0
def allData := replaceOne 86 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K86
