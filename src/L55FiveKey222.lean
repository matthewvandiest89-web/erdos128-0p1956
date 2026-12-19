import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 105 test pairs, 40 leaders, 1524 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K222
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 14337 .leaf) 32 11265 (.fork .leaf 33 12289 .leaf)) 64 11266 (.fork (.fork .leaf 65 17409 .leaf) 66 12290 .leaf)) 96 15361 (.fork (.fork (.fork .leaf 97 12801 .leaf) 98 12802 (.fork .leaf 99 18433 .leaf)) 128 2561 (.fork (.fork .leaf 129 1 .leaf) 130 8 .leaf))) 131 4609 (.fork (.fork (.fork (.fork .leaf 132 6657 .leaf) 256 2564 (.fork .leaf 257 4 .leaf)) 258 5 (.fork (.fork .leaf 259 4612 .leaf) 260 7169 .leaf)) 264 6660 (.fork (.fork (.fork .leaf 384 3585 .leaf) 385 1025 .leaf) 386 1029 (.fork (.fork .leaf 387 5633 .leaf) 388 2049 .leaf)))) 392 2053 (.fork (.fork (.fork (.fork (.fork .leaf 396 9729 .leaf) 512 2562 (.fork .leaf 513 9 .leaf)) 514 2 (.fork (.fork .leaf 515 4610 .leaf) 516 7170 .leaf)) 520 7172 (.fork (.fork (.fork .leaf 524 8194 .leaf) 528 6658 .leaf) 640 3586 (.fork (.fork .leaf 641 1027 .leaf) 642 1026 .leaf))) 643 5634 (.fork (.fork (.fork (.fork .leaf 644 2051 .leaf) 648 8196 (.fork .leaf 652 10241 .leaf)) 656 2050 (.fork (.fork .leaf 660 9730 .leaf) 768 3588 .leaf)) 769 1028 (.fork (.fork (.fork .leaf 770 1030 .leaf) 771 5636 .leaf) 772 8193 (.fork (.fork .leaf 776 2052 .leaf) 780 10244 .leaf))))) 784 2054 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 788 10242 .leaf) 792 9732 (.fork .leaf 896 16385 .leaf)) 897 13313 (.fork (.fork .leaf 898 13314 .leaf) 899 18945 .leaf)) 900 9217 (.fork (.fork (.fork .leaf 904 9220 .leaf) 908 10753 (.fork .leaf 912 9218 .leaf)) 916 10754 (.fork (.fork .leaf 920 10756 .leaf) 924 19969 .leaf))) 1024 14849 (.fork (.fork (.fork (.fork .leaf 1056 11777 .leaf) 1088 11778 (.fork .leaf 1089 17921 .leaf)) 1120 15873 (.fork (.fork .leaf 1152 3073 .leaf) 1153 513 .leaf)) 1154 520 (.fork (.fork (.fork .leaf 1155 5121 .leaf) 1280 3076 .leaf) 1281 516 (.fork (.fork .leaf 1282 517 .leaf) 1283 5124 .leaf)))) 1284 7681 (.fork (.fork (.fork (.fork (.fork .leaf 1408 4097 .leaf) 1409 1537 (.fork .leaf 1410 1541 .leaf)) 1411 6145 (.fork (.fork .leaf 1536 3074 .leaf) 1537 521 .leaf)) 1538 514 (.fork (.fork (.fork .leaf 1539 5122 .leaf) 1540 7682 .leaf) 1544 7684 (.fork (.fork .leaf 1548 8706 .leaf) 1664 4098 .leaf))) 1665 1539 (.fork (.fork (.fork (.fork .leaf 1666 1538 .leaf) 1667 6146 (.fork .leaf 1672 8708 .leaf)) 1792 4100 (.fork (.fork .leaf 1793 1540 .leaf) 1794 1542 .leaf)) 1795 6148 (.fork (.fork (.fork .leaf 1796 8705 .leaf) 1920 16897 .leaf) 1921 13825 (.fork (.fork .leaf 1922 13826 .leaf) 1923 19457 .leaf))))))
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

theorem tests0 : (pairs 222).all (oneTest 222 position a0) = true := by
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

theorem tests1 : (pairs 222).all (oneTest 222 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 222 data (motion a0) :=
  single_checks (by decide : 222 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 222 data (motion a1) :=
  single_checks (by decide : 222 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 222 data :=
  built (by decide : 222 < 1024) gen0 gen1
def allData := replaceOne 222 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed

end
end E128.L55Five.K222
