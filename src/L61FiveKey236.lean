import L55FiveKeys
import L55FiveCells
import L55FiveTotals
import L35Lookup

/- 107 test pairs, 20 leaders, 924 groups.
   The remaining roots use the identity in this single-root instance. -/
namespace E128.L55Five.K236
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
open E128.L35 (Lookup)
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def book : Lookup := (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 9217 .leaf) 32 1537 (.fork .leaf 33 3585 .leaf)) 64 1541 (.fork (.fork .leaf 65 4097 .leaf) 66 3589 .leaf)) 96 2561 (.fork (.fork (.fork .leaf 97 1 .leaf) 98 5 (.fork .leaf 99 7169 .leaf)) 128 1538 (.fork (.fork .leaf 129 4098 .leaf) 130 5122 .leaf))) 131 514 (.fork (.fork (.fork (.fork .leaf 132 3586 .leaf) 160 2562 (.fork .leaf 161 3 .leaf)) 162 517 (.fork (.fork .leaf 163 7681 .leaf) 164 2 .leaf)) 165 7170 (.fork (.fork (.fork .leaf 256 1544 .leaf) 257 5121 .leaf) 258 4105 (.fork (.fork .leaf 259 521 .leaf) 260 5126 .leaf)))) 261 6152 (.fork (.fork (.fork (.fork (.fork .leaf 264 3592 .leaf) 320 2569 (.fork .leaf 321 513 .leaf)) 322 13 (.fork (.fork .leaf 323 7685 .leaf) 324 6146 .leaf)) 325 8195 (.fork (.fork (.fork .leaf 328 9 .leaf) 330 7177 (.fork .leaf 512 1540 .leaf)) 513 5123 (.fork (.fork .leaf 514 5132 .leaf) 515 6148 .leaf))) 516 4100 (.fork (.fork (.fork (.fork .leaf 517 516 .leaf) 520 4104 (.fork .leaf 522 524 .leaf)) 528 3588 (.fork (.fork .leaf 640 2564 .leaf) 641 515 .leaf)) 642 6149 (.fork (.fork (.fork .leaf 643 8193 .leaf) 644 6 .leaf) 645 7682 (.fork (.fork .leaf 648 520 .leaf) 650 8196 .leaf))))) 656 4 (.fork (.fork (.fork (.fork (.fork (.fork .leaf 660 7172 .leaf) 768 2568 (.fork .leaf 769 6145 .leaf)) 770 525 (.fork (.fork .leaf 771 8197 .leaf) 772 518 .leaf)) 773 8194 (.fork (.fork (.fork .leaf 776 8 .leaf) 778 7688 (.fork .leaf 784 12 .leaf)) 788 7684 (.fork (.fork .leaf 792 7176 .leaf) 1024 9729 .leaf))) 1056 2049 (.fork (.fork (.fork (.fork .leaf 1088 2053 .leaf) 1089 4609 (.fork .leaf 1120 3073 .leaf)) 1152 2050 (.fork (.fork .leaf 1153 4610 .leaf) 1154 5634 .leaf)) 1155 1026 (.fork (.fork (.fork .leaf 1184 3074 .leaf) 1186 1029 .leaf) 1280 2056 (.fork (.fork .leaf 1281 5633 .leaf) 1282 4617 .leaf)))) 1283 1033 (.fork (.fork (.fork (.fork (.fork .leaf 1284 5638 .leaf) 1285 6664 (.fork .leaf 1344 3081 .leaf)) 1345 1025 (.fork (.fork .leaf 1348 6658 .leaf) 1349 8707 .leaf)) 1536 2052 (.fork (.fork (.fork .leaf 1537 5635 .leaf) 1538 5644 (.fork .leaf 1539 6660 .leaf)) 1540 4612 (.fork (.fork .leaf 1541 1028 .leaf) 1544 4616 .leaf))) 1546 1036 (.fork (.fork (.fork (.fork .leaf 1664 3076 .leaf) 1665 1027 (.fork .leaf 1666 6661 .leaf)) 1667 8705 (.fork (.fork .leaf 1672 1032 .leaf) 1674 8708 .leaf)) 1792 3080 (.fork (.fork (.fork .leaf 1793 6657 .leaf) 1794 1037 .leaf) 1795 8709 (.fork (.fork .leaf 1796 1030 .leaf) 1797 8706 .leaf))))))
def position (p : Pair) := book.get (pairCode p) / 512
def pathBits : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,m => if m ≤ 1 then [] else (m%2 == 1) :: pathBits n (m/2)
def steps (p : Pair) := pathBits 8 (book.get (pairCode p) % 512)

def a0 : P5 := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4
def lift0 (l r : Bool) : P :=
  Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing0 : frames a0 := by
  intro l r
  refine ⟨lift0 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests0 : (pairs 236).all (oneTest 236 position a0) = true := by
  apply reduce_all
  decide +kernel

def a1 : P5 := Equiv.swap 1 2 * Equiv.swap 3 4
def lift1 (l r : Bool) : P :=
  Equiv.swap 1 2 * Equiv.swap 3 4 *
    (if l then Equiv.swap 5 6 else 1) * (if r then Equiv.swap 7 8 else 1)

theorem framing1 : frames a1 := by
  intro l r
  refine ⟨lift1 l r,?_⟩
  cases l <;> cases r <;> unfold frame mapsRoots stays <;> decide +kernel

theorem tests1 : (pairs 236).all (oneTest 236 position a1) = true := by
  apply reduce_all
  decide +kernel

def data := build position (motion a0) (motion a1) steps

theorem gen0 : GoodMove 236 data (motion a0) :=
  single_checks (by decide : 236 < 1024) data a0 framing0
    (by decide +kernel) (by decide +kernel) tests0

theorem gen1 : GoodMove 236 data (motion a1) :=
  single_checks (by decide : 236 < 1024) data a1 framing1
    (by decide +kernel) (by decide +kernel) tests1

theorem valid : Valid 236 data :=
  built (by decide : 236 < 1024) gen0 gen1
def allData := replaceOne 236 data
theorem checked : Checked allData := one_checked valid
theorem routed : Plan (reps allData) (rep allData) := planned checked

#print axioms valid
#print axioms routed
end
end E128.L55Five.K236
