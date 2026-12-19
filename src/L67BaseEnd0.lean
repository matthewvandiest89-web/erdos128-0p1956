import L67BaseGroup0x0
import L67BaseGroup0x1
import L67BaseGroup0x2
import L67BaseGroup0x3
import L67BaseBind0
import L56BaseDigits

namespace E128.L52Base.K0
open E128.L46Base E128.L56Base
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sources : List (List ℕ) := [Group0x0.source,Group0x1.source,Group0x2.source,Group0x3.source]
private theorem coveredPart0 : List.take 1400 (forest 0) = List.take 1400 (sources.flatten) := by decide +kernel
private theorem coveredPart1 : List.take 1400 (List.drop 1400 (forest 0)) = List.take 1400 (List.drop 1400 (sources.flatten)) := by decide +kernel
private theorem coveredPart2 : List.take 1400 (List.drop 1400 (List.drop 1400 (forest 0))) = List.take 1400 (List.drop 1400 (List.drop 1400 (sources.flatten))) := by decide +kernel
private theorem coveredLast : List.drop 1400 (List.drop 1400 (List.drop 1400 (forest 0))) = List.drop 1400 (List.drop 1400 (List.drop 1400 (sources.flatten))) := by decide +kernel
theorem covered : forest 0 = sources.flatten :=
  (E128.L66Base.split_list (n := 1400) coveredPart0 (E128.L66Base.split_list (n := 1400) coveredPart1 (E128.L66Base.split_list (n := 1400) coveredPart2 coveredLast)))
theorem summed : ([Group0x0.target,Group0x1.target,Group0x2.target,Group0x3.target] : List Tot).sum = target0 := by decide +kernel

attribute [local irreducible] portion z target0 Group0x0.source Group0x1.source Group0x2.source Group0x3.source
theorem checked : subtotal 0 z = target0 := by
  rw [← whole (by decide : 0 ∈ roots4),covered,by_groups]
  simp only [sources,List.map_cons,List.map_nil,Group0x0.checked,Group0x1.checked,Group0x2.checked,Group0x3.checked]
  exact summed

theorem done_key : Done 0 target0 := ⟨z,fast_exact,checked⟩
#print axioms checked
#print axioms done_key
end
end E128.L52Base.K0
