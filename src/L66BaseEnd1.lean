import L66BaseBatch1x00
import L66BaseBatch1x01
import L66BaseBatch1x02
import L66BaseBatch1x03
import L66BaseBatch1x04
import L66BaseBatch1x05
import L66BaseBatch1x06
import L66BaseBatch1x07
import L66BaseBatch1x08
import L66BaseBatch1x09
import L66BaseBatch1x10
import L66BaseBatch1x11
import L66BaseBatch1x12
import L66BaseBatch1x13
import L66BaseBatch1x14
import L66BaseBatch1x15
import L66BaseBatch1x16
import L66BaseBatch1x17
import L66BaseBatch1x18
import L66BaseBatch1x19
import L66BaseBatch1x20
import L66BaseBatch1x21
import L66BaseBatch1x22
import L66BaseBatch1x23
import L66BaseBatch1x24
import L66BaseBatch1x25
import L66BaseBatch1x26
import L66BaseBatch1x27
import L66BaseBatch1x28
import L66BaseBatch1x29
import L66BaseBatch1x30
import L66BaseBatch1x31
import L66BaseBatch1x32
import L66BaseBatch1x33
import L66BaseBatch1x34
import L66BaseBatch1x35
import L66BaseBatch1x36
import L66BaseBatch1x37
import L66BaseBatch1x38
import L66BaseBind1
import L56BaseDigits

namespace E128.L52Base.K1
open E128.L46Base E128.L56Base
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sources : List (List ℕ) := [Batch1x00.source,Batch1x01.source,Batch1x02.source,Batch1x03.source,Batch1x04.source,Batch1x05.source,Batch1x06.source,Batch1x07.source,Batch1x08.source,Batch1x09.source,Batch1x10.source,Batch1x11.source,Batch1x12.source,Batch1x13.source,Batch1x14.source,Batch1x15.source,Batch1x16.source,Batch1x17.source,Batch1x18.source,Batch1x19.source,Batch1x20.source,Batch1x21.source,Batch1x22.source,Batch1x23.source,Batch1x24.source,Batch1x25.source,Batch1x26.source,Batch1x27.source,Batch1x28.source,Batch1x29.source,Batch1x30.source,Batch1x31.source,Batch1x32.source,Batch1x33.source,Batch1x34.source,Batch1x35.source,Batch1x36.source,Batch1x37.source,Batch1x38.source]
private theorem coveredPart0 : List.take 1500 (forest 1) = List.take 1500 (sources.flatten) := by decide +kernel
private theorem coveredLast : List.drop 1500 (forest 1) = List.drop 1500 (sources.flatten) := by decide +kernel
theorem covered : forest 1 = sources.flatten :=
  (E128.L66Base.split_list (n := 1500) coveredPart0 coveredLast)
theorem summed : ([Batch1x00.target,Batch1x01.target,Batch1x02.target,Batch1x03.target,Batch1x04.target,Batch1x05.target,Batch1x06.target,Batch1x07.target,Batch1x08.target,Batch1x09.target,Batch1x10.target,Batch1x11.target,Batch1x12.target,Batch1x13.target,Batch1x14.target,Batch1x15.target,Batch1x16.target,Batch1x17.target,Batch1x18.target,Batch1x19.target,Batch1x20.target,Batch1x21.target,Batch1x22.target,Batch1x23.target,Batch1x24.target,Batch1x25.target,Batch1x26.target,Batch1x27.target,Batch1x28.target,Batch1x29.target,Batch1x30.target,Batch1x31.target,Batch1x32.target,Batch1x33.target,Batch1x34.target,Batch1x35.target,Batch1x36.target,Batch1x37.target,Batch1x38.target] : List Tot).sum = target1 := by decide +kernel

attribute [local irreducible] portion z target1 Batch1x00.source Batch1x01.source Batch1x02.source Batch1x03.source Batch1x04.source Batch1x05.source Batch1x06.source Batch1x07.source Batch1x08.source Batch1x09.source Batch1x10.source Batch1x11.source Batch1x12.source Batch1x13.source Batch1x14.source Batch1x15.source Batch1x16.source Batch1x17.source Batch1x18.source Batch1x19.source Batch1x20.source Batch1x21.source Batch1x22.source Batch1x23.source Batch1x24.source Batch1x25.source Batch1x26.source Batch1x27.source Batch1x28.source Batch1x29.source Batch1x30.source Batch1x31.source Batch1x32.source Batch1x33.source Batch1x34.source Batch1x35.source Batch1x36.source Batch1x37.source Batch1x38.source
theorem checked : subtotal 1 z = target1 := by
  rw [← whole (by decide : 1 ∈ roots4),covered,by_groups]
  simp only [sources,List.map_cons,List.map_nil,Batch1x00.checked,Batch1x01.checked,Batch1x02.checked,Batch1x03.checked,Batch1x04.checked,Batch1x05.checked,Batch1x06.checked,Batch1x07.checked,Batch1x08.checked,Batch1x09.checked,Batch1x10.checked,Batch1x11.checked,Batch1x12.checked,Batch1x13.checked,Batch1x14.checked,Batch1x15.checked,Batch1x16.checked,Batch1x17.checked,Batch1x18.checked,Batch1x19.checked,Batch1x20.checked,Batch1x21.checked,Batch1x22.checked,Batch1x23.checked,Batch1x24.checked,Batch1x25.checked,Batch1x26.checked,Batch1x27.checked,Batch1x28.checked,Batch1x29.checked,Batch1x30.checked,Batch1x31.checked,Batch1x32.checked,Batch1x33.checked,Batch1x34.checked,Batch1x35.checked,Batch1x36.checked,Batch1x37.checked,Batch1x38.checked]
  exact summed

theorem done_key : Done 1 target1 := ⟨z,fast_exact,checked⟩
#print axioms checked
#print axioms done_key
end
end E128.L52Base.K1
