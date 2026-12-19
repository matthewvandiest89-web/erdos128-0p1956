import L63BaseBatch11x00
import L63BaseBatch11x01
import L63BaseBatch11x02
import L63BaseBatch11x03
import L63BaseBatch11x04
import L63BaseBatch11x05
import L63BaseBatch11x06
import L63BaseBatch11x07
import L63BaseBatch11x08
import L63BaseBatch11x09
import L63BaseBatch11x10
import L63BaseBatch11x11
import L63BaseBatch11x12
import L63BaseBatch11x13
import L63BaseBatch11x14
import L63BaseBatch11x15
import L63BaseBatch11x16
import L63BaseBatch11x17
import L63BaseBind11
import L56BaseDigits

namespace E128.L52Base.K11
open E128.L46Base E128.L56Base
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sources : List (List ℕ) := [Batch11x00.source,Batch11x01.source,Batch11x02.source,Batch11x03.source,Batch11x04.source,Batch11x05.source,Batch11x06.source,Batch11x07.source,Batch11x08.source,Batch11x09.source,Batch11x10.source,Batch11x11.source,Batch11x12.source,Batch11x13.source,Batch11x14.source,Batch11x15.source,Batch11x16.source,Batch11x17.source]
theorem covered : forest 11 = sources.flatten := by decide +kernel
theorem summed : ([Batch11x00.target,Batch11x01.target,Batch11x02.target,Batch11x03.target,Batch11x04.target,Batch11x05.target,Batch11x06.target,Batch11x07.target,Batch11x08.target,Batch11x09.target,Batch11x10.target,Batch11x11.target,Batch11x12.target,Batch11x13.target,Batch11x14.target,Batch11x15.target,Batch11x16.target,Batch11x17.target] : List Tot).sum = target11 := by decide +kernel

attribute [local irreducible] portion z target11 Batch11x00.source Batch11x01.source Batch11x02.source Batch11x03.source Batch11x04.source Batch11x05.source Batch11x06.source Batch11x07.source Batch11x08.source Batch11x09.source Batch11x10.source Batch11x11.source Batch11x12.source Batch11x13.source Batch11x14.source Batch11x15.source Batch11x16.source Batch11x17.source
theorem checkedSubtotal : subtotal 11 z = target11 := by
  rw [← whole (by decide : 11 ∈ roots4),covered,by_groups]
  simp only [sources,List.map_cons,List.map_nil,Batch11x00.checked,Batch11x01.checked,Batch11x02.checked,Batch11x03.checked,Batch11x04.checked,Batch11x05.checked,Batch11x06.checked,Batch11x07.checked,Batch11x08.checked,Batch11x09.checked,Batch11x10.checked,Batch11x11.checked,Batch11x12.checked,Batch11x13.checked,Batch11x14.checked,Batch11x15.checked,Batch11x16.checked,Batch11x17.checked]
  exact summed

theorem done_key : Done 11 target11 := ⟨z,fast_exact,checkedSubtotal⟩
#print axioms checkedSubtotal
#print axioms done_key
end
end E128.L52Base.K11
