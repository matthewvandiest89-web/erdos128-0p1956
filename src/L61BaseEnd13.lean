import L61BaseBatch13x00
import L61BaseBatch13x01
import L61BaseBatch13x02
import L61BaseBatch13x03
import L61BaseBatch13x04
import L61BaseBatch13x05
import L61BaseBatch13x06
import L61BaseBatch13x07
import L61BaseBatch13x08
import L61BaseBatch13x09
import L61BaseBatch13x10
import L61BaseBatch13x11
import L61BaseBatch13x12
import L61BaseBatch13x13
import L56BaseDigits

namespace E128.L52Base.K13
open E128.L46Base E128.L56Base
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sources : List (List ℕ) := [Batch13x00.source,Batch13x01.source,Batch13x02.source,Batch13x03.source,Batch13x04.source,Batch13x05.source,Batch13x06.source,Batch13x07.source,Batch13x08.source,Batch13x09.source,Batch13x10.source,Batch13x11.source,Batch13x12.source,Batch13x13.source]
theorem covered : forest 13 = sources.flatten := by decide +kernel
theorem summed : ([Batch13x00.target,Batch13x01.target,Batch13x02.target,Batch13x03.target,Batch13x04.target,Batch13x05.target,Batch13x06.target,Batch13x07.target,Batch13x08.target,Batch13x09.target,Batch13x10.target,Batch13x11.target,Batch13x12.target,Batch13x13.target] : List Tot).sum = target13 := by decide +kernel

attribute [local irreducible] portion z target13 Batch13x00.source Batch13x01.source Batch13x02.source Batch13x03.source Batch13x04.source Batch13x05.source Batch13x06.source Batch13x07.source Batch13x08.source Batch13x09.source Batch13x10.source Batch13x11.source Batch13x12.source Batch13x13.source
theorem checked : subtotal 13 z = target13 := by
  rw [← whole (by decide : 13 ∈ roots4),covered,by_groups]
  simp only [sources,List.map_cons,List.map_nil,Batch13x00.checked,Batch13x01.checked,Batch13x02.checked,Batch13x03.checked,Batch13x04.checked,Batch13x05.checked,Batch13x06.checked,Batch13x07.checked,Batch13x08.checked,Batch13x09.checked,Batch13x10.checked,Batch13x11.checked,Batch13x12.checked,Batch13x13.checked]
  exact summed

theorem done_key : Done 13 target13 := ⟨z,actual,checked⟩
#print axioms checked
#print axioms done_key
end
end E128.L52Base.K13
