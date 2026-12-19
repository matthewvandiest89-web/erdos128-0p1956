import L61BaseBatch12x00
import L61BaseBatch12x01
import L61BaseBatch12x02
import L61BaseBatch12x03
import L61BaseBatch12x04
import L61BaseBatch12x05
import L61BaseBatch12x06
import L61BaseBatch12x07
import L61BaseBatch12x08
import L61BaseBatch12x09
import L61BaseBatch12x10
import L61BaseBatch12x11
import L61BaseBatch12x12
import L61BaseBatch12x13
import L61BaseBatch12x14
import L61BaseBatch12x15
import L61BaseBatch12x16
import L61BaseBatch12x17
import L61BaseBatch12x18
import L61BaseBatch12x19
import L56BaseDigits

namespace E128.L52Base.K12
open E128.L46Base E128.L56Base
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sources : List (List ℕ) := [Batch12x00.source,Batch12x01.source,Batch12x02.source,Batch12x03.source,Batch12x04.source,Batch12x05.source,Batch12x06.source,Batch12x07.source,Batch12x08.source,Batch12x09.source,Batch12x10.source,Batch12x11.source,Batch12x12.source,Batch12x13.source,Batch12x14.source,Batch12x15.source,Batch12x16.source,Batch12x17.source,Batch12x18.source,Batch12x19.source]
theorem covered : forest 12 = sources.flatten := by decide +kernel
theorem summed : ([Batch12x00.target,Batch12x01.target,Batch12x02.target,Batch12x03.target,Batch12x04.target,Batch12x05.target,Batch12x06.target,Batch12x07.target,Batch12x08.target,Batch12x09.target,Batch12x10.target,Batch12x11.target,Batch12x12.target,Batch12x13.target,Batch12x14.target,Batch12x15.target,Batch12x16.target,Batch12x17.target,Batch12x18.target,Batch12x19.target] : List Tot).sum = target12 := by decide +kernel

attribute [local irreducible] portion z target12 Batch12x00.source Batch12x01.source Batch12x02.source Batch12x03.source Batch12x04.source Batch12x05.source Batch12x06.source Batch12x07.source Batch12x08.source Batch12x09.source Batch12x10.source Batch12x11.source Batch12x12.source Batch12x13.source Batch12x14.source Batch12x15.source Batch12x16.source Batch12x17.source Batch12x18.source Batch12x19.source
theorem checked : subtotal 12 z = target12 := by
  rw [← whole (by decide : 12 ∈ roots4),covered,by_groups]
  simp only [sources,List.map_cons,List.map_nil,Batch12x00.checked,Batch12x01.checked,Batch12x02.checked,Batch12x03.checked,Batch12x04.checked,Batch12x05.checked,Batch12x06.checked,Batch12x07.checked,Batch12x08.checked,Batch12x09.checked,Batch12x10.checked,Batch12x11.checked,Batch12x12.checked,Batch12x13.checked,Batch12x14.checked,Batch12x15.checked,Batch12x16.checked,Batch12x17.checked,Batch12x18.checked,Batch12x19.checked]
  exact summed

theorem done_key : Done 12 target12 := ⟨z,actual,checked⟩
#print axioms checked
#print axioms done_key
end
end E128.L52Base.K12
