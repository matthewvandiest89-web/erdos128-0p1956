import L65BaseBatch3x00
import L65BaseBatch3x01
import L65BaseBatch3x02
import L65BaseBatch3x03
import L65BaseBatch3x04
import L65BaseBatch3x05
import L65BaseBatch3x06
import L65BaseBatch3x07
import L65BaseBatch3x08
import L65BaseBatch3x09
import L65BaseBatch3x10
import L65BaseBatch3x11
import L65BaseBatch3x12
import L65BaseBatch3x13
import L65BaseBatch3x14
import L65BaseBatch3x15
import L65BaseBatch3x16
import L65BaseBatch3x17
import L65BaseBatch3x18
import L65BaseBatch3x19
import L65BaseBatch3x20
import L65BaseBatch3x21
import L65BaseBatch3x22
import L65BaseBatch3x23
import L65BaseBind3
import L56BaseDigits

namespace E128.L52Base.K3
open E128.L46Base E128.L56Base
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def sources : List (List ℕ) := [Batch3x00.source,Batch3x01.source,Batch3x02.source,Batch3x03.source,Batch3x04.source,Batch3x05.source,Batch3x06.source,Batch3x07.source,Batch3x08.source,Batch3x09.source,Batch3x10.source,Batch3x11.source,Batch3x12.source,Batch3x13.source,Batch3x14.source,Batch3x15.source,Batch3x16.source,Batch3x17.source,Batch3x18.source,Batch3x19.source,Batch3x20.source,Batch3x21.source,Batch3x22.source,Batch3x23.source]
theorem covered : forest 3 = sources.flatten := by decide +kernel
theorem summed : ([Batch3x00.target,Batch3x01.target,Batch3x02.target,Batch3x03.target,Batch3x04.target,Batch3x05.target,Batch3x06.target,Batch3x07.target,Batch3x08.target,Batch3x09.target,Batch3x10.target,Batch3x11.target,Batch3x12.target,Batch3x13.target,Batch3x14.target,Batch3x15.target,Batch3x16.target,Batch3x17.target,Batch3x18.target,Batch3x19.target,Batch3x20.target,Batch3x21.target,Batch3x22.target,Batch3x23.target] : List Tot).sum = target3 := by decide +kernel

attribute [local irreducible] portion z target3 Batch3x00.source Batch3x01.source Batch3x02.source Batch3x03.source Batch3x04.source Batch3x05.source Batch3x06.source Batch3x07.source Batch3x08.source Batch3x09.source Batch3x10.source Batch3x11.source Batch3x12.source Batch3x13.source Batch3x14.source Batch3x15.source Batch3x16.source Batch3x17.source Batch3x18.source Batch3x19.source Batch3x20.source Batch3x21.source Batch3x22.source Batch3x23.source
theorem checked : subtotal 3 z = target3 := by
  rw [← whole (by decide : 3 ∈ roots4),covered,by_groups]
  simp only [sources,List.map_cons,List.map_nil,Batch3x00.checked,Batch3x01.checked,Batch3x02.checked,Batch3x03.checked,Batch3x04.checked,Batch3x05.checked,Batch3x06.checked,Batch3x07.checked,Batch3x08.checked,Batch3x09.checked,Batch3x10.checked,Batch3x11.checked,Batch3x12.checked,Batch3x13.checked,Batch3x14.checked,Batch3x15.checked,Batch3x16.checked,Batch3x17.checked,Batch3x18.checked,Batch3x19.checked,Batch3x20.checked,Batch3x21.checked,Batch3x22.checked,Batch3x23.checked]
  exact summed

theorem done_key : Done 3 target3 := ⟨z,fast_exact,checked⟩
#print axioms checked
#print axioms done_key
end
end E128.L52Base.K3
