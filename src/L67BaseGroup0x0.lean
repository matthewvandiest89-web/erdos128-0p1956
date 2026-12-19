import L67BaseBatch0x00
import L67BaseBatch0x01
import L67BaseBatch0x02
import L67BaseBatch0x03
import L67BaseBatch0x04
import L67BaseBatch0x05
import L67BaseBatch0x06
import L67BaseBatch0x07
import L67BaseBatch0x08
import L67BaseBatch0x09
import L67BaseBatch0x10
import L67BaseBatch0x11
import L67BaseBatch0x12
import L67BaseBatch0x13
import L67BaseBatch0x14
import L67BaseBatch0x15
import L67BaseBatch0x16
import L67BaseBatch0x17
import L67BaseBatch0x18
import L67BaseBatch0x19

namespace E128.L52Base.K0.Group0x0
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def parts : List (List ℕ) := [Batch0x00.source,Batch0x01.source,Batch0x02.source,Batch0x03.source,Batch0x04.source,Batch0x05.source,Batch0x06.source,Batch0x07.source,Batch0x08.source,Batch0x09.source,Batch0x10.source,Batch0x11.source,Batch0x12.source,Batch0x13.source,Batch0x14.source,Batch0x15.source,Batch0x16.source,Batch0x17.source,Batch0x18.source,Batch0x19.source]
def source := parts.flatten
def target : Tot := ([Batch0x00.target,Batch0x01.target,Batch0x02.target,Batch0x03.target,Batch0x04.target,Batch0x05.target,Batch0x06.target,Batch0x07.target,Batch0x08.target,Batch0x09.target,Batch0x10.target,Batch0x11.target,Batch0x12.target,Batch0x13.target,Batch0x14.target,Batch0x15.target,Batch0x16.target,Batch0x17.target,Batch0x18.target,Batch0x19.target] : List Tot).sum

attribute [local irreducible] portion z Batch0x00.source Batch0x01.source Batch0x02.source Batch0x03.source Batch0x04.source Batch0x05.source Batch0x06.source Batch0x07.source Batch0x08.source Batch0x09.source Batch0x10.source Batch0x11.source Batch0x12.source Batch0x13.source Batch0x14.source Batch0x15.source Batch0x16.source Batch0x17.source Batch0x18.source Batch0x19.source
theorem checked : portion z source = target := by
  rw [source,by_groups]
  simp only [parts,target,List.map_cons,List.map_nil,Batch0x00.checked,Batch0x01.checked,Batch0x02.checked,Batch0x03.checked,Batch0x04.checked,Batch0x05.checked,Batch0x06.checked,Batch0x07.checked,Batch0x08.checked,Batch0x09.checked,Batch0x10.checked,Batch0x11.checked,Batch0x12.checked,Batch0x13.checked,Batch0x14.checked,Batch0x15.checked,Batch0x16.checked,Batch0x17.checked,Batch0x18.checked,Batch0x19.checked]

#print axioms checked
end
end E128.L52Base.K0.Group0x0
