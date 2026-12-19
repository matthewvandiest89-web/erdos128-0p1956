import L67BaseBatch0x20
import L67BaseBatch0x21
import L67BaseBatch0x22
import L67BaseBatch0x23
import L67BaseBatch0x24
import L67BaseBatch0x25
import L67BaseBatch0x26
import L67BaseBatch0x27
import L67BaseBatch0x28
import L67BaseBatch0x29
import L67BaseBatch0x30
import L67BaseBatch0x31
import L67BaseBatch0x32
import L67BaseBatch0x33
import L67BaseBatch0x34
import L67BaseBatch0x35
import L67BaseBatch0x36
import L67BaseBatch0x37
import L67BaseBatch0x38
import L67BaseBatch0x39

namespace E128.L52Base.K0.Group0x1
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def parts : List (List ℕ) := [Batch0x20.source,Batch0x21.source,Batch0x22.source,Batch0x23.source,Batch0x24.source,Batch0x25.source,Batch0x26.source,Batch0x27.source,Batch0x28.source,Batch0x29.source,Batch0x30.source,Batch0x31.source,Batch0x32.source,Batch0x33.source,Batch0x34.source,Batch0x35.source,Batch0x36.source,Batch0x37.source,Batch0x38.source,Batch0x39.source]
def source := parts.flatten
def target : Tot := ([Batch0x20.target,Batch0x21.target,Batch0x22.target,Batch0x23.target,Batch0x24.target,Batch0x25.target,Batch0x26.target,Batch0x27.target,Batch0x28.target,Batch0x29.target,Batch0x30.target,Batch0x31.target,Batch0x32.target,Batch0x33.target,Batch0x34.target,Batch0x35.target,Batch0x36.target,Batch0x37.target,Batch0x38.target,Batch0x39.target] : List Tot).sum

attribute [local irreducible] portion z Batch0x20.source Batch0x21.source Batch0x22.source Batch0x23.source Batch0x24.source Batch0x25.source Batch0x26.source Batch0x27.source Batch0x28.source Batch0x29.source Batch0x30.source Batch0x31.source Batch0x32.source Batch0x33.source Batch0x34.source Batch0x35.source Batch0x36.source Batch0x37.source Batch0x38.source Batch0x39.source
theorem checked : portion z source = target := by
  rw [source,by_groups]
  simp only [parts,target,List.map_cons,List.map_nil,Batch0x20.checked,Batch0x21.checked,Batch0x22.checked,Batch0x23.checked,Batch0x24.checked,Batch0x25.checked,Batch0x26.checked,Batch0x27.checked,Batch0x28.checked,Batch0x29.checked,Batch0x30.checked,Batch0x31.checked,Batch0x32.checked,Batch0x33.checked,Batch0x34.checked,Batch0x35.checked,Batch0x36.checked,Batch0x37.checked,Batch0x38.checked,Batch0x39.checked]

#print axioms checked
end
end E128.L52Base.K0.Group0x1
