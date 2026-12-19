import L67BaseBatch0x40
import L67BaseBatch0x41
import L67BaseBatch0x42
import L67BaseBatch0x43
import L67BaseBatch0x44
import L67BaseBatch0x45
import L67BaseBatch0x46
import L67BaseBatch0x47
import L67BaseBatch0x48
import L67BaseBatch0x49
import L67BaseBatch0x50
import L67BaseBatch0x51
import L67BaseBatch0x52
import L67BaseBatch0x53
import L67BaseBatch0x54
import L67BaseBatch0x55
import L67BaseBatch0x56
import L67BaseBatch0x57
import L67BaseBatch0x58
import L67BaseBatch0x59

namespace E128.L52Base.K0.Group0x2
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def parts : List (List ℕ) := [Batch0x40.source,Batch0x41.source,Batch0x42.source,Batch0x43.source,Batch0x44.source,Batch0x45.source,Batch0x46.source,Batch0x47.source,Batch0x48.source,Batch0x49.source,Batch0x50.source,Batch0x51.source,Batch0x52.source,Batch0x53.source,Batch0x54.source,Batch0x55.source,Batch0x56.source,Batch0x57.source,Batch0x58.source,Batch0x59.source]
def source := parts.flatten
def target : Tot := ([Batch0x40.target,Batch0x41.target,Batch0x42.target,Batch0x43.target,Batch0x44.target,Batch0x45.target,Batch0x46.target,Batch0x47.target,Batch0x48.target,Batch0x49.target,Batch0x50.target,Batch0x51.target,Batch0x52.target,Batch0x53.target,Batch0x54.target,Batch0x55.target,Batch0x56.target,Batch0x57.target,Batch0x58.target,Batch0x59.target] : List Tot).sum

attribute [local irreducible] portion z Batch0x40.source Batch0x41.source Batch0x42.source Batch0x43.source Batch0x44.source Batch0x45.source Batch0x46.source Batch0x47.source Batch0x48.source Batch0x49.source Batch0x50.source Batch0x51.source Batch0x52.source Batch0x53.source Batch0x54.source Batch0x55.source Batch0x56.source Batch0x57.source Batch0x58.source Batch0x59.source
theorem checked : portion z source = target := by
  rw [source,by_groups]
  simp only [parts,target,List.map_cons,List.map_nil,Batch0x40.checked,Batch0x41.checked,Batch0x42.checked,Batch0x43.checked,Batch0x44.checked,Batch0x45.checked,Batch0x46.checked,Batch0x47.checked,Batch0x48.checked,Batch0x49.checked,Batch0x50.checked,Batch0x51.checked,Batch0x52.checked,Batch0x53.checked,Batch0x54.checked,Batch0x55.checked,Batch0x56.checked,Batch0x57.checked,Batch0x58.checked,Batch0x59.checked]

#print axioms checked
end
end E128.L52Base.K0.Group0x2
