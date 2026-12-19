import L67BaseBatch0x60
import L67BaseBatch0x61
import L67BaseBatch0x62
import L67BaseBatch0x63
import L67BaseBatch0x64
import L67BaseBatch0x65
import L67BaseBatch0x66
import L67BaseBatch0x67
import L67BaseBatch0x68
import L67BaseBatch0x69
import L67BaseBatch0x70
import L67BaseBatch0x71
import L67BaseBatch0x72
import L67BaseBatch0x73
import L67BaseBatch0x74
import L67BaseBatch0x75
import L67BaseBatch0x76
import L67BaseBatch0x77
import L67BaseBatch0x78

namespace E128.L52Base.K0.Group0x3
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def parts : List (List ℕ) := [Batch0x60.source,Batch0x61.source,Batch0x62.source,Batch0x63.source,Batch0x64.source,Batch0x65.source,Batch0x66.source,Batch0x67.source,Batch0x68.source,Batch0x69.source,Batch0x70.source,Batch0x71.source,Batch0x72.source,Batch0x73.source,Batch0x74.source,Batch0x75.source,Batch0x76.source,Batch0x77.source,Batch0x78.source]
def source := parts.flatten
def target : Tot := ([Batch0x60.target,Batch0x61.target,Batch0x62.target,Batch0x63.target,Batch0x64.target,Batch0x65.target,Batch0x66.target,Batch0x67.target,Batch0x68.target,Batch0x69.target,Batch0x70.target,Batch0x71.target,Batch0x72.target,Batch0x73.target,Batch0x74.target,Batch0x75.target,Batch0x76.target,Batch0x77.target,Batch0x78.target] : List Tot).sum

attribute [local irreducible] portion z Batch0x60.source Batch0x61.source Batch0x62.source Batch0x63.source Batch0x64.source Batch0x65.source Batch0x66.source Batch0x67.source Batch0x68.source Batch0x69.source Batch0x70.source Batch0x71.source Batch0x72.source Batch0x73.source Batch0x74.source Batch0x75.source Batch0x76.source Batch0x77.source Batch0x78.source
theorem checked : portion z source = target := by
  rw [source,by_groups]
  simp only [parts,target,List.map_cons,List.map_nil,Batch0x60.checked,Batch0x61.checked,Batch0x62.checked,Batch0x63.checked,Batch0x64.checked,Batch0x65.checked,Batch0x66.checked,Batch0x67.checked,Batch0x68.checked,Batch0x69.checked,Batch0x70.checked,Batch0x71.checked,Batch0x72.checked,Batch0x73.checked,Batch0x74.checked,Batch0x75.checked,Batch0x76.checked,Batch0x77.checked,Batch0x78.checked]

#print axioms checked
end
end E128.L52Base.K0.Group0x3
