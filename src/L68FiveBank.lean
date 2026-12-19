import L68FiveRows
import L68FiveData0
import L68FiveData1
import L68FiveData3
import L68FiveData11
import L68FiveData12
import L68FiveData13
import L68FiveData30
import L68FiveData75
import L68FiveData76
import L68FiveData77
import L68FiveData86
import L68FiveData94
import L68FiveData222
import L68FiveData236

namespace E128.L68Five
open E128.L56Five.Z E128.L55Five
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def bank (k : ℕ) : E128.L33Five.Pair → E128.L33Five.Pair → ℤ :=
  if k = 0 then Batch0.direct else
  if k = 1 then Batch1.direct else
  if k = 3 then Batch3.direct else
  if k = 11 then Batch11.direct else
  if k = 12 then Batch12.direct else
  if k = 13 then Batch13.direct else
  if k = 30 then Batch30.direct else
  if k = 75 then Batch75.direct else
  if k = 76 then Batch76.direct else
  if k = 77 then Batch77.direct else
  if k = 86 then Batch86.direct else
  if k = 94 then Batch94.direct else
  if k = 222 then Batch222.direct else
  if k = 236 then Batch236.direct else
  fun _ _ => 0

attribute [local irreducible] entry
theorem certified : Certified bank := by
  intro k hk
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Batch0.here,Batch0.data,Batch0.bl,Batch0.pr,Batch0.trusted,rfl⟩
  · exact ⟨Batch1.here,Batch1.data,Batch1.bl,Batch1.pr,Batch1.trusted,rfl⟩
  · exact ⟨Batch3.here,Batch3.data,Batch3.bl,Batch3.pr,Batch3.trusted,rfl⟩
  · exact ⟨Batch11.here,Batch11.data,Batch11.bl,Batch11.pr,Batch11.trusted,rfl⟩
  · exact ⟨Batch12.here,Batch12.data,Batch12.bl,Batch12.pr,Batch12.trusted,rfl⟩
  · exact ⟨Batch13.here,Batch13.data,Batch13.bl,Batch13.pr,Batch13.trusted,rfl⟩
  · exact ⟨Batch30.here,Batch30.data,Batch30.bl,Batch30.pr,Batch30.trusted,rfl⟩
  · exact ⟨Batch75.here,Batch75.data,Batch75.bl,Batch75.pr,Batch75.trusted,rfl⟩
  · exact ⟨Batch76.here,Batch76.data,Batch76.bl,Batch76.pr,Batch76.trusted,rfl⟩
  · exact ⟨Batch77.here,Batch77.data,Batch77.bl,Batch77.pr,Batch77.trusted,rfl⟩
  · exact ⟨Batch86.here,Batch86.data,Batch86.bl,Batch86.pr,Batch86.trusted,rfl⟩
  · exact ⟨Batch94.here,Batch94.data,Batch94.bl,Batch94.pr,Batch94.trusted,rfl⟩
  · exact ⟨Batch222.here,Batch222.data,Batch222.bl,Batch222.pr,Batch222.trusted,rfl⟩
  · exact ⟨Batch236.here,Batch236.data,Batch236.bl,Batch236.pr,Batch236.trusted,rfl⟩

#print axioms certified
end
end E128.L68Five
