import L46BasePilot
import L52BaseTotals

/- The verified 46 by 46 pilot covers every retained graph with prefix 30. -/
namespace E128.L52Base
open E128.L46Base
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

def idx30 (p : Test) := Pilot.tests.idxOf p
def z30 (p q : Test) := Pilot.read (idx30 p) (idx30 q)
theorem coverage30 : (flags 30).all (checkTest Pilot.tests 46 idx30) = true := by
  decide +kernel

attribute [local irreducible] Pilot.tests Pilot.read kernel4
theorem exact30 : ExactAt 30 z30 := by
  intro p q hp hq
  obtain ⟨hi,hi'⟩ := listed coverage30 hp
  obtain ⟨hj,hj'⟩ := listed coverage30 hq
  exact Pilot.actual hi hj hi' hj'

theorem exact_rest (z : ℕ → KeyMatrix) (h30 : z 30 = z30)
    (h : ∀ k ∈ [0,1,3,11,12,13], ExactAt k (z k)) :
    ∀ k ∈ roots4, ExactAt k (z k) := by
  intro k hk
  by_cases he : k = 30
  · rw [he,h30]
    exact exact30
  apply h
  simp only [roots4,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
  tauto

#print axioms exact30
#print axioms exact_rest
end
end E128.L52Base
