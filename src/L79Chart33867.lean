import L79ChartBasis33867
import L79ChartCuts33867

namespace E128.L79Chart.K33867
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 1700000
set_option maxRecDepth 100000

open E128.L78Top (Chart Valid vectorCap Capped uniform)
open E128.L46Odd.Data (entries7 project7_all)
open E128.L46Odd (source7)
open E128.Eight (I7)
open E128.L33Top (value)

def chart : Chart := ⟨idx,all0,localRows⟩
def cap : ℤ := 20256912496
private theorem budget : vectorCap all0 = cap := by decide +kernel

attribute [local irreducible] entries7 all0 localRows idx cap source7
theorem valid : Valid entries7 33867 chart := by
  refine ⟨?_,?_,?_⟩
  · exact restored
  · exact extracted.symm
  · intro a _ q hq
    exact E128.L79Chart.checked tested q hq _

theorem limit : Capped chart 33867 cap := by
  rw [← budget]
  exact E128.L78Top.vector_capped chart 33867

theorem lower {a b : ℕ} (ha : a ∈ I7 33867) (hb : b ∈ I7 33867) (e : Bool) :
    (uniform chart cap 33867 a b e : ℚ) ≤
      (E128.L78Top.scale : ℚ) * value (33867,a,b,e) :=
  E128.L78Top.uniform_bound project7_all valid limit ha hb e

#print axioms valid
#print axioms limit
#print axioms lower
end
end E128.L79Chart.K33867
