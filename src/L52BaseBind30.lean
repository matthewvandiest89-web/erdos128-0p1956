import L52BaseCodes30
import L52BaseThirty

namespace E128.L52Base.K30
open E128.L46Base
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem words_eq : words = Pilot.words := by decide +kernel
theorem index_eq : (flags 30).all (fun f => decide (inside (unpack4 f) ≠ 0 →
    idx (unpack4 f) = idx30 (unpack4 f))) = true := by decide +kernel

attribute [local irreducible] Pilot.words words kernel4
theorem actual : ExactAt 30 z := by
  intro p q hp hq
  rw [z,words_eq,fast_index index_eq hp,fast_index index_eq hq]
  exact exact30 p q hp hq

theorem linked : subtotal 30 z30 = subtotal 30 z := same_subtotal exact30 actual

#print axioms actual
#print axioms linked
end
end E128.L52Base.K30
