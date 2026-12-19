import L81ChartWord
import L68TopBridge

/- The original automorphism checks can be run on the reduced digits by
   changing just the function supplied to L68Top.check. -/
namespace E128.L81Chart
open E128.L30 E128.L33Top E128.L38Final E128.L46Odd
open E128.L38Top (H7 row_mem)
open E128.L78Top (divisor scales)
open E128.L68Top (Pass)
noncomputable section
set_option maxHeartbeats 450000

def lifted (i : ℕ) := divisor * read104 word i

attribute [local irreducible] H7 divisor E128.L78Top.scale mass word table slot9 autCount
private theorem cancel {a m o w : ℤ} (ho : 0 < o) (hm : o*m = 362880)
    (h : a*362880*H7 ≤ 50000000*o*(divisor*w)) :
    a*m*(E128.L78Top.scale : ℤ) ≤ 50000000*w := by
  apply le_of_mul_le_mul_left _ (mul_pos ho E128.L78Top.pos)
  calc
    _ = a*362880*H7 := by rw [← hm,← scales]; ring
    _ ≤ 50000000*o*(divisor*w) := h
    _ = _ := by ring

theorem pass (h : Pass lifted) :
    ∀ x ∈ table, x.a ≠ 0 → x.a * mass x.mask * (E128.L78Top.scale : ℤ) ≤
      50000000 * read104 word (slot9 x.mask) := by
  intro x hx hn
  obtain ⟨ho,hu⟩ := h x hx hn
  have hp : (0 : ℤ) < (autCount x.mask : ℤ) := by exact_mod_cast ho
  exact cancel hp (exact_mass x.mask (row_mem hx)) hu

#print axioms pass
end
end E128.L81Chart
