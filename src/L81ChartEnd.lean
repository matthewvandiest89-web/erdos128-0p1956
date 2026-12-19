import L81ChartWord
import L81Chart33867

/- The concrete 33867 goal and the centred word discharge one root and
   the 1897 separate range tests. The other roots, one equation for the
   sum and the numerical inequalities on the table remain explicit. -/
namespace E128.L81Chart
open E128.L30 E128.L36Top E128.L38Final E128.L46Odd
open E128.L78Top (base104 half104)
noncomputable section
set_option maxHeartbeats 650000

def pending := roots.filter (fun k => decide (k ≠ 33867))
theorem count : pending.length = 90 := by decide +kernel

def attach (u : ℕ → Totals7) (k : ℕ) :=
  if k = 33867 then K33867.target else u k
theorem root_limit : K33867.target.1 ≤ limit104 := by decide +kernel

attribute [local irreducible] K33867.target roots mass table slot9 word
theorem remaining (u : ℕ → Totals7)
    (hg : ∀ k ∈ pending, Goal k (u k) ∧ (u k).1 ≤ limit104)
    (hu : (base104-1)*((word : ℤ)-(roots.map (attach u)).sum.2) =
      (base104^1897-1)*half104)
    (pass : ∀ x ∈ table, x.a ≠ 0 → x.a * mass x.mask * (E128.L78Top.scale : ℤ) ≤
      50000000 * read104 word (slot9 x.mask)) :
    ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask := by
  refine ht_of_word (attach u) word ?_ word_fits hu pass
  intro k hk
  by_cases he : k = 33867
  · subst k
    rw [attach,ite_eq_left rfl]
    exact ⟨K33867.completed,root_limit⟩
  · rw [attach,ite_eq_right he]
    exact hg k (List.mem_filter.mpr ⟨hk,decide_eq_true he⟩)

#print axioms count
#print axioms remaining
end
end E128.L81Chart
