import L97WordSum
import L81ChartEnd

/- Tie the original root 33867 to the compressed target.
   The remaining input is one Goal for each other root. -/
namespace E128.L97
open E128.L81Chart (pending Goal limit104 word attach)
open E128.L36Top (roots)
open E128.L78Top (base104 half104)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

theorem same33867 : target 33867 = E128.L81Chart.K33867.target := by
  decide +kernel

attribute [local irreducible] target roots word E128.L81Chart.K33867.target

theorem attached : (base104-1)*((word : ℤ)-(roots.map (attach target)).sum.2) =
    (base104^1897-1)*half104 := by
  have he : attach target = target := by
    funext k
    unfold attach
    by_cases hk : k = 33867
    · subst k
      rw [if_pos rfl]
      exact same33867.symm
    · rw [if_neg hk]
  rw [he]
  exact equation

theorem goals (hg : ∀ k ∈ pending, Goal k (target k)) :
    ∀ k ∈ pending, Goal k (target k) ∧ (target k).1 ≤ limit104 := by
  intro k hk
  have ha : k ∈ roots := (List.mem_filter.mp hk).1
  exact ⟨hg k hk, bounded k ha⟩

#print axioms same33867
#print axioms attached
#print axioms goals
end
end E128.L97
