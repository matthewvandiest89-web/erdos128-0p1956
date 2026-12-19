import L97Attach

/- Bundle 91 (ours). Finite-list elimination for the 90 pending seven-root goals,
   same proofs as Codex's compiled L71TopJoin. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 100000

def Holds (ks : List ℕ) : Prop :=
  ∀ k ∈ ks, E128.L81Chart.Goal k (E128.L97.target k)

attribute [local irreducible] E128.L97.target E128.L81Chart.Goal

theorem holds_nil : Holds [] := by
  intro k hk
  simp at hk

theorem holds_cons {k : ℕ} {ks : List ℕ}
    (hk : E128.L81Chart.Goal k (E128.L97.target k)) (hs : Holds ks) : Holds (k :: ks) := by
  intro j hj
  rcases List.mem_cons.mp hj with he|hm
  · subst j
    exact hk
  · exact hs j hm

theorem holds_append {l r : List ℕ} (hl : Holds l) (hr : Holds r) :
    Holds (l ++ r) := by
  intro k hk
  rcases List.mem_append.mp hk with h|h
  · exact hl k h
  · exact hr k h

#print axioms holds_nil
#print axioms holds_cons
#print axioms holds_append
end
end E128.L91
