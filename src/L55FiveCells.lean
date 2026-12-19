import L55FiveGenerators

/- A test pair belongs to the domain iff its two cells belong to the
   independent-cell list, the order is correct, and an edge is allowed.
   This avoids searching a list of up to 650 triples twice per check. -/
namespace E128.L55Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def allowed (k : ℕ) (p : Pair) : Bool :=
  decide (p.1 ∈ cells k ∧ p.2.1 ∈ cells k ∧ p.1 ≤ p.2.1 ∧
    (p.2.2 = true → apart p.1 p.2.1 = true))

attribute [local irreducible] cells apart
theorem pair_member {k : ℕ} {p : Pair} (h : allowed k p = true) : p ∈ pairs k := by
  rcases p with ⟨a,b,e⟩
  simp only [allowed,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hab,he⟩ := h
  unfold pairs
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  rw [if_pos hab]
  cases e
  · split <;> simp
  · rw [if_pos (he rfl)]
    simp

set_option synthInstance.maxSize 4096
def fastTest (k : ℕ) (rank : Pair → ℕ) (α : P5) (p : Pair) :=
  let g := motion α
  let b := flipped α p
  allowed k (g.send p) && allowed k (g.back p) &&
    decide (g.back (g.send p) = p ∧ g.send (g.back p) = p ∧ rank (g.send p) = rank p ∧
      renamePair α (orient b p) = g.send p ∧
      renamePair α⁻¹ (orient b (g.send p)) = p ∧ pairWeight p = pairWeight (g.send p))

attribute [local irreducible] pairs motion allowed flipped
theorem reduce_test {k : ℕ} {rank : Pair → ℕ} {α : P5} {p : Pair}
    (h : fastTest k rank α p = true) : oneTest k rank α p = true := by
  simp only [fastTest,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold oneTest
  exact decide_eq_true ⟨pair_member h.1.1,pair_member h.1.2,h.2⟩

theorem reduce_all {k : ℕ} {rank : Pair → ℕ} {α : P5}
    (h : (pairs k).all (fastTest k rank α) = true) :
    (pairs k).all (oneTest k rank α) = true :=
  List.all_eq_true.mpr (fun p hp => reduce_test (List.all_eq_true.mp h p hp))

#print axioms pair_member
#print axioms reduce_all
end
end E128.L55Five
