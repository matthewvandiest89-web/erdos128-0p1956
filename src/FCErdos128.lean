import HF3Literal

/-! The formal-conjectures wording of Erdős problem #128
(`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/128.lean`, theorem `erdos_128`),
proved in the sparse range `2|E| ≤ 0.1956 n²` from `E128.HF3.erdos128_sparse_nat_01956`. -/
namespace Erdos128

/-- Erdős Problem 128, sparse range (2|E| ≤ 0.1956 n²). Same wording as formal-conjectures `erdos_128`,
    with one extra density hypothesis. -/
theorem erdos_128.variants.density_01956 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      10000 * (2 * G.edgeSet.ncard) ≤ 1956 * Fintype.card V ^ 2 →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G hE h htf
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have h0' := h ∅ (by rw [Set.ncard_empty, h0]; omega)
    have hemp : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | mk a _ => exact absurd a.2 (Set.notMem_empty _)
    rw [hemp, Set.ncard_empty, h0] at h0'
    omega
  · have hE' : 10000 * (2 * G.edgeFinset.card) ≤ 1956 * (Fintype.card V) ^ 2 := by
      rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    obtain ⟨S, hS, hS2⟩ := E128.HF3.erdos128_sparse_nat_01956 G hpos htf hE'
    have h1 := h (↑S) (by rw [Set.ncard_coe_finset, hS]; omega)
    have key : (G.induce (↑S : Set V)).edgeSet.ncard ≤
        (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val)
      · intro e he
        induction e using Sym2.ind with
        | mk a b =>
          rw [SimpleGraph.mem_edgeSet] at he
          simp only [Sym2.map_mk, Finset.coe_filter, Set.mem_ofPred_eq,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mk_mem_sym2_iff]
          exact ⟨he, a.2, b.2⟩
      · exact (Sym2.map.injective Subtype.val_injective).injOn
    omega

end Erdos128

#print axioms Erdos128.erdos_128.variants.density_01956
