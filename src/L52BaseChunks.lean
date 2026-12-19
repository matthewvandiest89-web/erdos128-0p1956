import L52BaseStream

/- Independent local certificates can use a fast column index and their
   own reader. Equality on valid pairs is enough to substitute the totals. -/
namespace E128.L52Base
open E128.L46Base
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

theorem by_groups (z : KeyMatrix) (l : List (List ℕ)) :
    portion z l.flatten = (l.map (portion z)).sum := by
  induction l with
  | nil => simp [portion,leaves]
  | cons xs l ih =>
    rw [List.flatten_cons,append,ih,List.map_cons,List.sum_cons]

attribute [local irreducible] pool4 kernel4
theorem same_subtotal {k : ℕ} {a b : KeyMatrix} (ha : ExactAt k a) (hb : ExactAt k b) :
    subtotal k a = subtotal k b := by
  have he : ∀ t : Bool, (∑ m ∈ slice4 k,track t (score a) m) =
                         ∑ m ∈ slice4 k,track t (score b) m := by
    intro t
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hm
    have h : score a m = score b m :=
      Int.cast_injective (α:=ℚ) ((exact_at ha hp hk).trans (exact_at hb hp hk).symm)
    simp only [track,delta4,h]
  exact Prod.ext (he false) (he true)

theorem fast_index {k : ℕ} {a b : Test → ℕ}
    (h : (flags k).all (fun f => decide (inside (unpack4 f) ≠ 0 →
      a (unpack4 f) = b (unpack4 f))) = true)
    {p : Test} (hp : validTest k p) : a p = b p := by
  obtain ⟨⟨f,hf,rfl⟩,hne⟩ := hp
  exact of_decide_eq_true (List.all_eq_true.mp h f hf) hne

#print axioms by_groups
#print axioms same_subtotal
#print axioms fast_index
end
end E128.L52Base
