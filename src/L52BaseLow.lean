import L51BaseDirected

/- The tail beyond the first 141 low-key positions contains no four-root row.
   Test the bound before accessing the metadata. -/
namespace E128.L52Base
open E128.L27 E128.L29 E128.L30 E128.L46Base E128.L51Base
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def gate (k i : ℕ) :=
  if i-10200 < 141 then decide (lowKeys.getD (i-10200) (0,0) = (4,k)) else false
def keptBl (k : ℕ) := blk220b.filter fun b => gate k b.1
def keptPr (k : ℕ) := prods.filter fun p => gate k p.2.1
def late (i : ℕ) := rowsB.getD (i-10200) dflt

theorem suffix : (lowKeys.drop 141).all (fun t => decide (t.1 ≠ 4)) = true := by
  decide +kernel

attribute [local irreducible] lowKeys rowsB rowsA rows220b prods blk220b

theorem late_eq {i : ℕ} (h : 10200 ≤ i) : rowAt i = late i := by
  unfold rowAt late
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,rows220b_split,
    List.getElem?_append_right (by rw [rowsA_length]; omega),rowsA_length]

theorem gate_eq (k i : ℕ) (h1 : 10200 ≤ i) (h2 : i-10200 < lowKeys.length)
    (h3 : (lowKeys.getD (i-10200) (0,0)).1 ≤ 5) :
    ((!((rowAt i).1 == 5)) && decide (k = (rowAt i).2.rkey)) = gate k i := by
  have he := (rowAt_low h1 h2).2
  have h : ((!((rowAt i).1 == 5)) && decide (k = (rowAt i).2.rkey)) =
      decide (lowKeys.getD (i-10200) (0,0) = (4,k)) := by
    rw [← he]
    change _ = decide (((rowAt i).1,(rowAt i).2.rkey) = (4,k))
    by_cases h5 : (rowAt i).1 = 5
    · simp [h5]
    · have h4 := (meta_ok h1 h2 h3 (by simp [h5])).1
      simp [h4,eq_comm]
  rw [h,gate]
  split
  · rfl
  · rename_i hn
    have hm : lowKeys.getD (i-10200) (0,0) ∈ lowKeys.drop 141 := by
      refine List.mem_iff_getElem?.mpr ⟨i-10200-141,?_⟩
      rw [List.getElem?_drop,show 141+(i-10200-141) = i-10200 by omega,
        List.getElem?_eq_getElem h2,List.getD_eq_getElem _ _ h2]
    have hn4 : (lowKeys.getD (i-10200) (0,0)).1 ≠ 4 :=
      of_decide_eq_true (List.all_eq_true.mp suffix _ hm)
    exact decide_eq_false (fun h => hn4 (congrArg Prod.fst h))

private theorem filtered {α : Type} (l : List α) (a b c : α → Bool)
    (h : ∀ x ∈ l, (a x && b x) = c x) : (l.filter a).filter b = l.filter c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have he := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases ha : a x <;> cases hb : b x <;>
      simp [List.filter_cons,← he,ha,hb,ht]

attribute [local irreducible] rowAt
theorem blocks_eq (k : ℕ) : blocks k = keptBl k := by
  unfold blocks blocks4 keptBl
  refine filtered _ _ _ _ fun b hb => ?_
  have h := List.all_eq_true.mp blkOK2_true b hb
  simp only [blkP,Bool.and_eq_true,decide_eq_true_eq] at h
  exact gate_eq k _ h.1.1 h.1.2 h.2

theorem products_eq (k : ℕ) : products k = keptPr k := by
  unfold products products4 keptPr
  refine filtered _ _ _ _ fun p hp => ?_
  have h := List.all_eq_true.mp prodOK2_true p hp
  simp only [prodP,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,_⟩,h3⟩ := h
  exact gate_eq k _ h1 h2 h3

#print axioms late_eq
#print axioms blocks_eq
#print axioms products_eq
end
end E128.L52Base
