import L46BaseSym

/- Every four-root source row has key at most 11. Thus masks 12, 13
   and 30 require only the Gram terms of the symmetric model. -/
namespace E128.L46Base
open E128.L27 E128.L28 E128.L29 E128.L30
open E128.L33Five (dot tableBl tablePr sorted)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def smallKey (q : ℕ × ℕ) := decide (q.1 = 4 → q.2 ≤ 11)
theorem small_keys : lowKeys.all smallKey = true := by decide +kernel

attribute [local irreducible] lowKeys rowAt rows220b blk220b prods roots4
theorem row_small {i : ℕ} (h1 : 10200 ≤ i) (h2 : i-10200 < lowKeys.length)
    (h : (rowAt i).1 = 4) : (rowAt i).2.rkey ≤ 11 := by
  have hm : keyOf (rowAt i) ∈ lowKeys := by
    rw [(rowAt_low h1 h2).2,List.getD_eq_getElem _ _ h2]
    exact List.getElem_mem h2
  have he := List.all_eq_true.mp small_keys _ hm
  rw [smallKey,decide_eq_true_eq,keyOf_fst,keyOf_snd] at he
  exact he h

theorem block_small {b : Bl} (hb : b ∈ blocks4) : (rowAt b.1).2.rkey ≤ 11 := by
  have h := List.all_eq_true.mp blkOK2_true b (List.mem_filter.mp hb).1
  simp only [blkP,Bool.and_eq_true,decide_eq_true_eq] at h
  exact row_small h.1.1 h.1.2 (block_support hb).1

theorem product_small {p : Pr} (hp : p ∈ products4) : (rowAt p.2.1).2.rkey ≤ 11 := by
  have h := List.all_eq_true.mp prodOK2_true p (List.mem_filter.mp hp).1
  simp only [prodP,Bool.and_eq_true,decide_eq_true_eq] at h
  exact row_small h.1.1.1.1.1 h.1.1.1.1.2 (product_support hp).1

private theorem dot_nil {α : Type} (l : List α) (f : α → State → ℚ) (s : State)
    (h : ∀ a ∈ l, f a s = 0) : dot l f s = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold dot at ht ⊢
    rw [List.map_cons,List.sum_cons,h a (by simp),zero_add,ht]

attribute [local irreducible] blocks4 products4 squares4
theorem directed_zero {s : State} (h : 11 < s.1) : directed s = 0 := by
  have hb : ∀ b ∈ blocks4, tableBl b (sorted s) = 0 := by
    intro b hm
    have hn : (sorted s).1 ≠ (rowAt b.1).2.rkey :=
      ne_of_gt (lt_of_le_of_lt (block_small hm) h)
    exact if_neg hn
  have hp : ∀ p ∈ products4, tablePr p (sorted s) = 0 := by
    intro p hm
    have hn : (sorted s).1 ≠ (rowAt p.2.1).2.rkey :=
      ne_of_gt (lt_of_le_of_lt (product_small hm) h)
    exact if_neg hn
  rw [directed,dot_nil _ _ _ hb,dot_nil _ _ _ hp,zero_add]

theorem pure_gram {s : State} (h : 11 < s.1) :
    kernel4 s = -2 * dot squares4 gated s := by
  rw [kernel4,directed_zero h,directed_zero (s:=switch s) h]
  ring

#print axioms small_keys
#print axioms directed_zero
#print axioms pure_gram
end
end E128.L46Base
