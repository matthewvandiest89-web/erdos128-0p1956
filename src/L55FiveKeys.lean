import L55FiveGenerators

/- Check the root support using the short metadata projection already
   connected to all original product and block rows in L29Chk. -/
namespace E128.L55Five
open E128.L27 E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def labels : List ℕ := [0,1,3,11,12,13,30,75,76,77,86,94,222,236]
theorem metadata : lowKeys.all
    (fun q => decide (q.1 = 5 → q.2 ∈ labels)) = true := by decide +kernel
theorem sizes : labels.all (fun k => decide (k < 1024)) = true := by decide +kernel
theorem fees : labels.all (fun k => decide (fee k ≠ 0)) = true := by decide +kernel

attribute [local irreducible] lowKeys rowAt rows220b prods blk220b labels
theorem supported {i : ℕ} (h1 : 10200 ≤ i) (h2 : i-10200 < lowKeys.length)
    (h5 : (rowAt i).1 = 5) : (rowAt i).2.rkey ∈ labels := by
  have hm : keyOf (rowAt i) ∈ lowKeys := by
    rw [(rowAt_low h1 h2).2,List.getD_eq_getElem _ _ h2]
    exact List.getElem_mem h2
  have ht := List.all_eq_true.mp metadata _ hm
  rw [decide_eq_true_eq,keyOf_fst,keyOf_snd] at ht
  exact ht h5

theorem labels_iff (k : ℕ) : k ∈ roots ↔ k ∈ labels := by
  constructor
  · intro hk
    unfold roots at hk
    rw [List.mem_toFinset,List.mem_append] at hk
    rcases hk with hb | hp
    · obtain ⟨b,hbl,hbe⟩ := List.mem_map.mp hb
      subst k
      unfold blocks at hbl
      obtain ⟨hm,h5⟩ := List.mem_filter.mp hbl
      have h := List.all_eq_true.mp blkOK2_true b hm
      simp only [blkP,Bool.and_eq_true,decide_eq_true_eq] at h
      exact supported h.1.1 h.1.2 (eq_of_beq h5)
    · obtain ⟨p,hpr,hpe⟩ := List.mem_map.mp hp
      subst k
      unfold products at hpr
      obtain ⟨hm,h5⟩ := List.mem_filter.mp hpr
      have h := List.all_eq_true.mp prodOK2_true p hm
      simp only [prodP,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,_⟩,_⟩ := h
      exact supported h1 h2 (eq_of_beq h5)
  · intro hk
    exact active_root (support k (of_decide_eq_true (List.all_eq_true.mp fees k hk)))

theorem checked_iff (D : ℕ → Layout) :
    Checked D ↔ ∀ k ∈ labels, Valid k (D k) := by
  unfold Checked
  simp only [labels_iff]

def plain : Layout := ⟨fun _ => 0,fun _ => unchanged⟩
theorem plain_valid {k : ℕ} (hk : k ∈ labels) : Valid k plain := by
  have hs : k < 1024 := of_decide_eq_true (List.all_eq_true.mp sizes k hk)
  exact ⟨hs,fun _ _ => good_id hs plain⟩

def replaceOne (j : ℕ) (u : Layout) (k : ℕ) := if k = j then u else plain
theorem one_checked {j : ℕ} {u : Layout} (h : Valid j u) : Checked (replaceOne j u) := by
  rw [checked_iff]
  intro k hk
  by_cases he : k = j
  · subst k
    rw [replaceOne,if_pos rfl]
    exact h
  · rw [replaceOne,if_neg he]
    exact plain_valid hk

#print axioms labels_iff
#print axioms checked_iff
#print axioms one_checked
end
end E128.L55Five
