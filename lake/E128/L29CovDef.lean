import E128.L28Sym

/-!
# Phase 29 (note 216L): a kernel-cheap covering check

`E128.L28.coverTabOK` looks up the target representative by index (`List.getD`), which costs a
linear walk per table entry; at the last level (1897 targets, ~10⁵ entries) the kernel check runs
out of memory. Here the target mask is stored in the table itself and its membership in the list of
representatives is checked in a binary search tree (`BT.mem`, about 11 comparisons). Each row lists
the independent sets `S` it covers; the row check compares that list with the filter of all
independent sets, so no set is missed. Soundness (`cover_tree`) goes through `E128.L28.cover_succ`.
-/

namespace E128.L29

open E128.Seven (cC)
open E128.Eight (permN ext indepB decodeP permOKN permOKN_inj)
open E128.L28 (Covers cover_succ)

/-- Binary search trees of masks. -/
inductive BT where
  | leaf : BT
  | node : BT → ℕ → BT → BT

namespace BT

/-- Search (soundness does not need the search-tree property). -/
def mem : BT → ℕ → Bool
  | leaf, _ => false
  | node l k r, x => cond (Nat.beq x k) true (cond (Nat.blt x k) (mem l x) (mem r x))

/-- In-order list of the keys. -/
def toList : BT → List ℕ
  | leaf => []
  | node l k r => toList l ++ k :: toList r

theorem mem_sound : ∀ (t : BT) (x : ℕ), mem t x = true → x ∈ toList t
  | leaf, x, h => by simp [mem] at h
  | node l k r, x, h => by
    simp only [mem] at h
    simp only [toList, List.mem_append, List.mem_cons]
    cases hb : Nat.beq x k
    · rw [hb] at h
      simp only [cond_false] at h
      cases hc : Nat.blt x k
      · rw [hc] at h; exact Or.inr (Or.inr (mem_sound r x (by simpa using h)))
      · rw [hc] at h; exact Or.inl (mem_sound l x (by simpa using h))
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true hb))

end BT

/-- One row of a covering table: the representative `r` on `n` labels and, for every independent
set `S` (in increasing order), a target representative `t` on `n+1` labels and a permutation code
`c` with `permN (n+1) t (decodeP (n+1) c) = ext n r S`. -/
def rowOK (n : ℕ) (T : BT) (r : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (r < 2 ^ cC n) && (L.map (·.1) == (List.range (2 ^ n)).filter (indepB n r)) &&
    L.all fun e => T.mem e.2.1 && permOKN (n + 1) e.2.2 &&
      (permN (n + 1) e.2.1 (decodeP (n + 1) e.2.2) == ext n r e.1)

/-- A covering table. -/
def tabOK (n : ℕ) (T : BT) (rows : List (ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  rows.all fun p => rowOK n T p.1 p.2

/-- **Covering, one label more** (tree version). -/
theorem cover_tree {n : ℕ} {T : BT} {rows : List (ℕ × List (ℕ × ℕ × ℕ))}
    (h : tabOK n T rows = true) (hcov : Covers n (rows.map Prod.fst)) : Covers (n + 1) T.toList := by
  have hrow : ∀ r ∈ rows.map Prod.fst, ∃ L, rowOK n T r L = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact ⟨p.2, List.all_eq_true.1 h p hp⟩
  refine cover_succ (rows.map Prod.fst) T.toList (fun r hr => ?_) hcov (fun r hr S hS hind => ?_)
  · obtain ⟨L, hL⟩ := hrow r hr
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact hL.1.1
  · obtain ⟨L, hL⟩ := hrow r hr
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hL
    obtain ⟨⟨_, hlist⟩, hall⟩ := hL
    have hSmem : S ∈ L.map (·.1) := by
      rw [hlist]; exact List.mem_filter.2 ⟨List.mem_range.2 hS, hind⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hSmem
    obtain ⟨⟨hm, hc⟩, heq⟩ := hall e he
    exact ⟨e.2.1, BT.mem_sound T e.2.1 hm, _, permOKN_inj hc, heq⟩

end E128.L29
