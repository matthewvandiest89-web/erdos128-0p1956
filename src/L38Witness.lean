import L33FiveActive
import E128.L29Chk

/-! A single product witness suffices for each five-root fee. Only the
indicated entry in prods and its source cut row need to be inspected. -/
namespace E128.L38Five
open E128.L27 E128.L29 E128.L33Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def productTest (k j : ℕ) : Bool :=
  match prods[j]? with
  | none => false
  | some p => decide (10200 ≤ p.2.1 ∧ p.2.1 - 10200 < lowKeys.length ∧
      lowKeys.getD (p.2.1 - 10200) (0,0) = (5,k))

private theorem test_mem {α : Type} (l : List α) (j : ℕ) (p : α)
    (h : l[j]? = some p) : p ∈ l := by
  induction l generalizing j with
  | nil => simp at h
  | cons a t ih =>
    cases j with
    | zero =>
      have he : a = p := by simpa using h
      exact List.mem_cons.mpr (Or.inl he.symm)
    | succ j =>
      exact List.mem_cons.mpr (Or.inr (ih j (by simpa using h)))

attribute [local irreducible] prods rowAt products blocks productsAt blocksAt active lowKeys

theorem active_of_test (k j : ℕ) (h : productTest k j = true) : active k = true := by
  unfold productTest at h
  cases he : prods[j]? with
  | none => simp [he] at h
  | some p =>
    rw [he] at h
    change decide (10200 ≤ p.2.1 ∧ p.2.1 - 10200 < lowKeys.length ∧
      lowKeys.getD (p.2.1 - 10200) (0,0) = (5,k)) = true at h
    obtain ⟨hl,hu,hk⟩ := of_decide_eq_true h
    have key : keyOf (rowAt p.2.1) = (5,k) := (rowAt_low hl hu).2.trans hk
    have ha : (rowAt p.2.1).1 = 5 := congrArg Prod.fst key
    have hb : (rowAt p.2.1).2.rkey = k := congrArg Prod.snd key
    have hm : p ∈ products := by
      unfold products
      exact List.mem_filter.mpr ⟨test_mem prods j p he,beq_iff_eq.mpr ha⟩
    have hp : p ∈ productsAt k := by
      unfold productsAt
      exact List.mem_filter.mpr ⟨hm,decide_eq_true hb.symm⟩
    unfold active
    cases ht : productsAt k with
    | nil => rw [ht] at hp; simp at hp
    | cons b t => simp

#print axioms active_of_test
end
end E128.L38Five
