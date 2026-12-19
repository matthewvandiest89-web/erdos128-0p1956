import E128.L29Keys

/-! Phase 29 (note 216L): kernel check of the product side condition on `lowKeys`, in chunks of
100 products (one kernel check over all 1991 products with their `lowKeys` look-ups runs out of memory). -/

namespace E128.L29

open E128.L27 (D2Row rows220b blk220b prods)

set_option linter.style.longLine false

/-- The product side condition, cheap form (`μ ≥ 0` is `E128.L27.prods_ok`). -/
def prodP (pr : ℚ × ℕ × ℕ) : Bool :=
  decide (10200 ≤ pr.2.1) && decide (pr.2.1 - 10200 < lowKeys.length) &&
    decide (10200 ≤ pr.2.2) && decide (pr.2.2 - 10200 < lowKeys.length) &&
    decide (lowKeys.getD (pr.2.1 - 10200) (0, 0) = lowKeys.getD (pr.2.2 - 10200) (0, 0)) &&
    decide ((lowKeys.getD (pr.2.1 - 10200) (0, 0)).1 ≤ 5)

theorem all_take_drop {α : Type*} (P : α → Bool) (l : List α) (m : ℕ) :
    l.all P = ((l.take m).all P && (l.drop m).all P) := by
  rw [← List.all_append, List.take_append_drop]

/-- A list check, chunk by chunk. -/
theorem all_chunks {α : Type*} (P : α → Bool) (m : ℕ) : ∀ (n : ℕ) (l : List α), l.length ≤ m * n →
    (∀ k < n, ((l.drop (m * k)).take m).all P = true) → l.all P = true
  | 0, l, hl, _ => by
    have : l = [] := by simpa using hl
    subst this; rfl
  | n + 1, l, hl, h => by
    rw [all_take_drop P l m, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    have hl' : (l.drop m).length ≤ m * n := by
      rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega
    refine all_chunks P m n (l.drop m) hl' fun k hk => ?_
    have e : (l.drop m).drop (m * k) = l.drop (m * (k + 1)) := by
      rw [List.drop_drop]; congr 1; ring
    rw [e]; exact h (k + 1) (by omega)

theorem prodP00 : ((prods.drop (100 * 0)).take 100).all prodP = true := by decide +kernel
theorem prodP01 : ((prods.drop (100 * 1)).take 100).all prodP = true := by decide +kernel
theorem prodP02 : ((prods.drop (100 * 2)).take 100).all prodP = true := by decide +kernel
theorem prodP03 : ((prods.drop (100 * 3)).take 100).all prodP = true := by decide +kernel
theorem prodP04 : ((prods.drop (100 * 4)).take 100).all prodP = true := by decide +kernel
theorem prodP05 : ((prods.drop (100 * 5)).take 100).all prodP = true := by decide +kernel
theorem prodP06 : ((prods.drop (100 * 6)).take 100).all prodP = true := by decide +kernel
theorem prodP07 : ((prods.drop (100 * 7)).take 100).all prodP = true := by decide +kernel
theorem prodP08 : ((prods.drop (100 * 8)).take 100).all prodP = true := by decide +kernel
theorem prodP09 : ((prods.drop (100 * 9)).take 100).all prodP = true := by decide +kernel
theorem prodP10 : ((prods.drop (100 * 10)).take 100).all prodP = true := by decide +kernel
theorem prodP11 : ((prods.drop (100 * 11)).take 100).all prodP = true := by decide +kernel
theorem prodP12 : ((prods.drop (100 * 12)).take 100).all prodP = true := by decide +kernel
theorem prodP13 : ((prods.drop (100 * 13)).take 100).all prodP = true := by decide +kernel
theorem prodP14 : ((prods.drop (100 * 14)).take 100).all prodP = true := by decide +kernel
theorem prodP15 : ((prods.drop (100 * 15)).take 100).all prodP = true := by decide +kernel
theorem prodP16 : ((prods.drop (100 * 16)).take 100).all prodP = true := by decide +kernel
theorem prodP17 : ((prods.drop (100 * 17)).take 100).all prodP = true := by decide +kernel
theorem prodP18 : ((prods.drop (100 * 18)).take 100).all prodP = true := by decide +kernel
theorem prodP19 : ((prods.drop (100 * 19)).take 100).all prodP = true := by decide +kernel

theorem prods_length : prods.length ≤ 100 * 20 := by decide +kernel

theorem prodOK2_true : prods.all prodP = true :=
  all_chunks prodP 100 20 prods prods_length fun k hk => by
    interval_cases k
    exacts [prodP00, prodP01, prodP02, prodP03, prodP04, prodP05, prodP06, prodP07, prodP08, prodP09, prodP10, prodP11, prodP12, prodP13, prodP14, prodP15, prodP16, prodP17, prodP18, prodP19]

end E128.L29
