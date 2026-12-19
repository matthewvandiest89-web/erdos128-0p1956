import L30Bridge
import E128.L28Split
/-! Exact reduction of the base column to vertex deletions, for the actual data of 220b. -/
namespace E128.L30
open E128.L29 E128.L27 E128.L28 E128.Eight E128.Seven Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

theorem square_lengths :
    sq220b.all (fun s => decide (s.1 = 7 ∨ s.1 + 2*s.2.1 ≤ 8)) = true := by
  decide +kernel

attribute [local irreducible] sq220b rows220b blk220b prods cutRows rowAt

def trunc8 (m : ℕ) := m % 2 ^ cC 8

theorem key8 (m : ℕ) {r : ℕ} (h : r ≤ 8) :
    trunc8 m % 2 ^ cC r = m % 2 ^ cC r :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (cC_mono h))

theorem cell8 (m : ℕ) {r a : ℕ} (hr : r ≤ 8) (ha : a < 8) :
    cellM r a (trunc8 m) = cellM r a m := by
  unfold cellM
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact adjC_mod (lt_of_lt_of_le i.isLt hr) ha

theorem row8 (m : ℕ) {r a b : ℕ} (X : D2Row) (hr : r ≤ 8) (ha : a < 8) (hb : b < 8) :
    rowV r X a b (trunc8 m) = rowV r X a b m := by
  unfold rowV
  rw [cell8 m hr ha,cell8 m hr hb]
  unfold trunc8
  rw [adjC_mod ha hb]

theorem sub8 (m : ℕ) {k : ℕ} (f : Fin k → ℕ) (h : ∀ i, f i < 8) :
    subMask k f (trunc8 m) = subMask k f m := by
  unfold subMask
  congr 1
  funext i j
  exact adjC_mod (h i) (h j)

theorem part8 {α : Type} (l : List α) (key : α → Bool) (ev : α → ℕ → ℚ) (m : ℕ)
    (h : ∀ x ∈ l, key x = true → ev x (trunc8 m) = ev x m) :
    part l key ev (trunc8 m) = part l key ev m := by
  unfold part
  congr 1
  refine List.map_congr_left fun x hx => ?_
  exact h x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2

theorem base8 (m : ℕ) : base (trunc8 m) = base m := by
  unfold base
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine part8 _ _ _ _ fun q hq hn => ?_
    unfold cutRows at hq
    have h := (rows220b_mem (List.mem_filter.mp hq).1).1
    simp at hn
    unfold cutT
    rw [key8 m (r := q.1) (by omega),row8 m q.2 (by omega) (by omega) (by omega)]
  · refine part8 _ _ _ _ fun q hq hn => ?_
    have h := List.all_eq_true.mp blkOK_true q hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp at hn
    have hr : (rowAt q.1).1 ≤ 4 := by omega
    unfold evBl locT
    rw [key8 m (r := (rowAt q.1).1) (by omega),
      row8 m (rowAt q.1).2 (by omega) (by omega) (by omega),
      cell8 m (r := (rowAt q.1).1) (a := (rowAt q.1).1 + 2) (by omega) (by omega),
      cell8 m (r := (rowAt q.1).1) (a := (rowAt q.1).1 + 3) (by omega) (by omega)]
  · refine part8 _ _ _ _ fun q hq hn => ?_
    have h := List.all_eq_true.mp prodOK_true q hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp at hn
    have hr : (rowAt q.2.1).1 ≤ 4 := by omega
    unfold evPr prodT
    rw [key8 m (r := (rowAt q.2.1).1) (by omega),
      row8 m (rowAt q.2.1).2 (by omega) (by omega) (by omega),
      row8 m (rowAt q.2.2).2 (by omega) (by omega) (by omega)]
  · refine part8 _ _ _ _ fun s hs hn => ?_
    have h := of_decide_eq_true (List.all_eq_true.mp square_lengths s hs)
    simp at hn
    have hr : s.1 + 2*s.2.1 ≤ 8 := h.resolve_left hn
    unfold evSq sqT
    rw [key8 m (r := s.1) (by omega),
      sub8 m (fun a : Fin (s.1+s.2.1) => a.val) (by intro i; omega),
      sub8 m (half2 s.1 s.2.1) (by intro i; unfold half2; split <;> omega)]

def delete8 (r : ℕ) (z : Fin 9) := trunc8 (permN 9 r (tauLast (k:=8) z))
def total8 (m : ℕ) := ∑ α : Equiv.Perm (Fin 8), base (permN 8 m α)

theorem lift_base (r : ℕ) : total r base = ∑ z : Fin 9, total8 (delete8 r z) := by
  unfold total run total8 delete8
  rw [sum_perm_last (k:=8) tauLast tauLast_last]
  refine sum_congr rfl fun z _ => sum_congr rfl fun α _ => ?_
  rw [Equiv.Perm.coe_mul, ← permN_permN_all r (tauLast z) (liftP 1 α) (liftP 1 α).injective,
    ← base8 (permN _ _ _)]
  unfold trunc8
  rw [permN_liftP_mod]

theorem base_iff (x : Row) : BaseBound x ↔
    (x.b : ℚ) ≤ scale * ∑ z : Fin 9, total8 (delete8 x.mask z) := by
  unfold BaseBound
  rw [lift_base]

#print axioms square_lengths
#print axioms base_iff
end
end E128.L30
