import L38Done
import L46OddTotals
import L37Fast

/- A direct reduction to the ht hypothesis of L46Three. Integer witnesses
   are checked on signed rows. Their orders are eliminated by exact_mass. -/
namespace E128.L68Top
open E128.L29 E128.L30 E128.L33Top E128.L36Top E128.L37 E128.L46Odd
open E128.L38Final E128.L38Top Finset
open E128.L38Outer (code)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def base : ℤ := 2^448
def middle : ℤ := 2^447

structure Item where
  row : Row
  orderCode : ℕ
  size : ℕ
  moves : List ℕ
  colours : ℕ

def record (t : Item) : AutoRow :=
  ⟨t.row.mask,t.orderCode,t.size,t.moves⟩

def check (W : ℕ → ℤ) (t : Item) : Bool :=
  if t.row.a = 0 then true else
    fast (record t) t.colours &&
      decide (0 < t.size ∧ t.row.a * 362880 * H7 ≤
        50000000 * (t.size : ℤ) * W (slot9 t.row.mask))

def Pass (W : ℕ → ℤ) :=
  ∀ x ∈ table, x.a ≠ 0 → 0 < autCount x.mask ∧
    x.a * 362880 * H7 ≤ 50000000 * (autCount x.mask : ℤ) * W (slot9 x.mask)

def Goal (k : ℕ) (g : Totals7) : Prop :=
  ∃ d : Block7, Active7 k d ∧ portion7 base d k = g

attribute [local irreducible] table autCount R9 fast H7 slot9
  pool filed weighted value global7 mass sevenSum roots portion7

theorem passed (W : ℕ → ℤ) (l : List Item) (hm : l.map Item.row = table)
    (hc : l.all (check W) = true) : Pass W := by
  intro x hx hn
  rw [← hm] at hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have he := List.all_eq_true.mp hc t ht
  rw [check,ite_eq_right hn,Bool.and_eq_true,decide_eq_true_eq] at he
  have ho : autCount t.row.mask = t.size := fast_sound he.1
  rw [ho]
  exact he.2

theorem score_bound (d : ℕ → Block7) (hd : ∀ k ∈ roots, Active7 k (d k))
    (r : ℕ) :
    (weighted (filed r) (global7 d) : ℚ) ≤ (H7 : ℚ)*sevenSum r := by
  rw [weighted,Int.cast_sum,sevenSum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  unfold filed at hs
  have hp : s ∈ pool := (mem_filter.mp hs).1
  have he := global7_le d hd hp
  rw [Int.cast_mul,Int.cast_natCast,mul_left_comm (H7 : ℚ)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

private theorem cancel_order {a m z : ℤ} {o : ℕ} {S : ℚ}
    (ho : 0 < o) (hm : (o : ℤ)*m = 362880)
    (hi : a * 362880 * H7 ≤ 50000000 * (o : ℤ) * z)
    (hz : (z : ℚ) ≤ (H7 : ℚ)*S) : (a : ℚ)*m ≤ 50000000*S := by
  have hpos : (0 : ℚ) < o := by exact_mod_cast ho
  have hh : (0 : ℚ) < H7 := by norm_num [H7]
  rw [← hm] at hi
  have hq : (a : ℚ)*((o : ℚ)*m)*H7 ≤ 50000000*(o : ℚ)*z := by exact_mod_cast hi
  have he := mul_le_mul_of_nonneg_left hz (show (0:ℚ) ≤ 50000000*o by positivity)
  apply (mul_le_mul_iff_right₀ (mul_pos hpos hh)).mp
  linarith only [hq,he]

theorem ht_of_data (d : ℕ → Block7) (t : ℕ → Totals7) (W : ℕ → ℤ)
    (hd : ∀ k ∈ roots, Active7 k (d k))
    (ht : ∀ k ∈ roots, portion7 base (d k) k = t k)
    (hs : (roots.map t).sum.1 < middle)
    (hw : ∀ i < 1897, 0 ≤ W i + middle ∧ W i + middle < base)
    (he : (roots.map t).sum.2 = code base 1897 W)
    (hc : Pass W) :
    ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask := by
  rw [subtotals7 base d t ht] at hs he
  have hz := packed_top (by decide +kernel : 0 < base)
    (by decide +kernel : middle+middle ≤ base)
    slot9 (fun r hr => (indexed9 r hr).1) unique9 (global7 d) W hs hw he
  intro x hx hn
  have hr := row_mem hx
  have h := hc x hx hn
  have hl := score_bound d hd x.mask
  rw [hz x.mask hr] at hl
  exact cancel_order h.1 (exact_mass x.mask hr) h.2 hl

theorem ht_of_goals (t : ℕ → Totals7) (W : ℕ → ℤ)
    (hg : ∀ k ∈ roots, Goal k (t k))
    (hs : (roots.map t).sum.1 < middle)
    (hw : ∀ i < 1897, 0 ≤ W i + middle ∧ W i + middle < base)
    (he : (roots.map t).sum.2 = code base 1897 W)
    (hc : Pass W) :
    ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask := by
  classical
  let d : ℕ → Block7 := fun k =>
    if h : k ∈ roots then Classical.choose (hg k h)
    else ⟨⟨0,[],[]⟩,[],[]⟩
  have h : ∀ k ∈ roots, Active7 k (d k) ∧ portion7 base (d k) k = t k := by
    intro k hk
    dsimp only [d]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hg k hk)
  exact ht_of_data d t W (fun k hk => (h k hk).1) (fun k hk => (h k hk).2)
    hs hw he hc

#print axioms passed
#print axioms score_bound
#print axioms ht_of_data
#print axioms ht_of_goals
end
end E128.L68Top
