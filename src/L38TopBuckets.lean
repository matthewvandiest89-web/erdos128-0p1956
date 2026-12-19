import L38TopEnd
import L38BaseOuter

/-! A single exact radix identity certifies all signed Top scores.
    It is enough to bound the sum of absolute contributions globally.
    The input stream is traversed once rather than filtered 1897 times. -/
namespace E128.L38Top
open E128.L29 E128.L33Top E128.L36Top E128.L38Outer Finset
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 100000

section General
variable {α : Type} (S : Finset α) (t : α → ℤ)

theorem code_zero (B : ℤ) (n : ℕ) : code B n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [E128.L38Outer.code,ih]

theorem code_single (B : ℤ) {n j : ℕ} (hj : j < n) :
    code B n (fun i => if j = i then 1 else 0) = B^j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [E128.L38Outer.code,code_zero]
    | succ j =>
      have h := ih (show j < n by omega)
      simp [E128.L38Outer.code,h,pow_succ']

theorem code_stream (B : ℤ) (n : ℕ) (f : α → ℕ → ℤ) :
    code B n (fun i => ∑ s ∈ S, t s * f s i) =
      ∑ s ∈ S, t s * code B n (f s) := by
  induction n generalizing f with
  | zero => simp [E128.L38Outer.code]
  | succ n ih =>
    simp only [E128.L38Outer.code]
    rw [ih (fun s i => f s (i+1)),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    ring

def bucket (j : α → ℕ) (i : ℕ) : ℤ :=
  ∑ s ∈ S, t s * (if j s = i then 1 else 0)

theorem bucket_bound (j : α → ℕ) (i : ℕ) :
    |bucket S t j i| ≤ ∑ s ∈ S, |t s| := by
  unfold bucket
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun s _ => ?_
  split <;> simp

theorem packed_buckets {B H : ℤ} (hb : 0 < B) (hh : H+H ≤ B)
    {n : ℕ} (j : α → ℕ) (hj : ∀ s ∈ S, j s < n) (w : ℕ → ℤ)
    (ht : (∑ s ∈ S, |t s|) < H)
    (hw : ∀ i < n, 0 ≤ w i + H ∧ w i + H < B)
    (he : (∑ s ∈ S, t s * B^(j s)) = code B n w) :
    ∀ i < n, bucket S t j i = w i := by
  have hc : code B n (bucket S t j) = code B n w := by
    unfold bucket
    rw [code_stream S t B n (fun s i => if j s = i then 1 else 0),← he]
    exact sum_congr rfl fun s hs => congrArg (t s * ·) (code_single B (hj s hs))
  have hz : code B n (fun i => bucket S t j i + H) = code B n (fun i => w i + H) := by
    rw [code_add B n (bucket S t j) (fun _ => H),code_add B n w (fun _ => H),hc]
  have hv : ∀ i < n, 0 ≤ bucket S t j i + H ∧ bucket S t j i + H < B := by
    intro i _
    have h := abs_lt.mp (lt_of_le_of_lt (bucket_bound S t j i) ht)
    omega
  intro i hi
  exact add_right_cancel (code_inj hb n _ _ hv hw hz i hi)
end General

def contribution (lo : Sig → ℤ) (s : Sig) : ℤ := (weight s : ℤ) * lo s

attribute [local irreducible] owner pool filed R9

theorem packed_top {B H : ℤ} (hb : 0 < B) (hh : H+H ≤ B)
    {n : ℕ} (idx : ℕ → ℕ) (hi : ∀ r ∈ R9, idx r < n)
    (hu : ∀ r ∈ R9, ∀ q ∈ R9, idx r = idx q → r = q)
    (lo : Sig → ℤ) (w : ℕ → ℤ)
    (ht : (∑ s ∈ pool, |contribution lo s|) < H)
    (hw : ∀ i < n, 0 ≤ w i + H ∧ w i + H < B)
    (he : (∑ s ∈ pool, contribution lo s * B^(idx (owner s))) = code B n w) :
    ∀ r ∈ R9, weighted (filed r) lo = w (idx r) := by
  have hj : ∀ s ∈ pool, idx (owner s) < n :=
    fun s hs => hi _ (owner_eq (pool_good hs)).1
  intro r hr
  rw [← packed_buckets pool (contribution lo) hb hh (fun s => idx (owner s)) hj w ht hw he
    (idx r) (hi r hr)]
  unfold weighted filed bucket contribution
  rw [sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have h : idx (owner s) = idx r ↔ owner s = r :=
    ⟨hu _ (owner_eq (pool_good hs)).1 r hr,congrArg idx⟩
  simp only [h,mul_ite,mul_one,mul_zero]

/-- A column check expressed entirely with integer bounds, an indexed
    list of signed totals, and the single radix identity above. -/
theorem packed_column {B H : ℤ} (hb : 0 < B) (hh : H+H ≤ B)
    {n : ℕ} (idx : ℕ → ℕ) (hi : ∀ r ∈ R9, idx r < n)
    (hu : ∀ r ∈ R9, ∀ q ∈ R9, idx r = idx q → r = q)
    (N : ℕ → ℤ) (hm : ∀ r ∈ R9, (autCount r : ℤ) * N r = 362880)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ s ∈ pool, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (w : ℕ → ℤ) (ht : (∑ s ∈ pool, |contribution lo s|) < H)
    (hw : ∀ i < n, 0 ≤ w i + H ∧ w i + H < B)
    (he : (∑ s ∈ pool, contribution lo s * B^(idx (owner s))) = code B n w)
    (hs : ∀ x ∈ E128.L30.table, x.a ≠ 0 →
      x.a * N x.mask * (den : ℤ) ≤ 50000000 * w (idx x.mask)) :
    ∀ x ∈ E128.L30.table, E128.L30.TopBound x := by
  refine top_column N lo den hp hm hl ?_
  intro x hx hz
  rw [packed_top hb hh idx hi hu lo w ht hw he x.mask (row_mem hx)]
  exact hs x hx hz

#print axioms packed_column
#print axioms packed_buckets
#print axioms packed_top
end
end E128.L38Top
