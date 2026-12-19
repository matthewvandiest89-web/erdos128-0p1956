import L38TopScale
import L33Five

/- Exact denominator identities for the actual five- and seven-root value functions. -/
namespace E128.L38Template
open E128.L27 E128.L29 E128.L30 E128.L33Five Finset
open E128.L38Top (H7 sum_scaled)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 100000

def H5 : ℤ := 5 * 10^91
theorem common : 0 < H5 ∧ 0 < H7 ∧ H7 = (5 * 10^29) * H5 := by
  norm_num [H5,H7]

/-- Group repeated first indices of a sparse coefficient matrix. -/
def rhs {α : Type} (l : List α) (ix : α → ℕ) (y : α → ℤ) (i : ℕ) : ℤ :=
  (l.map fun q => if ix q = i then y q else 0).sum

theorem gather {α : Type} (S : Finset ℕ) (l : List α) (ix : α → ℕ)
    (x : ℕ → ℤ) (y : α → ℤ) (h : ∀ q ∈ l, ix q ∈ S) :
    (l.map fun q => x (ix q) * y q).sum = ∑ i ∈ S, x i * rhs l ix y i := by
  induction l with
  | nil => simp [rhs]
  | cons q l ih =>
    have hq := h q (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun u hu => h u (List.mem_cons_of_mem q hu))]
    simp only [rhs,List.map_cons,List.sum_cons,mul_add,sum_add_distrib,mul_ite,mul_zero]
    rw [sum_ite_eq,ite_eq_left hq]

attribute [local irreducible] blocks products rowAt blk220b prods rows220b

theorem block_scaled (s : Sig) (b : Bl) (X Y L Z K : ℤ)
    (hH : H5 = K*L*Z)
    (hx : (X : ℚ) = (L : ℚ) * rowSum (rowAt b.1).2 s.2.1)
    (hy : (Y : ℚ) = (Z : ℚ) * gram b.2 s.2.2) :
    ((X * (if s.1 = (rowAt b.1).2.rkey then 2*K*Y else 0) : ℤ) : ℚ) =
      (H5 : ℚ) * tableBl b s := by
  by_cases h : s.1 = (rowAt b.1).2.rkey
  · rw [tableBl,ite_eq_left h,ite_eq_left h,hH]
    push_cast
    rw [hx,hy]
    ring
  · simp [tableBl,h]

theorem product_scaled (s : Sig) (p : Pr) (X Y c L W K : ℤ)
    (hH : H5 = K*L*L*W)
    (hx : (X : ℚ) = (L : ℚ) * rowSum (rowAt p.2.1).2 s.2.1)
    (hy : (Y : ℚ) = (L : ℚ) * rowSum (rowAt p.2.2).2 s.2.2)
    (hc : (c : ℚ) = (W : ℚ) * p.1) :
    ((X * (if s.1 = (rowAt p.2.1).2.rkey then -K*c*Y else 0) : ℤ) : ℚ) =
      (H5 : ℚ) * tablePr p s := by
  by_cases h : s.1 = (rowAt p.2.1).2.rkey
  · rw [tablePr,ite_eq_left h,ite_eq_left h,hH]
    push_cast
    rw [hx,hy,hc]
    ring
  · simp [tablePr,h]

def entry5 (S : Finset ℕ) (X : ℕ → ℤ) (Y : Bl → ℤ) (Z : Pr → ℤ) : ℤ :=
  ∑ i ∈ S, X i * (rhs blocks Prod.fst Y i + rhs products (fun p => p.2.1) Z i)

theorem exact5 (s : Sig) (S : Finset ℕ) (X : ℕ → ℤ) (Y : Bl → ℤ) (Z : Pr → ℤ)
    (hb : ∀ b ∈ blocks, b.1 ∈ S)
    (hp : ∀ p ∈ products, p.2.1 ∈ S)
    (hy : ∀ b ∈ blocks, ((X b.1 * Y b : ℤ) : ℚ) = (H5 : ℚ) * tableBl b s)
    (hz : ∀ p ∈ products, ((X p.2.1 * Z p : ℤ) : ℚ) = (H5 : ℚ) * tablePr p s) :
    (entry5 S X Y Z : ℚ) = (H5 : ℚ) * val s := by
  unfold entry5
  simp only [mul_add,sum_add_distrib]
  rw [← gather S blocks Prod.fst X Y hb,← gather S products (fun p => p.2.1) X Z hp]
  rw [Int.cast_add,sum_scaled H5 blocks (fun b => X b.1 * Y b) (fun b => tableBl b s) hy,
    sum_scaled H5 products (fun p => X p.2.1 * Z p) (fun p => tablePr p s) hz,← mul_add]
  rfl

open E128.L33Top (cuts cutPair blockPair value)

theorem exact7 (k a b : ℕ) (e : Bool) (C : ℕ × D2Row → ℤ) (G : Sq → ℤ)
    (hc : ∀ q ∈ cuts k, (C q : ℚ) = (H7 : ℚ) * cutPair a b e q)
    (hg : ∀ s ∈ E128.L33Top.blocks k, (G s : ℚ) = (H7 : ℚ) * blockPair k a b s) :
    ((((cuts k).map C).sum + ((E128.L33Top.blocks k).map G).sum : ℤ) : ℚ) =
      (H7 : ℚ) * value (k,a,b,e) := by
  rw [Int.cast_add,sum_scaled H7 _ _ _ hc,sum_scaled H7 _ _ _ hg,← mul_add,value]

#print axioms common
#print axioms gather
#print axioms block_scaled
#print axioms product_scaled
#print axioms exact5
#print axioms exact7
end
end E128.L38Template
