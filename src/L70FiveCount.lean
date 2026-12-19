import L70FiveEnvelope
import L68FivePacked

/- Every source signature contributes exactly once to the total span.
   An upper bound on the number of bounded signatures suffices here. -/
namespace E128.L70Five
open E128.L33Five E128.L38Five E128.L54Five E128.L55Five E128.L68Five
open E128.L56Five.Z (packetZ lifted)
open Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

variable {D : ℕ → Layout} {v : Matrices}

def Small (v : Matrices) : Prop :=
  ∀ k ∈ labels, ∀ p q, |v k p q| ≤ ceiling

private theorem all_fees :
    labels.all (fun k => decide (|fee k| ≤ 60)) = true := by decide +kernel

attribute [local irreducible] labels fee sourceKeys reps compact pairs roots

private theorem bounded_fee {k : ℕ} (hk : k ∈ labels) : |fee k| ≤ 60 :=
  of_decide_eq_true (List.all_eq_true.mp all_fees k hk)

private theorem pair_small (p : Pair) : pairWeight p ≤ 2 := by
  unfold pairWeight
  split <;> decide

private theorem weight_small (t : Sig) : |(weight t : ℤ)| ≤ 4 := by
  have h : weight t ≤ 2 * 2 := Nat.mul_le_mul (pair_small t.2.1) (pair_small t.2.2)
  rw [abs_of_nonneg (Int.ofNat_nonneg _)]
  exact_mod_cast (show weight t ≤ 4 from h)

private def universePair : Finset Pair :=
  range 32 ×ˢ (range 32 ×ˢ (univ : Finset Bool))

private theorem in_pair {k : ℕ} {p : Pair} (hp : p ∈ pairs k) : p ∈ universePair := by
  obtain ⟨_,ha,hb⟩ := pair_bounds hp
  exact mem_product.mpr ⟨mem_range.mpr ha,mem_product.mpr ⟨mem_range.mpr hb,mem_univ _⟩⟩

theorem source_limit (h : Checked D) : sourceKeys.card ≤ 2^32 := by
  let T := range 1024 ×ˢ (universePair ×ˢ universePair)
  have he : T.card = 2^32 := by
    norm_num [T,universePair,card_product,card_univ]
  refine (card_le_card (show sourceKeys ⊆ T from ?_)).trans he.le
  rintro ⟨k,p,q⟩ hs
  obtain ⟨hk,hp,hq⟩ := source_iff.mp hs
  exact mem_product.mpr ⟨mem_range.mpr (h k hk).small,mem_product.mpr
    ⟨in_pair hp,in_pair hq⟩⟩

attribute [local irreducible] spanSize groups rep

theorem span_total (h : Checked D) :
    (∑ t ∈ compact D, (spanSize D t : ℤ)) = (sourceKeys.card : ℤ) := by
  rw [compact_eq h]
  calc
    _ = ∑ t ∈ reps D, ∑ s ∈ sourceKeys, if rep D s = t then (1:ℤ) else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← group_size (t:=t) h ht,groups]
    _ = ∑ _s ∈ sourceKeys, (1:ℤ) := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [sum_ite_eq,ite_eq_left ((planned h).covers s hs)]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

attribute [local irreducible] weight firstRank secondRank fan

theorem score_bound (hv : Small v) (D : ℕ → Layout) (t : Sig) (hk : t.1 ∈ labels) :
    |E128.L68Five.score D v t| ≤ (spanSize D t : ℤ)*ceiling := by
  let a := if firstRank D t < secondRank D t then ceiling+ceiling else ceiling
  have h : ∀ p : Pair, |lifted D (v t.1) t p| ≤ a := by
    intro p
    let q := ((D t.1).choose p).back t.2.2
    change |v t.1 p q + (if firstRank D t < secondRank D t then v t.1 q p else 0)| ≤ a
    by_cases hlt : firstRank D t < secondRank D t
    · simp only [a,if_pos hlt]
      exact (abs_add_le _ _).trans (add_le_add (hv _ hk p q) (hv _ hk q p))
    · simp only [a,if_neg hlt,add_zero]
      exact hv _ hk p q
  rw [E128.L68Five.score,packetZ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ fan D t, a := sum_le_sum fun p _ => h p
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,spanSize]
      by_cases hlt : firstRank D t < secondRank D t
      · simp only [a,if_pos hlt,Nat.cast_mul,Nat.cast_ofNat]
        ring
      · simp only [a,if_neg hlt]

def price : ℤ := 4 * (524288*ceiling + 60)

private theorem combined {x y n w : ℤ}
    (hx : |x| ≤ n*ceiling) (hy : |y| ≤ 60) (hn : 0 ≤ n) (hw : |w| ≤ 4) :
    |w*(524288*x+n*y)| ≤ n*price := by
  have hy' : |n*y| ≤ n*60 := by
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hy hn
  have hx' : |524288*x| ≤ 524288*(n*ceiling) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 524288)]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  have h := (abs_add_le _ _).trans (add_le_add hx' hy')
  unfold price
  linarith only [h]

theorem deposit_bound (h : Checked D) (hv : Small v) {t : Sig} (ht : t ∈ compact D) :
    |deposit (together D v) t| ≤ (spanSize D t : ℤ)*price := by
  have hk : t.1 ∈ labels := by
    rw [compact_eq h] at ht
    rcases t with ⟨k,a,b⟩
    exact (labels_iff k).mp (rep_valid h ht).1
  unfold deposit together charge
  exact combined (score_bound hv D t hk) (bounded_fee hk)
    (Int.ofNat_nonneg _) (weight_small t)

attribute [local irreducible] deposit together

theorem norm_small (h : Checked D) (hv : Small v) :
    16 * (∑ t ∈ compact D, |deposit (together D v) t|) < 2^399 := by
  have hp : 0 ≤ price := by decide +kernel
  have hl : (sourceKeys.card : ℤ) ≤ (2:ℤ)^32 := by exact_mod_cast source_limit h
  have h1 : (∑ t ∈ compact D, |deposit (together D v) t|) ≤
      ∑ t ∈ compact D, (spanSize D t : ℤ)*price :=
    sum_le_sum fun _ ht => deposit_bound h hv ht
  rw [← sum_mul,span_total h] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hl hp)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℤ) ≤ 16))
    (by decide +kernel)

#print axioms source_limit
#print axioms span_total
#print axioms score_bound
#print axioms deposit_bound
#print axioms norm_small
end
end E128.L70Five
