import L38Done
import L38FiveExact
import L38BaseTemplate

/- It suffices to bound the sum of all directed scores in a group.
   No symmetry of the score or equalities between per-key roundings are
   assumed. One integer check per table row then proves the exact hf
   hypothesis of L38Final.four_checks, with no supplied mass table. -/
namespace E128.L54Five
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L38Five E128.L38Final Finset
open E128.L33Top (autCount)
open E128.L38Top (row_mem r9_valid)
open E128.L38Template (H5)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def groups (rep : Sig → Sig) (t : Sig) :=
  sourceKeys.filter fun s => rep s = t

def rate (rep : Sig → Sig) (t : Sig) : ℤ :=
  ((groups rep t).card : ℤ) * fee t.1

def correction : ℤ := 2*10^84
theorem scale_eq : H5 = 25000000*correction ∧ 0 < correction := by
  norm_num [H5,correction]

structure Plan (R : Finset Sig) (rep : Sig → Sig) : Prop where
  covers : ∀ s ∈ sourceKeys, rep s ∈ R
  related : ∀ s ∈ sourceKeys, Related s (rep s)
  sameRoot : ∀ s ∈ sourceKeys, (rep s).1 = s.1

attribute [local irreducible] table R9 pool E128.L33Five.val bits fee autCount mass
  E128.Eight.permN E128.L35.free9

variable {R : Finset Sig} {rep : Sig → Sig}

theorem extend (r : ℕ) :
    fiveSum r = ∑ s ∈ sourceKeys, ((bits r s).card : ℚ)*(weight s : ℚ)*val s := by
  unfold fiveSum
  apply sum_subset
  · intro s hs
    unfold byRow at hs
    obtain ⟨h,hc,_⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h,hc⟩
  · intro s hs hn
    obtain ⟨h,hc⟩ := mem_filter.mp hs
    have hz : (bits r s).card = 0 := by
      by_contra he
      apply hn
      unfold byRow
      exact mem_filter.mpr ⟨h,hc,Nat.pos_of_ne_zero he⟩
    rw [hz,Nat.cast_zero,zero_mul,zero_mul]

attribute [local irreducible] sourceKeys
theorem rate_sum (h : Plan R rep) (t : Sig) :
    rate rep t = ∑ s ∈ sourceKeys, if rep s = t then fee s.1 else 0 := by
  rw [← sum_filter]
  change ((groups rep t).card : ℤ)*fee t.1 = ∑ s ∈ groups rep t, fee s.1
  calc
    _ = ∑ _s ∈ groups rep t, fee t.1 := by rw [sum_const,nsmul_eq_mul]
    _ = _ := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hm,he⟩ := mem_filter.mp hs
      rw [← he,h.sameRoot s hm]

theorem rate_mass (h : Plan R rep) {r : ℕ} (hr : r ∈ R9) :
    weighted r R (rate rep) = mass r := by
  obtain ⟨ht,hn⟩ := r9_valid hr
  have hm := normalized_total routed hr ht hn (fee_total ht) support
  rw [row_grouped hr R rep (fun s => fee s.1) (rate rep) h.covers h.related
    (fun t _ => rate_sum h t)] at hm
  have ha : (autCount r : ℤ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hm
    norm_num at hm
  exact mul_left_cancel₀ ha (hm.trans (exact_mass r hr).symm)

def multiplicity (r : ℕ) (s : Sig) : ℚ :=
  ((bits r s).card : ℚ)*(weight s : ℚ)

theorem real_groups (h : Plan R rep) {r : ℕ} (hr : r ∈ R9) :
    fiveSum r = ∑ t ∈ R, multiplicity r t * ∑ s ∈ groups rep t, val s := by
  rw [extend]
  calc
    _ = ∑ s ∈ sourceKeys, multiplicity r (rep s) * val s := by
      refine sum_congr rfl fun s hs => ?_
      have he := h.related s hs
      rw [multiplicity,same_bits hr (r9_valid hr).1 he,he.1]
    _ = ∑ s ∈ sourceKeys, ∑ t ∈ R,
        multiplicity r t * (if rep s = t then val s else 0) := by
      refine sum_congr rfl fun s hs => ?_
      simp only [mul_ite,mul_zero]
      rw [sum_ite_eq,ite_eq_left (h.covers s hs)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum,groups,sum_filter]

theorem grouped_score (h : Plan R rep) {r : ℕ} (hr : r ∈ R9) (z : Sig → ℤ)
    (hz : ∀ t ∈ R, (z t : ℚ) ≤ (H5 : ℚ) * ∑ s ∈ groups rep t, val s) :
    (weighted r R z : ℚ) ≤ (H5 : ℚ)*fiveSum r := by
  rw [weighted,Int.cast_sum,real_groups h hr,mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rw [mul_left_comm (H5 : ℚ)]
  have hp : 0 ≤ multiplicity r t := by unfold multiplicity; positivity
  exact mul_le_mul_of_nonneg_left (hz t ht) hp

def residual (rep : Sig → Sig) (z : Sig → ℤ) (c : ℤ) (t : Sig) :=
  z t - correction*c*rate rep t

theorem residual_sum (h : Plan R rep) {r : ℕ} (hr : r ∈ R9) (z : Sig → ℤ) (c : ℤ) :
    weighted r R (residual rep z c) = weighted r R z - correction*c*mass r := by
  rw [← rate_mass h hr]
  unfold weighted residual
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem scale_down {c n w : ℤ} {s : ℚ}
    (hw : (w : ℚ) ≤ (H5 : ℚ)*s) (hn : 0 ≤ w - correction*c*n) :
    (c : ℚ)*(n : ℚ) ≤ 25000000*s := by
  have hp : (0 : ℚ) < correction := by exact_mod_cast scale_eq.2
  have hc : (correction : ℚ)*(c : ℚ)*(n : ℚ) ≤ (w : ℚ) := by
    exact_mod_cast (sub_nonneg.mp hn)
  rw [scale_eq.1,Int.cast_mul,Int.cast_ofNat] at hw
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hc,hw]

theorem hf_of_sums (h : Plan R rep) (z : Sig → ℤ)
    (hz : ∀ t ∈ R, (z t : ℚ) ≤ (H5 : ℚ) * ∑ s ∈ groups rep t, val s)
    (hc : ∀ x ∈ table, 0 ≤ weighted x.mask R (residual rep z x.c)) :
    ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask := by
  intro x hx
  have hr := row_mem hx
  have hn := hc x hx
  rw [residual_sum h hr] at hn
  exact scale_down (grouped_score h hr z hz) hn

#print axioms rate_mass
#print axioms real_groups
#print axioms grouped_score
#print axioms residual_sum
#print axioms hf_of_sums
end
end E128.L54Five
