import L38FiveQuotient
import L38FiveMass
import L38FiveCover
import L38Support
import L38TopEnd
import L38Fee

/-! A single partition of the five-root source suffices for every row.
Use the same incidence factors for the raw integer scores and the mass.
No orbit-dependent rounding or nine-vertex automorphism witness occurs. -/
namespace E128.L38Five
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 Finset
open E128.L38Top (row_mem r9_valid)
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 100000

def sourceKeys : Finset Sig := pool.filter fun s => sorted s = s

attribute [local irreducible] table R9 fingerprint inverse9 rebuild raw active
  E128.Eight.permN valid9 free9 fiveDomain owner candidates bits E128.L33Five.val
  pool byRow weighted fee sourceKeys FiveBound

theorem drop_zero_keys (r : ℕ) (lo : Sig → ℤ) :
    weighted r (byRow r) lo = weighted r sourceKeys lo := by
  unfold weighted
  apply sum_subset
  · intro s hs
    unfold byRow at hs
    obtain ⟨h,hc,_⟩ := mem_filter.mp hs
    unfold sourceKeys
    exact mem_filter.mpr ⟨h,hc⟩
  · intro s hs hn
    unfold sourceKeys at hs
    obtain ⟨h,hc⟩ := mem_filter.mp hs
    have hz : (bits r s).card = 0 := by
      by_contra he
      apply hn
      unfold byRow
      exact mem_filter.mpr ⟨h,hc,Nat.pos_of_ne_zero he⟩
    rw [hz,Nat.cast_zero,zero_mul,zero_mul]

theorem row_grouped {r : ℕ} (hr : r ∈ R9) (R : Finset Sig)
    (rep : Sig → Sig) (lo subtotal : Sig → ℤ)
    (hrep : ∀ s ∈ sourceKeys, rep s ∈ R)
    (hrel : ∀ s ∈ sourceKeys, Related s (rep s))
    (hsub : ∀ t ∈ R, subtotal t = ∑ s ∈ sourceKeys, if rep s = t then lo s else 0) :
    weighted r (byRow r) lo = weighted r R subtotal := by
  rw [drop_zero_keys]
  have he := grouped hr (r9_valid hr).1 sourceKeys R rep lo subtotal hrep hrel hsub
  unfold weighted at he ⊢
  exact he

/-- Use H = 5 * 10^91 for the exact scaled matrix. A class fee is
its cardinality times the fee of its common root. -/
theorem exact_column (H : ℤ) (hp : 0 < H)
    (R : Finset Sig) (rep : Sig → Sig) (lo totals rates : Sig → ℤ)
    (hrep : ∀ s ∈ sourceKeys, rep s ∈ R)
    (hrel : ∀ s ∈ sourceKeys, Related s (rep s))
    (hl : ∀ s ∈ sourceKeys, (lo s : ℚ) = (H : ℚ) * val s)
    (htot : ∀ t ∈ R, totals t = ∑ s ∈ sourceKeys, if rep s = t then lo s else 0)
    (hrate : ∀ t ∈ R, rates t = ∑ s ∈ sourceKeys, if rep s = t then fee s.1 else 0)
    (check : ∀ x ∈ table, x.c * weighted x.mask R rates * H ≤
      25000000 * weighted x.mask R totals) :
    ∀ x ∈ table, FiveBound x := by
  intro x hx
  have hr := row_mem hx
  obtain ⟨ht,hn⟩ := r9_valid hr
  have hm := normalized_total routed hr ht hn (fee_total ht) support
  rw [row_grouped hr R rep (fun s => fee s.1) rates hrep hrel hrate] at hm
  have hH : (H.toNat : ℤ) = H := Int.toNat_of_nonneg hp.le
  have hq : (H.toNat : ℚ) = (H : ℚ) := by exact_mod_cast hH
  apply fromFive
  refine massCert routed x hr ht hn (weighted x.mask R rates) hm lo H.toNat
    (by omega) ?_ ?_
  · intro s hs
    unfold byRow at hs
    obtain ⟨hpool,hc,_⟩ := mem_filter.mp hs
    have he : s ∈ sourceKeys := by
      unfold sourceKeys
      exact mem_filter.mpr ⟨hpool,hc⟩
    rw [hq]
    exact (hl s he).le
  · rw [hH,row_grouped hr R rep lo totals hrep hrel htot]
    exact check x hx

#print axioms drop_zero_keys
#print axioms row_grouped
#print axioms exact_column
end
end E128.L38Five
