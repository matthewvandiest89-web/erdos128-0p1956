import L56FiveInteger
import L55FiveTotals

/- Evaluate all directed entries at 2*H5. The packet comparison itself
   only involves integers, and does not require the entries to be even. -/
namespace E128.L56Five.Z
open E128.L33Five E128.L38Five E128.L54Five E128.L55Five Finset
open E128.L38Template (H5)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

variable {D : ℕ → Layout} {k : ℕ} {a b : Pair} {g : ℕ → Bool}
  {u : ℕ → Linear} {bl : List IBlock} {pr : List IProd}

def lifted (D : ℕ → Layout) (v : Pair → Pair → ℤ) (t : Sig) (p : Pair) : ℤ :=
  let q := ((D t.1).choose p).back t.2.2
  v p q + if firstRank D t < secondRank D t then v q p else 0
def packetZ (D : ℕ → Layout) (v : Pair → Pair → ℤ) (t : Sig) : ℤ :=
  ∑ p ∈ fan D t, lifted D v t p

attribute [local irreducible] E128.L33Five.val reps sourceKeys pairs roots entry
theorem lifted_eq (h : Checked D) (ht : (k,a,b) ∈ reps D)
    (hu : Accurate k g u bl pr) {p : Pair} (hp : p ∈ fan D (k,a,b)) :
    (lifted D (entry u bl pr) (k,a,b) p : ℚ) = (H : ℚ)*signedLine D (k,a,b) p := by
  obtain ⟨hk,_,hb,_⟩ := rep_valid h ht
  have hm : p ∈ pairs k := List.mem_toFinset.mp (mem_filter.mp hp).1
  let q := ((D k).choose p).back b
  have hq : q ∈ pairs k := ((h k hk).certified p hm).returns b hb
  have v := entry_eq hu p q (pair_bounds hq).2.1 (pair_bounds hq).2.2
  have w := entry_eq hu q p (pair_bounds hm).2.1 (pair_bounds hm).2.2
  let t : Sig := (k,a,b)
  change ((entry u bl pr p q +
    (if firstRank D t < secondRank D t then entry u bl pr q p else 0) : ℤ) : ℚ) =
    (H : ℚ)*(E128.L33Five.val (k,p,q) + if firstRank D t < secondRank D t
      then E128.L33Five.val (k,q,p) else 0)
  by_cases hr : firstRank D t < secondRank D t
  · rw [ite_eq_left hr,ite_eq_left hr,Int.cast_add,v,w,mul_add]
  · rw [ite_eq_right hr,ite_eq_right hr,add_zero,add_zero,v]

theorem packetZ_eq (h : Checked D) (ht : (k,a,b) ∈ reps D)
    (hu : Accurate k g u bl pr) :
    (packetZ D (entry u bl pr) (k,a,b) : ℚ) = (H : ℚ)*orientationSum D (k,a,b) := by
  rw [packetZ,Int.cast_sum,orientationSum,mul_sum]
  exact sum_congr rfl fun _ hp => lifted_eq h ht hu hp

private theorem halve {z n : ℤ} {s : ℚ} (hz : 2*z ≤ n)
    (he : (n : ℚ) = (H : ℚ)*s) : (z : ℚ) ≤ (H5 : ℚ)*s := by
  have h : (2 : ℚ)*z ≤ n := by exact_mod_cast hz
  rw [he,H,Int.cast_mul,Int.cast_ofNat,mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℚ) < 2)).mp h

theorem hz_of_packet (h : Checked D) (ht : (k,a,b) ∈ reps D)
    (hu : Accurate k g u bl pr) {z : ℤ}
    (hz : 2*z ≤ packetZ D (entry u bl pr) (k,a,b)) :
    (z : ℚ) ≤ (H5 : ℚ)*orientationSum D (k,a,b) :=
  halve hz (packetZ_eq h ht hu)

#print axioms lifted_eq
#print axioms packetZ_eq
#print axioms hz_of_packet
end
end E128.L56Five.Z
