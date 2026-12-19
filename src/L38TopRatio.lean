import L38TopWeighted

/-! The orbit size N replaces any explicit stabilizer calculation.
    The local sum and its target are signed, so only the nonnegative
    automorphism factor is multiplied into the inequality. -/
namespace E128.L38Top
open E128.L29 E128.L30 E128.L33 E128.L33Top E128.L35 E128.L36Top Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

theorem ratio_score {a z : ℤ} {N : ℤ} {den A : ℕ} (hA : (A : ℤ) * N = 362880)
    (h : a * N * (den : ℤ) ≤ 50000000 * z) :
    a * 362880 * (den : ℤ) ≤ 50000000 * (A : ℤ) * z := by
  calc
    a * 362880 * (den : ℤ) = (A : ℤ) * (a * N * (den : ℤ)) := by
      rw [← hA]
      ring
    _ ≤ (A : ℤ) * (50000000 * z) := mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg A)
    _ = _ := by ring

attribute [local irreducible] table R9 fingerprint inverse9 signature rebuild raw active value
  permN valid9 free9 topDomain autCount owner weighted

def ratioCert {K : ℕ → Finset Sig} (C : Routing K) (x : Row) (hr : x.mask ∈ R9)
    (ht : free9 x.mask = true) (hn : permN 9 x.mask (fun i => i) = x.mask)
    (N : ℤ) (hm : (autCount x.mask : ℤ) * N = 362880)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ s ∈ K x.mask, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (hb : x.a * N * (den : ℤ) ≤ 50000000 * weighted (K x.mask) lo) :
    TopCert x :=
  weightedCert C x hr ht hn (autCount x.mask) rfl lo den hp hl (ratio_score hm hb)

theorem top_ratio {K : ℕ → Finset Sig} (C : Routing K) (x : Row) (hr : x.mask ∈ R9)
    (ht : free9 x.mask = true) (hn : permN 9 x.mask (fun i => i) = x.mask)
    (N : ℤ) (hm : (autCount x.mask : ℤ) * N = 362880)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ s ∈ K x.mask, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (hb : x.a * N * (den : ℤ) ≤ 50000000 * weighted (K x.mask) lo) :
    TopBound x :=
  fromTop (ratioCert C x hr ht hn N hm lo den hp hl hb)

#print axioms ratio_score
#print axioms ratioCert
#print axioms top_ratio
end
end E128.L38Top
