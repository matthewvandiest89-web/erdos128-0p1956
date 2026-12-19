import L38FiveWeighted

/-! No nine-vertex automorphism count has to be supplied when the
normalizing mass identity is available. The comparison is signed. -/
namespace E128.L38Five
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 Finset
open E128.Eight (permN)
open E128.L33Top (autCount)
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

attribute [local irreducible] table R9 fingerprint inverse9 rebuild raw active E128.L33Five.val
  permN valid9 free9 fiveDomain autCount owner candidates bits weighted

theorem rescale {a : ℕ} {N c d factor S : ℤ}
    (hm : (a : ℤ) * N = 362880) (h : c * N * d ≤ factor * S) :
    c * 362880 * d ≤ factor * (a : ℤ) * S := by
  calc
    _ = (a : ℤ) * (c * N * d) := by rw [← hm]; ring
    _ ≤ (a : ℤ) * (factor * S) := mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg a)
    _ = _ := by ring

def massCert {K : ℕ → Finset Sig} (C : Routing K) (x : Row) (hr : x.mask ∈ R9)
    (ht : free9 x.mask = true) (hn : permN 9 x.mask (fun i => i) = x.mask)
    (N : ℤ) (hm : (autCount x.mask : ℤ) * N = 362880)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ s ∈ K x.mask, (lo s : ℚ) ≤ (den : ℚ) * val s)
    (hb : x.c * N * (den : ℤ) ≤ 25000000 * weighted x.mask (K x.mask) lo) :
    FiveCert x :=
  weightedCert C x hr ht hn (autCount x.mask) rfl lo den hp hl (rescale hm hb)

#print axioms rescale
#print axioms massCert
end
end E128.L38Five
