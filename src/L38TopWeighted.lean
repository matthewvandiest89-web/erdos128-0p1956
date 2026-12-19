import L36TopRoute

/-! Cancel the equal-cell factor before scoring. A row only needs its
    automorphism order and a signed sum with coefficients one and two.
    No stored incidence counts are needed. -/
namespace E128.L38Top
open E128.L29 E128.L30 E128.L33 E128.L33Top E128.L35 E128.L36Top Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

def weight (s : Sig) : ℕ := if s.2.1 = s.2.2.1 then 1 else 2

def weighted (keys : Finset Sig) (lo : Sig → ℤ) : ℤ :=
  ∑ s ∈ keys, (weight s : ℤ) * lo s

attribute [local irreducible] table R9 fingerprint inverse9 signature rebuild raw active value
  permN valid9 free9 topDomain autCount owner

variable {K : ℕ → Finset Sig} {r : ℕ}

theorem hit_order (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r)
    {s : Sig} (hs : s ∈ K r) :
    hit topDomain (signature r) s * mult s = autCount r := by
  obtain ⟨hg,ho⟩ := C.stored r s hs
  have hf := (owner_eq hg).2
  rw [ho] at hf
  have hc := top_count separated hr ht hn s hg.1
  rw [ite_eq_left (And.intro hg.2.1 (And.intro hg.2.2 hf))] at hc
  unfold hit topDomain
  unfold domain at hc
  exact hc

theorem double_score (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r) (lo : Sig → ℤ) :
    2 * E128.L33.score (K r) (hit topDomain (signature r)) lo =
    (autCount r : ℤ) * weighted (K r) lo := by
  unfold E128.L33.score weighted
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hw : mult s * weight s = 2 := by
    unfold mult weight
    split <;> decide
  have he : 2 * hit topDomain (signature r) s = autCount r * weight s := by
    rw [← hit_order C hr ht hn hs,mul_assoc,hw,mul_comm]
  have hi : (2 : ℤ) * ↑(hit topDomain (signature r) s) =
      (autCount r : ℤ) * ↑(weight s) := by exact_mod_cast he
  rw [← mul_assoc,hi,mul_assoc]

def weightedCert (C : Routing K) (x : Row) (hr : x.mask ∈ R9)
    (ht : free9 x.mask = true) (hn : permN 9 x.mask (fun i => i) = x.mask)
    (a : ℕ) (ha : autCount x.mask = a)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ s ∈ K x.mask, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (hb : x.a * 362880 * (den : ℤ) ≤ 50000000 * (a : ℤ) * weighted (K x.mask) lo) :
    TopCert x := by
  refine certificate C x hr ht hn (hit topDomain (signature x.mask)) lo den hp
    (fun s hs => hit_order C hr ht hn hs) hl ?_
  refine hb.trans (le_of_eq ?_)
  rw [mul_assoc,← ha,← double_score C hr ht hn,← mul_assoc] <;> norm_num

#print axioms hit_order
#print axioms double_score
#print axioms weightedCert
end
end E128.L38Top
