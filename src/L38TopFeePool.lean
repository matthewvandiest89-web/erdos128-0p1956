import L38Normalize
import L38FiveCover

/-! The sum defining the mass needs only roots of nonzero fee. Its
    support is independent of the product and Gram tables. The ordinary
    five-root score still uses its original routing. -/
namespace E128.L38Five
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 Finset
open E128.Eight (permN)
open E128.L33Top (autCount)
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 100000

def feeRoots : Finset ℕ := (Finset.range 1024).filter fun k => fee k ≠ 0
def feePool : Finset Sig := feeRoots.biUnion fun k => (extensions k).toFinset
def feeKeys (r : ℕ) := feePool.filter fun s => sorted s = s ∧ 0 < (bits r s).card
def feeMass (r : ℕ) := weighted r (feeKeys r) (fun s => fee s.1)

attribute [local irreducible] table R9 fingerprint inverse9 rebuild raw active E128.L33Five.val
  permN valid9 free9 fiveDomain autCount owner candidates bits feeRoots feePool feeKeys feeMass
  extensions fee weighted

theorem fee_contains {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r)
    {σ : P} (hσ : σ ∈ fiveDomain) (hf : fee (key (permN 9 r σ)).1 ≠ 0) :
    key (permN 9 r σ) ∈ feeKeys r := by
  let s := key (permN 9 r σ)
  have hs : sorted s = s := sorted_key _
  have hp : 0 < hit fiveDomain (fun τ : P => key (permN 9 r τ)) s := by
    unfold hit
    exact card_pos.mpr ⟨σ,mem_filter.mpr ⟨hσ,rfl⟩⟩
  have hne : (bits r s).card ≠ 0 := by
    intro hz
    have e := hit_order hr ht hn hs
    rw [hz,zero_mul,mul_zero] at e
    exact (Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 4) hp)) e
  have hpos := Nat.pos_of_ne_zero hne
  unfold feeKeys
  refine mem_filter.mpr ⟨?_,hs,hpos⟩
  have hk : s.1 ∈ feeRoots := by
    unfold feeRoots
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hf⟩
    unfold s key sorted raw
    exact Nat.mod_lt _ (by decide : 0 < 1024)
  unfold feePool
  refine mem_biUnion.mpr ⟨s.1,hk,List.mem_toFinset.mpr ?_⟩
  obtain ⟨b,hb⟩ := card_pos.mp hpos
  unfold bits at hb
  obtain ⟨_,hg,_⟩ := mem_filter.mp hb
  have hv := hg.2.2
  rw [valid9,Bool.and_eq_true] at hv
  have he := hg.2.1
  have hc : sorted (raw (rebuild s b)) = raw (rebuild s b) := by rw [he]; exact hs
  have hu := raw_ext hv.1 hc
  rw [he] at hu
  exact hu

theorem fee_quad {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r) :
    4 * E128.L33.score (feeKeys r) (hit fiveDomain (fun σ : P => key (permN 9 r σ)))
        (fun s => fee s.1) = (autCount r : ℤ) * feeMass r := by
  unfold E128.L33.score feeMass weighted
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  unfold feeKeys at hs
  have hi : (4 : ℤ) * ↑(hit fiveDomain (fun σ : P => key (permN 9 r σ)) s) =
      (autCount r : ℤ) * (↑(bits r s).card * (weight s : ℤ)) := by
    exact_mod_cast hit_order hr ht hn (mem_filter.mp hs).2.1
  rw [← mul_assoc,hi,mul_assoc]

theorem normalized_fee {r : ℕ} (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r)
    (bal : ∑ σ : P, feeAt r σ = 362880) :
    (autCount r : ℤ) * feeMass r = 362880 := by
  rw [← fee_quad hr ht hn]
  rw [hist _ _ _ _ _ (fun _ _ => rfl),← bal,mass_domain]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  unfold feeAt
  split
  · rfl
  · rename_i h
    exact Eq.symm (by
      by_contra hf
      exact h (fee_contains hr ht hn hσ hf))

#print axioms fee_contains
#print axioms fee_quad
#print axioms normalized_fee
end
end E128.L38Five
