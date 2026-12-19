import L38FiveExact
import L38TopBuckets

/- The class owner of a five-root key depends on four missing bits.
   Group only after completing the mask. No invariance of an individual
   five-root score under exchange of the test pairs is assumed. -/
namespace E128.L46Odd
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 E128.L38Five
open E128.L38Top (bucket packed_buckets)
open E128.Eight (permN)
open Finset
noncomputable section
set_option maxHeartbeats 640000
set_option maxRecDepth 100000

abbrev Completion := Sig × Missing
def domain5 (R : Finset Sig) : Finset Completion :=
  (R ×ˢ (univ : Finset Missing)).filter fun p => Good p.1 p.2
def dest (p : Completion) := owner (rebuild p.1 p.2)
def term5 (z : Sig → ℤ) (p : Completion) := (weight p.1 : ℤ)*z p.1

attribute [local irreducible] R9 table fingerprint inverse9 raw valid9 rebuild permN
  owner bits weight weighted

theorem dest_mem {p : Completion} (hp : Good p.1 p.2) : dest p ∈ R9 := by
  let m := rebuild p.1 p.2
  have hm : valid9 m = true := hp.2.2
  obtain ⟨r,hr,τ,hτ,he⟩ := cov9 _ (mem_gen hm)
  let e : P := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have he' : permN 9 r e = m := he
  have hf : fingerprint m = fingerprint r := he' ▸ fingerprint_perm r e
  change owner m ∈ R9
  rw [owner,hf,E128.L36Top.lookup_ok hr]
  exact hr

theorem complete_sum (R : Finset Sig) (z : Sig → ℤ) (idx : ℕ → ℕ)
    (hu : ∀ r ∈ R9, ∀ q ∈ R9, idx r = idx q → r = q)
    {r : ℕ} (hr : r ∈ R9) :
    bucket (domain5 R) (term5 z) (fun p => idx (dest p)) (idx r) = weighted r R z := by
  rw [bucket,domain5,sum_filter,sum_product,weighted]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ b : Missing, if Good s b ∧ owner (rebuild s b) = r then
          (weight s : ℤ) * z s else 0 := by
      refine sum_congr rfl fun b _ => ?_
      by_cases h : Good s b
      · have ho : idx (dest (s,b)) = idx r ↔ owner (rebuild s b) = r :=
          ⟨hu _ (dest_mem (p:=(s,b)) h) r hr,congrArg idx⟩
        simp only [h,ite_true,ho,true_and,term5,mul_ite,mul_one,mul_zero]
      · simp only [h,ite_false,false_and]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,bits]

attribute [local irreducible] domain5 term5 dest

theorem packed_five {B H : ℤ} (hb : 0 < B) (hh : H+H ≤ B)
    {n : ℕ} (idx : ℕ → ℕ) (hi : ∀ r ∈ R9, idx r < n)
    (hu : ∀ r ∈ R9, ∀ q ∈ R9, idx r = idx q → r = q)
    (R : Finset Sig) (z : Sig → ℤ) (w : ℕ → ℤ)
    (ht : (∑ p ∈ domain5 R, |term5 z p|) < H)
    (hw : ∀ i < n, 0 ≤ w i + H ∧ w i + H < B)
    (he : (∑ p ∈ domain5 R, term5 z p * B^(idx (dest p))) = E128.L38Outer.code B n w) :
    ∀ r ∈ R9, weighted r R z = w (idx r) := by
  have hj : ∀ p ∈ domain5 R, idx (dest p) < n := by
    intro p hp
    unfold domain5 at hp
    exact hi _ (dest_mem (mem_filter.mp hp).2)
  intro r hr
  rw [← complete_sum R z idx hu hr]
  exact packed_buckets (domain5 R) (term5 z) hb hh (fun p => idx (dest p))
    hj w ht hw he (idx r) (hi r hr)

#print axioms dest_mem
#print axioms complete_sum
#print axioms packed_five
end
end E128.L46Odd
