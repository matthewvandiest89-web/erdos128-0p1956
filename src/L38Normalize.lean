import L38FiveWeighted
/-! Normalize both scores by the mass of canonical five-roots.
    No automorphism order of a nine-vertex graph is supplied. -/
namespace E128.L38Five
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 Finset
open E128.Eight (permN)
open E128.L33Top (autCount)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def fee (k : ℕ) : ℤ :=
  if k = 0 then 1 else
  if k = 1 then 10 else
  if k = 3 then 30 else
  if k = 11 then 20 else
  if k = 12 then 15 else
  if k = 13 then 60 else
  if k = 30 then 15 else
  if k = 75 then 5 else
  if k = 76 then 30 else
  if k = 77 then 60 else
  if k = 86 then 60 else
  if k = 94 then 60 else
  if k = 222 then 10 else
  if k = 236 then 12 else 0

def feeAt (r : ℕ) (σ : P) := fee (key (permN 9 r σ)).1

abbrev P5 := Equiv.Perm (Fin 5)
def Balanced (r : ℕ) (lift5 : P5 → P) : Prop :=
  ∀ σ : P, ∑ τ : P5, feeAt r (σ * lift5 τ) = 120

attribute [local irreducible] R9 table autCount permN free9 fee fiveDomain active bits

theorem mass_all {r : ℕ} {lift5 : P5 → P} (bal : Balanced r lift5) :
    ∑ σ : P, feeAt r σ = 362880 := by
  have n : Fintype.card P = 362880 := by rw [Fintype.card_perm,Fintype.card_fin]; decide
  have m : Fintype.card P5 = 120 := by rw [Fintype.card_perm,Fintype.card_fin]; decide
  have e : ∑ σ : P, ∑ τ : P5, feeAt r (σ * lift5 τ) = ∑ σ : P, (120 : ℤ) :=
    sum_congr rfl fun σ _ => bal σ
  have h (τ : P5) : ∑ σ : P, feeAt r (σ * lift5 τ) = ∑ σ : P, feeAt r σ :=
    Equiv.sum_comp (Equiv.mulRight (lift5 τ)) (feeAt r)
  rw [sum_comm] at e
  simp only [h,sum_const,card_univ,nsmul_eq_mul,n,m] at e
  omega

theorem mass_domain (r : ℕ) :
    ∑ σ : P, feeAt r σ = 4 * ∑ σ ∈ fiveDomain, feeAt r σ := by
  have a (σ : P) : feeAt r (σ * Equiv.swap 5 6) = feeAt r σ := by
    unfold feeAt key
    rw [flipA_perm]
    rfl
  have b (σ : P) : feeAt r (σ * Equiv.swap 7 8) = feeAt r σ := by
    unfold feeAt key
    rw [flipB_perm]
    rfl
  have he : ∑ σ : P, (feeAt r σ : ℚ) = 4 * ∑ σ ∈ fiveDomain, (feeAt r σ : ℚ) := by
    rw [sum_six,mul_sum]
    unfold six
    rw [fiveDomain]
    refine sum_congr rfl fun σ _ => ?_
    simp only [a,b]
    ring
  exact_mod_cast he

theorem normalized_total {r : ℕ} {K : ℕ → Finset Sig} (C : Routing K)
    (hr : r ∈ R9) (ht : free9 r = true) (hn : permN 9 r (fun i => i) = r)
    (bal : ∑ σ : P, feeAt r σ = 362880)
    (support : ∀ k, fee k ≠ 0 → active k = true) :
    (autCount r : ℤ) * weighted r (K r) (fun s => fee s.1) = 362880 := by
  rw [← quad_score C hr ht hn]
  rw [hist _ _ _ _ _ (fun _ _ => rfl),← bal,mass_domain]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  unfold feeAt
  split
  · rfl
  · rename_i h
    exact Eq.symm (by
      by_contra hf
      exact h (covered C hr ht hn hσ (support _ hf)))

#print axioms mass_all
#print axioms mass_domain
#print axioms normalized_total
end
end E128.L38Five
