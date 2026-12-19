import L38FiveWeighted

/-! A transport witness on the four missing bits preserves the number
of completions in every row. Only the incidence factors are invariant.
The signed floors of all distinct keys in the class are summed. -/
namespace E128.L38Five
open E128.L28 E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 100000

attribute [local irreducible] table R9 fingerprint inverse9 rebuild raw active
  permN valid9 free9 fiveDomain owner candidates bits

def Moves (s t : Sig) (τ : P) : Prop :=
  ∀ b : Missing, raw (action τ (rebuild s b)) = t

def Related (s t : Sig) : Prop :=
  weight s = weight t ∧ ∃ τ : P, Moves s t τ ∧ Moves t s τ⁻¹

variable {s t : Sig} {r : ℕ} {τ : P}

theorem trans_action (m : ℕ) (σ τ : P) :
    action (σ * τ) m = action τ (action σ m) := permN_mul m σ τ

theorem transport (h : Moves s t τ) {m : ℕ} (hm : m ∈ completions r s) :
    action τ m ∈ completions r t := by
  have he := h (missing m)
  rw [from_completion hm] at he
  refine mem_filter.mpr ⟨?_,he⟩
  obtain ⟨σ,_,hσ⟩ := mem_image.mp (mem_filter.mp hm).1
  exact mem_image.mpr ⟨σ*τ,mem_univ _,(trans_action r σ τ).trans (congrArg (action τ) hσ)⟩

theorem undo (τ : P) {m : ℕ} (hm : m ∈ completions r s) :
    action τ⁻¹ (action τ m) = m := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
  rw [← trans_action (action σ r) τ τ⁻¹,← trans_action,mul_inv_cancel,mul_one]

theorem same_bits (hr : r ∈ R9) (ht : free9 r = true) (h : Related s t) :
    (bits r s).card = (bits r t).card := by
  obtain ⟨_,τ,hu,hv⟩ := h
  have he : (∑ _m ∈ completions r s, (1:ℕ)) = ∑ _m ∈ completions r t, (1:ℕ) := by
    refine sum_nbij' (action τ) (action τ⁻¹) ?_ ?_ ?_ ?_ ?_
    · exact fun _ hm => transport hu hm
    · exact fun _ hm => transport hv hm
    · exact fun _ hm => undo τ hm
    · intro m hm
      simpa only [inv_inv] using undo τ⁻¹ hm
    · intro m _; rfl
  rw [count_bits hr ht,count_bits hr ht,← five_completions separated hr ht,
    ← five_completions separated hr ht]
  simpa using he

theorem grouped (hr : r ∈ R9) (ht : free9 r = true)
    (S R : Finset Sig) (rep : Sig → Sig) (lo subtotal : Sig → ℤ)
    (hrep : ∀ s ∈ S, rep s ∈ R) (hrel : ∀ s ∈ S, Related s (rep s))
    (hsub : ∀ t ∈ R, subtotal t = ∑ s ∈ S, if rep s = t then lo s else 0) :
    weighted r S lo =
      ∑ t ∈ R, ((bits r t).card : ℤ) * (weight t : ℤ) * subtotal t := by
  let factor := fun s : Sig => ((bits r s).card : ℤ) * (weight s : ℤ)
  calc
    _ = ∑ s ∈ S, factor (rep s) * lo s := by
      unfold weighted
      refine sum_congr rfl fun s hs => ?_
      have h := hrel s hs
      rw [same_bits hr ht h,h.1]
    _ = ∑ s ∈ S, ∑ t ∈ R, factor t * (if rep s = t then lo s else 0) := by
      refine sum_congr rfl fun s hs => ?_
      simp only [mul_ite,mul_zero]
      rw [sum_ite_eq,ite_eq_left (hrep s hs)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [hsub t ht,mul_sum]

#print axioms transport
#print axioms same_bits
#print axioms grouped
end
end E128.L38Five
