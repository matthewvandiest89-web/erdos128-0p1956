import E128.L28Mask

/-!
# Phase 28: orbit–stabiliser sums and automorphism cosets (interface L5, L6)

**Abstract part.** A finite group `Gp` acts on the right on a type `Γ` at a point `g`
(`act (σ * τ) g = act τ (act σ g)`, `act 1 g = g`). Then
* `fibre_card`: every fibre `{σ : σ·g = τ·g}` has the size of the stabiliser;
* `sum_fibre_coset`: the fibre over `τ·g` is the coset `Stab(g)·τ`, as a sum;
* `sum_orbit_stab`: `Σ_σ f(σ·g) = |Stab(g)| · Σ_{h ∈ orbit} f(h)`;
* `card_stab_mul_orbit`: `|Stab(g)| · |orbit| = |Gp|`.

**Relabelling of masks.** `Equiv.Perm (Fin n)` acts on masks by `σ·m = permN n m σ` (a right
action, `permN_mul`); `act 1 m = m` holds for normalised masks (`permN n m id = m`, the phase-6
condition `repsOK`). The kernel-friendly forms (orbit and stabiliser given as lists):
* `orbit_list_sum`: if a duplicate-free list `O` contains `m`, every element has a witness
  relabelling, and `O` is closed under all transpositions, then
  `|O| · Σ_{σ ∈ S_n} f(σ·m) = n! · Σ_{m' ∈ O} f(m')`;
* `fibre_list_sum`: if moreover a duplicate-free list `A` of automorphisms of `m` has
  `|A| · |O| = n!`, then the relabellings `σ` with `σ·m = τ₀·m` are exactly `a ∘ τ₀`, `a ∈ A`:
  `Σ_{σ : σ·m = τ₀·m} F(σ) = Σ_{a ∈ A} F(a ∘ τ₀)`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L28

open E128.Seven (cC maskC adjC)
open E128.Eight (permN)

/-! ## Abstract orbit–stabiliser sums -/

section Abstract

variable {Gp Γ : Type*} [Group Gp] [Fintype Gp] [DecidableEq Gp] [DecidableEq Γ]

/-- The stabiliser of `g`, as a finset. -/
def stabF (act : Gp → Γ → Γ) (g : Γ) : Finset Gp := univ.filter fun σ => act σ g = g

/-- The orbit of `g`, as a finset. -/
def orbF (act : Gp → Γ → Γ) (g : Γ) : Finset Γ := univ.image fun σ => act σ g

variable (act : Gp → Γ → Γ) (g : Γ) (h1 : act 1 g = g)
  (hmul : ∀ σ τ, act (σ * τ) g = act τ (act σ g))
include h1 hmul

theorem mem_fibre_iff (τ σ : Gp) : act σ g = act τ g ↔ σ * τ⁻¹ ∈ stabF act g := by
  simp only [stabF, mem_filter, mem_univ, true_and]
  constructor
  · intro h; rw [hmul, h, ← hmul, mul_inv_cancel, h1]
  · intro h; rw [← inv_mul_cancel_right σ τ, hmul, h]

/-- **The fibre over `τ·g` is the coset `Stab(g)·τ`.** -/
theorem sum_fibre_coset (τ : Gp) {M : Type*} [AddCommMonoid M] (F : Gp → M) :
    ∑ σ ∈ univ.filter (fun σ => act σ g = act τ g), F σ = ∑ a ∈ stabF act g, F (a * τ) := by
  symm
  refine sum_nbij' (fun a => a * τ) (fun σ => σ * τ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_fibre_iff act g h1 hmul τ, mul_inv_cancel_right]
    exact ha
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact (mem_fibre_iff act g h1 hmul τ σ).1 hσ
  · intro a _; simp
  · intro σ _; simp
  · intro a _; rfl

theorem fibre_card (τ : Gp) :
    (univ.filter fun σ => act σ g = act τ g).card = (stabF act g).card := by
  have := sum_fibre_coset act g h1 hmul τ (fun _ => (1 : ℕ))
  simpa using this

/-- **Orbit–stabiliser sum.** -/
theorem sum_orbit_stab {M : Type*} [AddCommMonoid M] (f : Γ → M) :
    ∑ σ, f (act σ g) = (stabF act g).card • ∑ h ∈ orbF act g, f h := by
  rw [Finset.sum_comp, orbF, smul_sum]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨τ, _, rfl⟩ := mem_image.1 hh
  rw [fibre_card act g h1 hmul τ]

theorem card_stab_mul_orbit : (stabF act g).card * (orbF act g).card = Fintype.card Gp := by
  have := sum_orbit_stab act g h1 hmul (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at this
  rw [← this, card_univ]

end Abstract

/-! ## Relabelling of masks as a right action -/

theorem permN_mul {n : ℕ} (m : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permN n m ⇑(σ * τ) = permN n (permN n m σ) τ := by
  rw [permN_permN_all m σ τ τ.injective, Equiv.Perm.coe_mul]

theorem permN_one {n m : ℕ} (hm : permN n m (fun i => i) = m) :
    permN n m ⇑(1 : Equiv.Perm (Fin n)) = m := hm

/-- The image of the relabellings of `m` is the list `O` (witnesses + closure under swaps). -/
theorem orbF_eq_list {n m : ℕ} (hm : permN n m (fun i => i) = m) (O : List ℕ)
    (hwit : ∀ m' ∈ O, ∃ σ : Fin n → Fin n, Function.Injective σ ∧ permN n m σ = m')
    (hmem : m ∈ O) (hcl : ∀ m' ∈ O, ∀ a b : Fin n, permN n m' ⇑(Equiv.swap a b) ∈ O) :
    orbF (fun (σ : Equiv.Perm (Fin n)) m => permN n m ⇑σ) m = O.toFinset := by
  ext m'
  simp only [orbF, mem_image, mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨σ, rfl⟩
    refine Equiv.Perm.swap_induction_on' (motive := fun σ => permN n m ⇑σ ∈ O) σ ?_ ?_
    · show permN n m ⇑(1 : Equiv.Perm (Fin n)) ∈ O
      rw [permN_one hm]; exact hmem
    · intro f x y _ ih
      show permN n m ⇑(f * Equiv.swap x y) ∈ O
      rw [permN_mul]; exact hcl _ ih x y
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := hwit m' h
    exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ), rfl⟩

/-- **Kernel-friendly orbit sum.** `|O| · Σ_{σ ∈ S_n} f(σ·m) = n! · Σ_{m' ∈ O} f(m')`. -/
theorem orbit_list_sum {n m : ℕ} (hm : permN n m (fun i => i) = m) (O : List ℕ) (hnd : O.Nodup)
    (hwit : ∀ m' ∈ O, ∃ σ : Fin n → Fin n, Function.Injective σ ∧ permN n m σ = m')
    (hmem : m ∈ O) (hcl : ∀ m' ∈ O, ∀ a b : Fin n, permN n m' ⇑(Equiv.swap a b) ∈ O)
    (f : ℕ → ℝ) :
    (O.length : ℝ) * ∑ σ : Equiv.Perm (Fin n), f (permN n m σ) =
      (n.factorial : ℝ) * (O.map f).sum := by
  have h1 : permN n m ⇑(1 : Equiv.Perm (Fin n)) = m := permN_one hm
  have hmul : ∀ σ τ : Equiv.Perm (Fin n), permN n m ⇑(σ * τ) = permN n (permN n m σ) τ :=
    fun σ τ => permN_mul m σ τ
  have hS := sum_orbit_stab (fun (σ : Equiv.Perm (Fin n)) m => permN n m ⇑σ) m h1 hmul f
  have hC := card_stab_mul_orbit (fun (σ : Equiv.Perm (Fin n)) m => permN n m ⇑σ) m h1 hmul
  rw [orbF_eq_list hm O hwit hmem hcl] at hS hC
  rw [List.toFinset_card_of_nodup hnd, Fintype.card_perm, Fintype.card_fin] at hC
  rw [hS, List.sum_toFinset f hnd, nsmul_eq_mul, ← hC]
  push_cast; ring

/-- **Kernel-friendly coset sum.** With a duplicate-free list `A` of automorphisms of `m` with
`|A| · |O| = n!`, the relabellings `σ` with `σ·m = τ₀·m` are exactly `a ∘ τ₀`, `a ∈ A`. -/
theorem fibre_list_sum {n m : ℕ} (hm : permN n m (fun i => i) = m) (O : List ℕ) (hnd : O.Nodup)
    (hwit : ∀ m' ∈ O, ∃ σ : Fin n → Fin n, Function.Injective σ ∧ permN n m σ = m')
    (hmem : m ∈ O) (hcl : ∀ m' ∈ O, ∀ a b : Fin n, permN n m' ⇑(Equiv.swap a b) ∈ O)
    (A : List (Fin n → Fin n)) (hA : ∀ a ∈ A, Function.Injective a ∧ permN n m a = m)
    (hAnd : A.Nodup) (hcard : A.length * O.length = n.factorial)
    (τ₀ : Fin n → Fin n) (hτ₀ : Function.Injective τ₀) (F : (Fin n → Fin n) → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => permN n m ⇑σ = permN n m τ₀), F ⇑σ =
      (A.map fun a => F (a ∘ τ₀)).sum := by
  set act := fun (σ : Equiv.Perm (Fin n)) m => permN n m ⇑σ
  have h1 : act 1 m = m := permN_one hm
  have hmul : ∀ σ τ : Equiv.Perm (Fin n), act (σ * τ) m = act τ (act σ m) :=
    fun σ τ => permN_mul m σ τ
  set e₀ : Equiv.Perm (Fin n) := Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.1 hτ₀)
  have he₀ : ⇑e₀ = τ₀ := rfl
  have hfib := sum_fibre_coset act m h1 hmul e₀ (fun σ => F ⇑σ)
  simp only [act, he₀] at hfib
  rw [hfib]
  -- the stabiliser is the image of `A`
  let toP : (Fin n → Fin n) → Equiv.Perm (Fin n) := fun a =>
    if h : Function.Injective a then Equiv.ofBijective a (Finite.injective_iff_bijective.1 h)
    else 1
  have htoP : ∀ a ∈ A, ⇑(toP a) = a := by
    intro a ha; simp only [toP, dif_pos (hA a ha).1]; rfl
  have hC := card_stab_mul_orbit act m h1 hmul
  rw [orbF_eq_list hm O hwit hmem hcl, List.toFinset_card_of_nodup hnd, Fintype.card_perm,
    Fintype.card_fin] at hC
  have hOpos : 0 < O.length := List.length_pos_of_mem hmem
  have hcardA : (stabF act m).card = A.length := by
    have := hC.trans hcard.symm
    exact Nat.eq_of_mul_eq_mul_right hOpos this
  have hinj : Set.InjOn toP (A.toFinset : Set (Fin n → Fin n)) := by
    intro a ha b hb hab
    rw [List.coe_toFinset, Set.mem_setOf_eq] at ha hb
    rw [← htoP a ha, ← htoP b hb, hab]
  have hsub : A.toFinset.image toP ⊆ stabF act m := by
    intro σ hσ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hσ
    rw [List.mem_toFinset] at ha
    simp only [stabF, mem_filter, mem_univ, true_and, act, htoP a ha]
    exact (hA a ha).2
  have himg : A.toFinset.image toP = stabF act m := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hAnd, hcardA]
  rw [← himg, sum_image hinj, ← List.sum_toFinset _ hAnd]
  refine sum_congr rfl fun a ha => ?_
  rw [List.mem_toFinset] at ha
  rw [Equiv.Perm.coe_mul, htoP a ha, he₀]

end E128.L28
