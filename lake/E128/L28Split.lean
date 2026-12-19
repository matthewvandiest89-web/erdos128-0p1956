import E128.L28Mask

/-!
# Phase 28: splitting `S_{k+j}` by the images of the last `j` labels; vertex deletion

`liftP j α : Perm (Fin (k + j))` is `α ∈ S_k` on the first `k` labels and the identity on the last
`j`. For any choice `τ t` of a permutation sending the last `j` labels to a given embedding
`t : Fin j ↪ Fin (k+j)`:

* `sum_perm_split`: `Σ_{σ ∈ S_{k+j}} Ψ(σ) = Σ_{t : Fin j ↪ Fin (k+j)} Σ_{α ∈ S_k} Ψ(τ t · liftP α)`
  (every permutation is uniquely `τ t · liftP α`);
* `sum_perm_last` (`j = 1`, deleted vertex `z`) and `sum_perm_pair` (`j = 2`, ordered test pair
  `(u, v)`, `u ≠ v`);
* masks: `permN_liftP_mod` (the first `k` labels of `(τ t · liftP α)·m` are `α·` those of
  `(τ t)·m`), `adjC_liftP_lo_hi`, `adjC_liftP_hi` (cells are permuted by `α`, the test edges are
  unchanged);
* **vertex deletion** `del_decomp`: for the lifted part `Φ(m mod 2^cC k)` (the graph on the first `k`
  labels), `Σ_{σ ∈ S_{k+1}} Φ((σ·m)|_k) = Σ_z Σ_{α ∈ S_k} Φ(α·(m − z))`, where
  `m − z = ((τ z)·m)|_k` is `m` with label `z` moved to the end and deleted;
* **test pairs** `pair_decomp`: `Σ_{σ ∈ S_{k+2}} Ψ(σ·m) = Σ_{u ≠ v} Σ_{α ∈ S_k} Ψ(liftP α · ((τ u v)·m))`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L28

open E128.Seven (cC maskC adjC adjC_comm)
open E128.Eight (permN)
open Equiv

/-! ## Lifting a permutation of the first `k` labels -/

/-- `α` on the first `k` labels, the identity on the last `j`. -/
def liftP {k : ℕ} (j : ℕ) (α : Perm (Fin k)) : Perm (Fin (k + j)) where
  toFun i := if h : i.val < k then Fin.castAdd j (α ⟨i.val, h⟩) else i
  invFun i := if h : i.val < k then Fin.castAdd j (α.symm ⟨i.val, h⟩) else i
  left_inv i := by
    by_cases h : i.val < k
    · have h2 : (Fin.castAdd j (α ⟨i.val, h⟩)).val < k := (α _).isLt
      simp only [dif_pos h, dif_pos h2]
      apply Fin.ext
      simp
    · simp only [dif_neg h]
  right_inv i := by
    by_cases h : i.val < k
    · have h2 : (Fin.castAdd j (α.symm ⟨i.val, h⟩)).val < k := (α.symm _).isLt
      simp only [dif_pos h, dif_pos h2]
      apply Fin.ext
      simp
    · simp only [dif_neg h]

theorem liftP_castAdd {k j : ℕ} (α : Perm (Fin k)) (a : Fin k) :
    liftP j α (Fin.castAdd j a) = Fin.castAdd j (α a) := by
  simp [liftP]

theorem liftP_natAdd {k j : ℕ} (α : Perm (Fin k)) (b : Fin j) :
    liftP j α (Fin.natAdd k b) = Fin.natAdd k b := by
  simp [liftP]

theorem liftP_castLE {k j : ℕ} (α : Perm (Fin k)) (a : Fin k) :
    liftP j α (Fin.castLE (Nat.le_add_right k j) a) = Fin.castLE (Nat.le_add_right k j) (α a) :=
  liftP_castAdd α a

theorem liftP_inj {k j : ℕ} {α β : Perm (Fin k)} (h : liftP j α = liftP j β) : α = β := by
  ext a
  have := congrArg (fun ρ : Perm (Fin (k + j)) => (ρ (Fin.castAdd j a)).val) h
  simpa [liftP_castAdd] using this

theorem natAdd_inj (k j : ℕ) : Function.Injective (Fin.natAdd k : Fin j → Fin (k + j)) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [Fin.coe_natAdd] at this
  omega

/-- A permutation fixing the last `j` labels is a lift. -/
theorem exists_liftP {k j : ℕ} (ρ : Perm (Fin (k + j)))
    (hρ : ∀ b : Fin j, ρ (Fin.natAdd k b) = Fin.natAdd k b) : ∃ α : Perm (Fin k), liftP j α = ρ := by
  have hlt : ∀ a : Fin k, (ρ (Fin.castAdd j a)).val < k := by
    intro a
    by_contra hc
    push_neg at hc
    have hb : (ρ (Fin.castAdd j a)).val - k < j := by have := (ρ (Fin.castAdd j a)).isLt; omega
    have e1 : ρ (Fin.castAdd j a) = Fin.natAdd k ⟨_, hb⟩ :=
      Fin.ext (by simp only [Fin.coe_natAdd]; omega)
    rw [← hρ ⟨_, hb⟩] at e1
    have := congrArg Fin.val (ρ.injective e1)
    simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
    have := a.isLt
    omega
  let f : Fin k → Fin k := fun a => ⟨(ρ (Fin.castAdd j a)).val, hlt a⟩
  have hf : Function.Injective f := by
    intro a b hab
    have : ρ (Fin.castAdd j a) = ρ (Fin.castAdd j b) :=
      Fin.ext (by have h := congrArg Fin.val hab; exact h)
    exact Fin.castAdd_injective k j (ρ.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  ext i
  by_cases h : i.val < k
  · have hi : i = Fin.castAdd j ⟨i.val, h⟩ := Fin.ext rfl
    rw [hi, liftP_castAdd]
    rfl
  · have hb : i.val - k < j := by have := i.isLt; omega
    have hi : i = Fin.natAdd k ⟨i.val - k, hb⟩ := Fin.ext (by simp only [Fin.coe_natAdd]; omega)
    rw [hi, liftP_natAdd, hρ]

/-! ## The splitting -/

/-- **`S_{k+j}` split by the images of the last `j` labels.** -/
theorem sum_perm_split {k j : ℕ} (τ : (Fin j ↪ Fin (k + j)) → Perm (Fin (k + j)))
    (hτ : ∀ t b, τ t (Fin.natAdd k b) = t b) {M : Type*} [AddCommMonoid M]
    (Ψ : Perm (Fin (k + j)) → M) :
    ∑ σ, Ψ σ = ∑ t : Fin j ↪ Fin (k + j), ∑ α : Perm (Fin k), Ψ (τ t * liftP j α) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective
    (fun p : (Fin j ↪ Fin (k + j)) × Perm (Fin k) => τ p.1 * liftP j p.2) ⟨?_, ?_⟩
    (fun p : (Fin j ↪ Fin (k + j)) × Perm (Fin k) => Ψ (τ p.1 * liftP j p.2)) Ψ (fun _ => rfl)
  · rintro ⟨t, α⟩ ⟨t', α'⟩ h
    simp only at h
    have ht : t = t' := by
      refine Function.Embedding.ext fun b => ?_
      have := congrArg (fun ρ : Perm (Fin (k + j)) => ρ (Fin.natAdd k b)) h
      simpa [Perm.mul_apply, liftP_natAdd, hτ] using this
    subst ht
    have := liftP_inj (mul_left_cancel h)
    subst this
    rfl
  · intro σ
    let t : Fin j ↪ Fin (k + j) := ⟨fun b => σ (Fin.natAdd k b), σ.injective.comp (natAdd_inj k j)⟩
    obtain ⟨α, hα⟩ := exists_liftP ((τ t)⁻¹ * σ) (fun b => by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hτ]; try rfl)
    exact ⟨(t, α), by simp only [hα, mul_inv_cancel_left]⟩

/-- One deleted label (`j = 1`): `τ z` sends the last label `k` to `z`. -/
theorem sum_perm_last {k : ℕ} (τ : Fin (k + 1) → Perm (Fin (k + 1)))
    (hτ : ∀ z, τ z (Fin.last k) = z) {M : Type*} [AddCommMonoid M] (Ψ : Perm (Fin (k + 1)) → M) :
    ∑ σ, Ψ σ = ∑ z : Fin (k + 1), ∑ α : Perm (Fin k), Ψ (τ z * liftP 1 α) := by
  let e1 : Fin (k + 1) → (Fin 1 ↪ Fin (k + 1)) :=
    fun z => ⟨fun _ => z, fun a b _ => Subsingleton.elim a b⟩
  have hl : ∀ b : Fin 1, (Fin.natAdd k b : Fin (k + 1)) = Fin.last k := fun b => by
    apply Fin.ext; simp [Subsingleton.elim b 0]
  rw [sum_perm_split (fun t => τ (t 0)) (fun t b => by rw [hl, hτ, Subsingleton.elim b 0])]
  symm
  refine Fintype.sum_bijective e1 ⟨fun a b h => ?_, fun t => ⟨t 0, ?_⟩⟩
    (fun z => ∑ α : Perm (Fin k), Ψ (τ z * liftP 1 α))
    (fun t => ∑ α : Perm (Fin k), Ψ (τ (t 0) * liftP 1 α)) (fun z => rfl)
  · exact congrArg (fun t : Fin 1 ↪ Fin (k + 1) => t 0) h
  · refine Function.Embedding.ext fun b => ?_
    show t 0 = t b
    rw [Subsingleton.elim b 0]

/-- The embedding `0 ↦ u, 1 ↦ v` of an ordered pair `u ≠ v`. -/
def emb2 {X : Type*} (p : {p : X × X // p.1 ≠ p.2}) : Fin 2 ↪ X :=
  ⟨fun b => if b.val = 0 then p.1.1 else p.1.2, by
    intro a b h
    have hp := p.2
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- An ordered test pair (`j = 2`): `τ p` sends labels `k, k+1` to `u, v`. -/
theorem sum_perm_pair {k : ℕ} (τ : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2} → Perm (Fin (k + 2)))
    (hτ0 : ∀ p, τ p (Fin.natAdd k 0) = p.1.1) (hτ1 : ∀ p, τ p (Fin.natAdd k 1) = p.1.2)
    {M : Type*} [AddCommMonoid M] (Ψ : Perm (Fin (k + 2)) → M) :
    ∑ σ, Ψ σ = ∑ p : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2},
      ∑ α : Perm (Fin k), Ψ (τ p * liftP 2 α) := by
  have hne : ∀ t : Fin 2 ↪ Fin (k + 2), t 0 ≠ t 1 := fun t h => by
    have := t.injective h; exact absurd this (by decide)
  let back : (Fin 2 ↪ Fin (k + 2)) → {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2} :=
    fun t => ⟨(t 0, t 1), hne t⟩
  have hb : ∀ t, emb2 (back t) = t := by
    intro t; ext b; fin_cases b <;> rfl
  rw [sum_perm_split (fun t => τ (back t)) (fun t b => by
    fin_cases b
    · exact hτ0 (back t)
    · exact hτ1 (back t))]
  symm
  refine Fintype.sum_bijective emb2 ⟨fun p q h => ?_, fun t => ⟨back t, hb t⟩⟩
    (fun p => ∑ α : Perm (Fin k), Ψ (τ p * liftP 2 α))
    (fun t => ∑ α : Perm (Fin k), Ψ (τ (back t) * liftP 2 α)) (fun p => ?_)
  · have h0 := congrArg (fun t : Fin 2 ↪ Fin (k + 2) => t 0) h
    have h1 := congrArg (fun t : Fin 2 ↪ Fin (k + 2) => t 1) h
    simp [emb2] at h0 h1
    exact Subtype.ext (Prod.ext h0 h1)
  · have hbe : back (emb2 p) = p := Subtype.ext rfl
    simp only [hbe]

/-- The images of the last `j` labels under `σ`, as an embedding. -/
def embLast {k j : ℕ} (σ : Perm (Fin (k + j))) : Fin j ↪ Fin (k + j) :=
  ⟨fun b => σ (Fin.natAdd k b), σ.injective.comp (natAdd_inj k j)⟩

/-- **Each embedding of the last `j` labels is hit `k!` times** (interface L5, first part). -/
theorem sum_perm_emb_last {k j : ℕ} (τ : (Fin j ↪ Fin (k + j)) → Perm (Fin (k + j)))
    (hτ : ∀ t b, τ t (Fin.natAdd k b) = t b) {M : Type*} [AddCommMonoid M]
    (f : (Fin j ↪ Fin (k + j)) → M) :
    ∑ σ, f (embLast σ) = k.factorial • ∑ t : Fin j ↪ Fin (k + j), f t := by
  rw [sum_perm_split τ hτ, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  have h : ∀ α : Perm (Fin k), embLast (τ t * liftP j α) = t := by
    intro α; refine Function.Embedding.ext fun b => ?_
    simp [embLast, Perm.mul_apply, liftP_natAdd, hτ]
  simp only [h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ## Masks under the split -/

/-- The first `k` labels of `(liftP α)·M` are `α·` those of `M`. -/
theorem permN_liftP_mod {k j : ℕ} (M : ℕ) (α : Perm (Fin k)) :
    permN (k + j) M ⇑(liftP j α) % 2 ^ cC k = permN k (M % 2 ^ cC k) ⇑α :=
  permN_mod (Nat.le_add_right k j) M _ _ (liftP_castLE α)

/-- Cells: adjacency between a root label `a` and a test label `k + b` is permuted by `α`. -/
theorem adjC_liftP_lo_hi {k j : ℕ} (M : ℕ) (α : Perm (Fin k)) (a : Fin k) (b : Fin j) :
    adjC (permN (k + j) M ⇑(liftP j α)) (Fin.castAdd j a) (Fin.natAdd k b) =
      adjC M (Fin.castAdd j (α a)) (Fin.natAdd k b) := by
  have hne : Fin.castAdd j a ≠ Fin.natAdd k b := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
    have := a.isLt; omega
  rw [adjC_permN M _ hne, liftP_castAdd, liftP_natAdd]

/-- Test edges are unchanged. -/
theorem adjC_liftP_hi {k j : ℕ} (M : ℕ) (α : Perm (Fin k)) (b b' : Fin j) (hbb : b ≠ b') :
    adjC (permN (k + j) M ⇑(liftP j α)) (Fin.natAdd k b) (Fin.natAdd k b') =
      adjC M (Fin.natAdd k b) (Fin.natAdd k b') := by
  rw [adjC_permN M _ ((natAdd_inj k j).ne hbb), liftP_natAdd, liftP_natAdd]

/-- **Vertex deletion.** The lifted part `Φ(m mod 2^cC k)` symmetrised over `S_{k+1}` is the sum
over the deleted label `z` of the `S_k`-orbit sums of `m − z = ((τ z)·m) mod 2^cC k`. -/
theorem del_decomp {k : ℕ} (τ : Fin (k + 1) → Perm (Fin (k + 1))) (hτ : ∀ z, τ z (Fin.last k) = z)
    (m : ℕ) (Φ : ℕ → ℝ) :
    ∑ σ : Perm (Fin (k + 1)), Φ (permN (k + 1) m σ % 2 ^ cC k) =
      ∑ z : Fin (k + 1), ∑ α : Perm (Fin k),
        Φ (permN k (permN (k + 1) m (τ z) % 2 ^ cC k) α) := by
  rw [sum_perm_last τ hτ]
  refine sum_congr rfl fun z _ => sum_congr rfl fun α _ => ?_
  rw [Perm.coe_mul, ← permN_permN_all m (τ z) (liftP 1 α) (liftP 1 α).injective,
    permN_liftP_mod]

/-- **Ordered test pairs.** -/
theorem pair_decomp {k : ℕ} (τ : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2} → Perm (Fin (k + 2)))
    (hτ0 : ∀ p, τ p (Fin.natAdd k 0) = p.1.1) (hτ1 : ∀ p, τ p (Fin.natAdd k 1) = p.1.2)
    (m : ℕ) (Ψ : ℕ → ℝ) :
    ∑ σ : Perm (Fin (k + 2)), Ψ (permN (k + 2) m σ) =
      ∑ p : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}, ∑ α : Perm (Fin k),
        Ψ (permN (k + 2) (permN (k + 2) m (τ p)) (liftP 2 α)) := by
  rw [sum_perm_pair τ hτ0 hτ1]
  refine sum_congr rfl fun p _ => sum_congr rfl fun α _ => ?_
  rw [Perm.coe_mul, ← permN_permN_all m (τ p) (liftP 2 α) (liftP 2 α).injective]

/-! ## Explicit choices of `τ` (transpositions) -/

/-- `τ z = (z  k)`, the transposition sending the last label to `z`. -/
def tauLast {k : ℕ} (z : Fin (k + 1)) : Perm (Fin (k + 1)) := Equiv.swap z (Fin.last k)

theorem tauLast_last {k : ℕ} (z : Fin (k + 1)) : tauLast z (Fin.last k) = z :=
  Equiv.swap_apply_right z (Fin.last k)

/-- `τ (u, v) = (k  u)(k+1  w)` with `w = (k  u) v`: sends `k ↦ u`, `k+1 ↦ v`. -/
def tauPair {k : ℕ} (p : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}) : Perm (Fin (k + 2)) :=
  Equiv.swap (Fin.natAdd k 0) p.1.1 *
    Equiv.swap (Fin.natAdd k 1) (Equiv.swap (Fin.natAdd k (0 : Fin 2)) p.1.1 p.1.2)

theorem natAdd01_ne (k : ℕ) : (Fin.natAdd k (0 : Fin 2) : Fin (k + 2)) ≠ Fin.natAdd k 1 :=
  (natAdd_inj k 2).ne (by decide)

theorem tauPair_0 {k : ℕ} (p : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}) :
    tauPair p (Fin.natAdd k 0) = p.1.1 := by
  have hw : Equiv.swap (Fin.natAdd k (0 : Fin 2)) p.1.1 p.1.2 ≠ Fin.natAdd k 0 := by
    intro h
    have := congrArg (Equiv.swap (Fin.natAdd k (0 : Fin 2)) p.1.1) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact p.2 this.symm
  rw [tauPair, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (natAdd01_ne k) hw.symm,
    Equiv.swap_apply_left]

theorem tauPair_1 {k : ℕ} (p : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}) :
    tauPair p (Fin.natAdd k 1) = p.1.2 := by
  rw [tauPair, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- **Vertex deletion with transpositions** (no table of `τ` needed). -/
theorem del_decomp_swap {k : ℕ} (m : ℕ) (Φ : ℕ → ℝ) :
    ∑ σ : Perm (Fin (k + 1)), Φ (permN (k + 1) m σ % 2 ^ cC k) =
      ∑ z : Fin (k + 1), ∑ α : Perm (Fin k),
        Φ (permN k (permN (k + 1) m (tauLast z) % 2 ^ cC k) α) :=
  del_decomp tauLast tauLast_last m Φ

/-- **Ordered test pairs with transpositions** (no table of `τ` needed). -/
theorem pair_decomp_swap {k : ℕ} (m : ℕ) (Ψ : ℕ → ℝ) :
    ∑ σ : Perm (Fin (k + 2)), Ψ (permN (k + 2) m σ) =
      ∑ p : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}, ∑ α : Perm (Fin k),
        Ψ (permN (k + 2) (permN (k + 2) m (tauPair p)) (liftP 2 α)) :=
  pair_decomp tauPair tauPair_0 tauPair_1 m Ψ

end E128.L28
