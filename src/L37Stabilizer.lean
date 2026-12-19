import L33TopFibre

/-! A stabilizer chain for the actual automorphism counts of L33.
Each factor only asks which images of one point remain attainable after
fixing an initial segment of the supplied order. -/
namespace E128.L37
open E128.L30 E128.L28 E128.Eight Finset
noncomputable section
set_option maxHeartbeats 320000

def Stab (G : Finset P) (p : Fin 9 → Fin 9) (i : ℕ) : Finset P :=
  G.filter fun (σ : P) => ∀ j : Fin 9, j.val < i → σ (p j) = p j

def images (G : Finset P) (p : Fin 9 → Fin 9) (i : Fin 9) : Finset (Fin 9) :=
  (Stab G p i.val).image fun (σ : P) => σ (p i)

def autSet (r : ℕ) : Finset P := stabF (fun (σ : P) m => permN 9 m σ) r

attribute [local irreducible] permN

variable {G : Finset P} {p : Fin 9 → Fin 9}

theorem mem_Stab {σ : P} {n : ℕ} :
    σ ∈ Stab G p n ↔ σ ∈ G ∧ ∀ j : Fin 9, j.val < n → σ (p j) = p j :=
  mem_filter

theorem mem_step {σ : P} {i : Fin 9} :
    σ ∈ Stab G p (i.val+1) ↔ σ ∈ Stab G p i.val ∧ σ (p i) = p i := by
  rw [mem_Stab,mem_Stab]
  constructor
  · rintro ⟨hg,h⟩
    exact ⟨⟨hg,fun j hj => h j (Nat.lt_succ_of_lt hj)⟩,h i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hg,h⟩,hi⟩
    refine ⟨hg,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|hl
    · exact (Fin.ext he : j = i).symm ▸ hi
    · exact h j hl

variable (mulG : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ ∈ G)
  (invG : ∀ σ ∈ G, σ⁻¹ ∈ G)

include mulG in
theorem stab_mul {n : ℕ} {σ τ : P} (hs : σ ∈ Stab G p n) (ht : τ ∈ Stab G p n) :
    σ * τ ∈ Stab G p n := by
  obtain ⟨s,hs⟩ := mem_Stab.mp hs
  obtain ⟨t,ht⟩ := mem_Stab.mp ht
  refine mem_Stab.mpr ⟨mulG _ s _ t,fun j hj => ?_⟩
  rw [Equiv.Perm.mul_apply,ht j hj,hs j hj]

include invG in
theorem stab_inv {n : ℕ} {σ : P} (hs : σ ∈ Stab G p n) :
    σ⁻¹ ∈ Stab G p n := by
  obtain ⟨s,h⟩ := mem_Stab.mp hs
  refine mem_Stab.mpr ⟨invG _ s,fun j hj => ?_⟩
  apply σ.injective
  change σ (σ.symm (p j)) = σ (p j)
  rw [Equiv.apply_symm_apply,h j hj]

include mulG invG in
theorem stab_fibre (i : Fin 9) {v : Fin 9} (hv : v ∈ images G p i) :
    ((Stab G p i.val).filter fun (σ : P) => σ (p i) = v).card =
      (Stab G p (i.val+1)).card := by
  obtain ⟨τ,hτ,rfl⟩ := mem_image.mp hv
  have eq : (∑ _σ ∈ Stab G p (i.val+1), (1:ℕ)) =
      ∑ _σ ∈ (Stab G p i.val).filter (fun (σ : P) => σ (p i) = τ (p i)), (1:ℕ) := by
    refine sum_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hs,hi⟩ := (mem_step (i:=i)).mp hσ
      refine mem_filter.mpr ⟨stab_mul mulG hτ hs,?_⟩
      rw [Equiv.Perm.mul_apply,hi]
    · intro σ hσ
      obtain ⟨hs,hi⟩ := mem_filter.mp hσ
      refine (mem_step (i:=i)).mpr ⟨stab_mul mulG (stab_inv invG hτ) hs,?_⟩
      rw [Equiv.Perm.mul_apply,hi]
      exact τ.symm_apply_apply _
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl
  simpa using eq.symm

include mulG invG in
theorem stab_step (p : Fin 9 → Fin 9) (i : Fin 9) :
    (Stab G p i.val).card =
    (Stab G p (i.val+1)).card * (images G p i).card := by
  calc
    _ = ∑ σ ∈ Stab G p i.val, ∑ v ∈ images G p i,
        if σ (p i) = v then (1:ℕ) else 0 := by
      have h (σ : P) (hs : σ ∈ Stab G p i.val) : σ (p i) ∈ images G p i :=
        mem_image.mpr ⟨σ,hs,rfl⟩
      have eq : (Stab G p i.val).card = ∑ _σ ∈ Stab G p i.val, (1:ℕ) := by simp
      refine eq.trans (sum_congr rfl fun σ hs => ?_)
      rw [sum_ite_eq,ite_eq_left (h σ hs)]
    _ = ∑ _v ∈ images G p i, (Stab G p (i.val+1)).card := by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact stab_fibre mulG invG i hv
    _ = _ := by simp [mul_comm]

include mulG invG in
theorem chain (oneG : (1 : P) ∈ G) (p : Fin 9 → Fin 9) (hp : Function.Surjective p) :
    G.card = ∏ i : Fin 9, (images G p i).card := by
  have start : Stab G p 0 = G := by ext σ; simp [mem_Stab]
  have finish : Stab G p 9 = {(1:P)} := by
    ext σ
    rw [mem_Stab,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      apply Equiv.ext
      intro i
      obtain ⟨j,rfl⟩ := hp i
      exact h j j.isLt
    · rintro rfl
      exact ⟨oneG,fun _ _ => rfl⟩
  have aux (n : ℕ) (hn : n ≤ 9) : G.card = (Stab G p n).card *
      ∏ j : Fin n, (images G p (Fin.castLE hn j)).card := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have hlt : n < 9 := hn
      have step := stab_step mulG invG p ⟨n,hlt⟩
      rw [Fin.prod_univ_castSucc]
      apply (ih (Nat.le_of_lt hlt)).trans
      rw [step,mul_assoc]
      exact congrArg (fun z => (Stab G p (n+1)).card * z) (mul_comm _ _)
  have last := aux 9 le_rfl
  rw [finish,card_singleton,one_mul] at last
  exact last

theorem aut_mem {r : ℕ} {σ : P} :
    σ ∈ autSet r ↔ permN 9 r σ = r := by
  simp only [autSet,stabF,mem_filter,mem_univ,true_and]

theorem aut_mul (r : ℕ) : ∀ σ ∈ autSet r, ∀ τ ∈ autSet r, σ * τ ∈ autSet r := by
  intro σ hs τ ht
  apply aut_mem.mpr
  rw [permN_mul,aut_mem.mp hs,aut_mem.mp ht]

theorem aut_inv {r : ℕ} (hr : permN 9 r (fun i => i) = r) :
    ∀ σ ∈ autSet r, σ⁻¹ ∈ autSet r := by
  intro σ hs
  apply aut_mem.mpr
  have h := permN_mul r σ σ⁻¹
  rw [mul_inv_cancel,permN_one hr,aut_mem.mp hs] at h
  exact h.symm

theorem aut_chain {r : ℕ} (hr : permN 9 r (fun i => i) = r)
    (p : Fin 9 → Fin 9) (hp : Function.Surjective p) :
    E128.L33Top.autCount r = ∏ i : Fin 9, (images (autSet r) p i).card :=
  chain (aut_mul r) (aut_inv hr) (aut_mem.mpr (permN_one hr)) p hp

#print axioms stab_fibre
#print axioms stab_step
#print axioms chain
#print axioms aut_chain
end
end E128.L37
