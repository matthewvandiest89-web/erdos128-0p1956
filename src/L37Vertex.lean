import L37Stabilizer
import L35Invariant
/-! An orbit upper bound from vertex fingerprints, adjacency and codegree.
    Whenever every non-identity option has a permutation witness, this
    upper bound gives the exact stabilizer factors. -/
namespace E128.L37
open E128.L30 E128.L28 E128.L35 Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 320000

def co (r : ℕ) (u v : Fin 9) :=
  sum9 fun t => E128.L35.bit r u t * E128.L35.bit r v t

theorem co_perm (r : ℕ) (σ : P) (u v : Fin 9) :
    co (permN 9 r σ) u v = co r (σ u) (σ v) := by
  unfold co
  exact sum9_congr σ fun t => congrArg₂ (· * ·) (bit_perm r σ u t) (bit_perm r σ v t)

def allowed (r : ℕ) (p : Fin 9 → Fin 9) (i v : Fin 9) : Prop :=
  vertex r (p i) = vertex r v ∧
  ∀ j : Fin 9, j.val < i.val → v ≠ p j ∧
    E128.L35.bit r (p i) (p j) = E128.L35.bit r v (p j) ∧ co r (p i) (p j) = co r v (p j)

instance allowedDec (r : ℕ) (p : Fin 9 → Fin 9) (i v : Fin 9) :
    Decidable (allowed r p i v) := by unfold allowed; infer_instance

def options (r : ℕ) (p : Fin 9 → Fin 9) (i : Fin 9) :=
  (univ : Finset (Fin 9)).filter (allowed r p i)

def Realize (r : ℕ) (p : Fin 9 → Fin 9) : Prop :=
  ∀ i v : Fin 9, allowed r p i v → v ≠ p i →
    ∃ σ : P, permN 9 r σ = r ∧ (∀ j : Fin 9, j.val < i.val → σ (p j) = p j) ∧ σ (p i) = v

attribute [local irreducible] vertex permN E128.L35.bit co

theorem allowed_of_fixed {r : ℕ} {σ : P} (ha : permN 9 r σ = r)
    {p : Fin 9 → Fin 9} (hp : Function.Injective p) {i : Fin 9}
    (hf : ∀ j : Fin 9, j.val < i.val → σ (p j) = p j) :
    allowed r p i (σ (p i)) := by
  constructor
  · have hh := vertex_perm r σ (p i)
    rw [ha] at hh
    exact hh
  intro j hj
  have he := hf j hj
  have hbit := bit_perm r σ (p i) (p j)
  have hc := co_perm r σ (p i) (p j)
  rw [ha,he] at hbit hc
  refine ⟨?_,hbit,hc⟩
  intro h
  have e := hp (σ.injective (h.trans he.symm))
  exact (ne_of_lt hj) (congrArg Fin.val e.symm)

theorem images_eq {r : ℕ} (hr : permN 9 r (fun i => i) = r)
    {p : Fin 9 → Fin 9} (hp : Function.Injective p)
    (hw : Realize r p) (i : Fin 9) : images (autSet r) p i = options r p i := by
  ext v
  constructor
  · intro hv
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hf⟩ := mem_Stab.mp hσ
    have ht : permN 9 r σ = r := aut_mem.mp ha
    exact mem_filter.mpr ⟨mem_univ _,allowed_of_fixed ht hp hf⟩
  · intro hv
    by_cases h : v = p i
    · have h1 : (1 : P) ∈ autSet r := aut_mem.mpr (permN_one hr)
      have h2 : (1 : P) ∈ Stab (autSet r) p i.val :=
        mem_Stab.mpr ⟨h1,fun j _ => rfl⟩
      exact mem_image.mpr ⟨1,h2,h.symm⟩
    obtain ⟨σ,hσ,hf,he⟩ := hw i v (mem_filter.mp hv).2 h
    have h1 : σ ∈ autSet r := aut_mem.mpr hσ
    have h2 : σ ∈ Stab (autSet r) p i.val := mem_Stab.mpr ⟨h1,hf⟩
    exact mem_image.mpr ⟨σ,h2,he⟩

theorem aut_via_options {r : ℕ} (hr : permN 9 r (fun i => i) = r)
    {p : Fin 9 → Fin 9} (hp : Function.Bijective p)
    (hw : Realize r p) :
    E128.L33Top.autCount r = ∏ i : Fin 9, (options r p i).card := by
  rw [aut_chain hr p hp.2]
  exact prod_congr rfl fun i _ => congrArg Finset.card (images_eq hr hp.1 hw i)

#print axioms co_perm
#print axioms images_eq
#print axioms aut_via_options
end
end E128.L37
