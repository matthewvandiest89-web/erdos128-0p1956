import L30Bridge

/-! E128. A polynomial invariant for the 1897 representatives.
Only the finite injectivity check on R9 remains as a hypothesis.
The converse uses cov9, hence requires membership in genD 9. -/
namespace E128.L35
open E128.L30 E128.L29 E128.L28 E128.Eight E128.Seven Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local irreducible] R9 genD

def sum9 (f : Fin 9 → ℕ) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def bit (m : ℕ) (i j : Fin 9) := (adjC m i j).toNat

def vertex (m : ℕ) (i : Fin 9) := sum9 fun j =>
  (81 * bit m i j + sum9 (fun t => bit m j t) +
    9 * sum9 (fun t => bit m i t * bit m j t)) ^ 2

def fingerprint (m : ℕ) := sum9 fun i => (vertex m i)^2

def Separated : Prop := Set.InjOn fingerprint {m | m ∈ R9}

theorem sum9_eq (f : Fin 9 → ℕ) : sum9 f = ∑ i, f i := by
  simp [sum9,Fin.sum_univ_succ,Nat.add_assoc] <;> rfl

theorem sum9_congr (σ : P) {f g : Fin 9 → ℕ} (h : ∀ i, f i = g (σ i)) :
    sum9 f = sum9 g := by
  rw [sum9_eq,sum9_eq]
  exact (sum_congr rfl fun i _ => h i).trans (Equiv.sum_comp σ g)

theorem bit_perm (m : ℕ) (σ : P) (i j : Fin 9) :
    bit (permN 9 m σ) i j = bit m (σ i) (σ j) := by
  unfold bit
  by_cases h : i = j
  · subst j
    simp [adjC_self]
  · rw [adjC_permN m σ h]

attribute [local irreducible] permN adjC bit sum9

theorem vertex_perm (m : ℕ) (σ : P) (i : Fin 9) :
    vertex (permN 9 m σ) i = vertex m (σ i) := by
  unfold vertex
  apply sum9_congr σ
  intro j
  have hd : sum9 (fun t => bit (permN 9 m σ) j t) =
      sum9 (fun t => bit m (σ j) t) := sum9_congr σ (bit_perm m σ j)
  have hc : sum9 (fun t => bit (permN 9 m σ) i t * bit (permN 9 m σ) j t) =
      sum9 (fun t => bit m (σ i) t * bit m (σ j) t) :=
    sum9_congr σ fun t => congrArg₂ (· * ·) (bit_perm m σ i t) (bit_perm m σ j t)
  rw [hd,hc,bit_perm]

theorem fingerprint_perm (m : ℕ) (σ : P) :
    fingerprint (permN 9 m σ) = fingerprint m := by
  unfold fingerprint
  apply sum9_congr σ
  intro i
  rw [vertex_perm]

attribute [local irreducible] fingerprint

theorem fingerprint_iff (hs : Separated) {m r : ℕ} (hm : m ∈ genD 9) (hr : r ∈ R9) :
    fingerprint m = fingerprint r ↔ ∃ σ : P, permN 9 r σ = m := by
  constructor
  · intro h
    obtain ⟨s,hS,τ,hτ,he⟩ := cov9 m hm
    let e : P := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
    have hperm : permN 9 s e = m := he
    have eq : fingerprint s = fingerprint r := by
      rw [← fingerprint_perm s e,hperm,h]
    have hsr : s = r := hs hS hr eq
    exact ⟨e,hsr ▸ hperm⟩
  · rintro ⟨σ,rfl⟩
    exact fingerprint_perm r σ

#print axioms fingerprint_perm
#print axioms fingerprint_iff
end
end E128.L35
