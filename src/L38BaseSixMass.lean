import L38BaseSixBridge

/- Cancel automorphisms by averaging over the distinct labellings. -/
namespace E128.L38Six
open E128.L28 E128.L29 E128.Seven E128.Eight E128.L36Base E128.L38Join Finset
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 100000

def move8 (m : ℕ) (σ : P8) := permN 8 m σ
def orbit8 (m : ℕ) := univ.image (move8 m)
def rawSig (m : ℕ) : Sig :=
  (m % 2^cC 6,min (cellM 6 6 m) (cellM 6 7 m),max (cellM 6 6 m) (cellM 6 7 m),adjC m 6 7)

theorem raw_eq (m : ℕ) (σ : P8) : rawSig (move8 m σ) = signature m σ := by
  obtain ⟨hr,_,ha,hb,he⟩ := matches_run m σ
  unfold rawSig signature move8
  rw [hr,ha,hb,he]

theorem compose8 (m : ℕ) (σ τ : P8) : move8 (move8 m σ) τ = move8 m (σ*τ) :=
  permN_permN_all m σ τ τ.injective

attribute [local irreducible] move8 channels signature rawSig table6

theorem orbit_shift (m : ℕ) (σ : P8) (f : ℕ → ℚ) :
    (∑ g ∈ orbit8 m, f (move8 g σ)) = ∑ g ∈ orbit8 m, f g := by
  have keep (τ : P8) (g : ℕ) (hg : g ∈ orbit8 m) : move8 g τ ∈ orbit8 m := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨u*τ,mem_univ _,(compose8 m u τ).symm⟩
  refine sum_nbij' (fun g => move8 g σ) (fun g => move8 g σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    exact keep σ g hg
  · intro g hg
    exact keep σ⁻¹ g hg
  · intro g hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    simp only [compose8,mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one]
  · intro g hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    simp only [compose8,mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one]
  · intro g hg
    rfl

theorem orbit_average (m : ℕ) (f : ℕ → ℚ) :
    ((orbit8 m).card : ℚ) * (∑ σ : P8, f (move8 m σ)) =
      40320 * ∑ g ∈ orbit8 m, f g := by
  have hs (g : ℕ) (hg : g ∈ orbit8 m) :
      (∑ σ : P8, f (move8 g σ)) = ∑ σ : P8, f (move8 m σ) := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    simp_rw [compose8]
    exact Equiv.sum_comp (Equiv.mulLeft u) (fun σ : P8 => f (move8 m σ))
  have hc : Fintype.card P8 = 40320 := by
    simp only [P8,Fintype.card_perm,Fintype.card_fin]
    decide
  calc
    _ = ∑ g ∈ orbit8 m, ∑ σ : P8, f (move8 m σ) := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ g ∈ orbit8 m, ∑ σ : P8, f (move8 g σ) := sum_congr rfl fun g hg => (hs g hg).symm
    _ = _ := by
      rw [sum_comm]
      simp_rw [orbit_shift]
      rw [sum_const,nsmul_eq_mul,card_univ,hc]
      norm_num

def labellingScore (m : ℕ) := ∑ g ∈ orbit8 m, channels (rawSig g)

theorem need_by_mass (h : ∀ m ∈ T8.toList,
    2*(table6.read m : ℚ)*(orbit8 m).card ≤ 100000000000000*40320*labellingScore m) :
    Need table6 sixTerm := by
  apply need_six
  intro m hm
  have hp : (0 : ℚ) < (orbit8 m).card := by
    have hc : 0 < (orbit8 m).card :=
      card_pos.mpr ⟨move8 m 1,mem_image.mpr ⟨1,mem_univ _,rfl⟩⟩
    exact_mod_cast hc
  have e := orbit_average m (fun g => channels (rawSig g))
  simp only [raw_eq] at e
  have hc := h m hm
  unfold labellingScore at hc
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [e,hc]

/-- Count extensions using one evaluation per class at the preceding order. -/
theorem extension_sum (S K : Finset ℕ) (rep : ℕ → ℕ) (f : ℕ → ℚ)
    (h : ∀ m ∈ S, rep m ∈ K) (hf : ∀ m ∈ S, f m = f (rep m)) :
    (∑ m ∈ S, f m) = ∑ k ∈ K, ((S.filter fun m => rep m = k).card : ℚ) * f k := by
  calc
    _ = ∑ m ∈ S, ∑ k ∈ K, if rep m = k then f k else 0 := by
      refine sum_congr rfl fun m hm => ?_
      rw [sum_ite_eq,ite_eq_left (h m hm),hf m hm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]

#print axioms orbit_average
#print axioms need_by_mass
#print axioms extension_sum
end
end E128.L38Six
