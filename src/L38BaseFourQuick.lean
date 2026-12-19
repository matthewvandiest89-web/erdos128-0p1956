import L38BaseSixMass

/- The eight orientations of two pairs and their effect on the target inequality. -/
namespace E128.L38FourQuick
open E128.L28 E128.L29 E128.Seven E128.Eight E128.L36Base E128.L38Join E128.L38Six Finset
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 100000

def pairSum (τ : P8) (f : ℕ → ℚ) (m : ℕ) := f m + f (move8 m τ)

def project4 (f : ℕ → ℚ) :=
  pairSum (Equiv.swap 4 6 * Equiv.swap 5 7)
    (pairSum (Equiv.swap 4 5) (pairSum (Equiv.swap 6 7) f))

attribute [local irreducible] move8 orbit8
theorem pair_double (m : ℕ) (τ : P8) (f : ℕ → ℚ) :
    (∑ g ∈ orbit8 m, pairSum τ f g) = 2 * ∑ g ∈ orbit8 m, f g := by
  unfold pairSum
  rw [sum_add_distrib,orbit_shift,two_mul]

private theorem three_pairs (m : ℕ) (a b c : P8) (f : ℕ → ℚ) :
    (∑ g ∈ orbit8 m, pairSum a (pairSum b (pairSum c f)) g) =
      8 * ∑ g ∈ orbit8 m, f g := by
  rw [pair_double,pair_double,pair_double]
  exact (show ∀ x : ℚ, 2 * (2 * (2 * x)) = 8 * x from fun x => by ring) _

theorem eightfold (m : ℕ) (f : ℕ → ℚ) :
    (∑ g ∈ orbit8 m, project4 f g) = 8 * ∑ g ∈ orbit8 m, f g :=
  three_pairs m (Equiv.swap 4 6 * Equiv.swap 5 7)
    (Equiv.swap 4 5) (Equiv.swap 6 7) f

private theorem scale4 {p a b t : ℚ} (hp : 0 < p) (e : p * a = 40320 * b)
    (ht : 8 * t * p ≤ 100000000000000 * 40320 * (8 * b)) :
    t ≤ 100000000000000 * a := by
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [e,ht]

attribute [local irreducible] fourTerm table4 project4 permN
theorem need_by_mass4 (h : ∀ m ∈ T8.toList,
    8*(table4.read m : ℚ)*(orbit8 m).card ≤
    100000000000000*40320*∑ g ∈ orbit8 m, project4 fourTerm g) :
    Need table4 fourTerm := by
  intro m hm
  have hc : 0 < (orbit8 m).card := by
    unfold orbit8
    exact card_pos.mpr ⟨move8 m 1,mem_image.mpr ⟨1,mem_univ _,rfl⟩⟩
  have hp : (0 : ℚ) < (orbit8 m).card := by exact_mod_cast hc
  have e := orbit_average m fourTerm
  have ht := h m hm
  rw [eightfold] at ht
  unfold move8 at e
  exact scale4 hp e ht

/-- z is a square coordinate, r and t are two row values, b is a Gram entry.
    The two orientations of a pair may have different z, r and t. -/
structure Side where
  z : ℚ
  r : ℚ
  t : ℚ
  b : ℚ

def term (μ c : ℚ) (x y : Side) := -μ*x.z*y.z + x.r*y.b - c*x.r*y.t

def right (c : ℚ) (x u : Side) := 2*x.b - c*(x.t+u.t)

theorem local_matrix (μ c : ℚ) (x u y v : Side) (hu : u.b = x.b) (hv : v.b = y.b) :
    term μ c x y + term μ c x v + (term μ c u y + term μ c u v) +
      (term μ c y x + term μ c y u + (term μ c v x + term μ c v u)) =
    -2*μ*(x.z+u.z)*(y.z+v.z) + (x.r+u.r)*right c y v + right c x u*(y.r+v.r) := by
  unfold term right
  rw [hu,hv]
  ring

#print axioms eightfold
#print axioms need_by_mass4
#print axioms local_matrix
end
end E128.L38FourQuick
