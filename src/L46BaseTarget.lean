import L46BaseSort
import L44BaseDigits

/- Give each sorted extension its contribution to the signed class difference.
   The denominator and the score use exactly the same oriented support. -/
namespace E128.L46Base
open E128.L29 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L38FourQuick E128.L38Cubes E128.L40Base
open E128.L41Base.Pack (half radix)
open E128.L38Top (bucket packed_buckets)

open Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def H4 : ℤ := 2*10^143
def correction : ℤ := 25*10^126
theorem scales4 : 640*63 = (40320:ℤ) ∧ 640*100000000000000*correction = 8*H4 := by
  norm_num [H4,correction]

def retain (m : ℕ) := decide (first4 m ∈ roots4 ∧ weight4 (state m) ≠ 0)
def pool4 := (genD 8).toFinset.filter fun m => retain m = true
def file4 (r : ℕ) := pool4.filter fun m => owner8 m = r

attribute [local irreducible] owner8 T8 roots4 genD first4 weight4 table4

theorem in_pool {g : ℕ} (hg : g ∈ pool4) : g ∈ genD 8 :=
  List.mem_toFinset.mp (mem_filter.mp hg).1

theorem classified {r : ℕ} (hr : r ∈ T8.toList) :
    file4 r = (orbit8 r).filter fun m => retain m = true := by
  ext m
  rw [file4,mem_filter,mem_filter]
  constructor
  · rintro ⟨hp,he⟩
    exact ⟨(filed_iff hr (in_pool hp)).mp he,(mem_filter.mp hp).2⟩
  · rintro ⟨ho,ha⟩
    have hg := orbit_mem hr ho
    exact ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hg,ha⟩,(filed_iff hr hg).mpr ho⟩

attribute [local irreducible] orbit8

theorem kept_sum {r : ℕ} (hr : r ∈ T8.toList) {f : State → ℚ} (hs : Symmetric f)
    (hz : ∀ s : State, s.1 ∉ roots4 → f s = 0) :
    (∑ m ∈ orbit8 r, f (state m)) =
      ∑ m ∈ file4 r, (weight4 (state m) : ℚ)*f (state m) := by
  rw [← oriented_sum r f hs,classified hr,sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : retain g = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hk : first4 g ∈ roots4
    · have he : weight4 (state g) = 0 := by
        by_contra hn
        exact h (decide_eq_true ⟨hk,hn⟩)
      rw [he,Nat.cast_zero,zero_mul]
    · rw [hz (state g) hk,mul_zero]

def charge (s : State) : ℚ := if s.1 ∈ roots4 then (count4 s.1 : ℚ) else 0
theorem kept_mass {r : ℕ} (hr : r ∈ T8.toList) :
    ((orbit8 r).card : ℚ) =
      ∑ m ∈ file4 r, (weight4 (state m) : ℚ)*(count4 (first4 m) : ℚ) := by
  have hs : Symmetric charge := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have hz : ∀ s : State, s.1 ∉ roots4 → charge s = 0 := by
    intro s h
    exact ite_eq_right h
  rw [mass_exact hr]
  change (∑ m ∈ orbit8 r, charge (state m)) = _
  rw [kept_sum hr hs hz]
  refine sum_congr rfl fun g hg => ?_
  have h := (mem_filter.mp (mem_filter.mp hg).1).2
  rw [retain,decide_eq_true_eq] at h
  have he : charge (state g) = (count4 (first4 g) : ℚ) := ite_eq_left h.1
  rw [he]

structure Model (f : State → ℚ) : Prop where
  symmetry : Symmetric f
  support : ∀ s, s.1 ∉ roots4 → f s = 0
  projected : ∀ m ∈ genD 8, f (state m) = project4 fourTerm m

def delta4 (z : ℕ → ℤ) (m : ℕ) :=
  (weight4 (state m) : ℤ) *
    (63*z m - correction*table4.read (owner8 m)*(count4 (first4 m) : ℤ))

attribute [local irreducible] pool4 project4 fourTerm state count4 H4 correction

theorem pointwise {f : State → ℚ} {z : ℕ → ℤ} {m r : ℕ}
    (hm : owner8 m = r) (hz : (z m : ℚ) ≤ (H4 : ℚ)*f (state m)) :
    (delta4 z m : ℚ) ≤
      63*(H4 : ℚ)*((weight4 (state m) : ℚ)*f (state m)) -
      correction*(table4.read r : ℚ)*((weight4 (state m) : ℚ)*(count4 (first4 m) : ℚ)) := by
  rw [delta4,hm]
  push_cast
  have h := mul_le_mul_of_nonneg_left hz (show (0:ℚ) ≤ (weight4 (state m) : ℚ) by positivity)
  linarith only [h]

private theorem rescale {a b t : ℚ}
    (h : 0 ≤ 63*(H4 : ℚ)*b - correction*t*a) :
    8*t*a ≤ 100000000000000*40320*b := by
  have he : (640:ℚ)*100000000000000*correction = 8*H4 := by exact_mod_cast scales4.2
  have hp : (0:ℚ) < H4 := by norm_num [H4]
  apply (mul_le_mul_iff_left₀ hp).mp
  have he' := congrArg (fun x : ℚ => x*t*a) he
  change (640:ℚ)*100000000000000*correction*t*a = 8*H4*t*a at he'
  linarith only [h,he']

theorem h4_of_deltas {f : State → ℚ} (hf : Model f) (z : ℕ → ℤ)
    (hz : ∀ m ∈ pool4, (z m : ℚ) ≤ (H4 : ℚ)*f (state m))
    (ht : ∀ r ∈ T8.toList, 0 ≤ ∑ m ∈ file4 r, delta4 z m) : Need table4 fourTerm := by
  apply need_by_mass4
  intro r hr
  have hi : (∑ m ∈ orbit8 r, project4 fourTerm m) = ∑ m ∈ orbit8 r, f (state m) :=
    sum_congr rfl fun m hm => (hf.projected m (orbit_mem hr hm)).symm
  rw [kept_mass hr,hi,kept_sum hr hf.symmetry hf.support]
  apply rescale
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  have h : (0:ℚ) ≤ ((∑ m ∈ file4 r, delta4 z m : ℤ) : ℚ) := by exact_mod_cast ht r hr
  rw [Int.cast_sum] at h
  refine h.trans (sum_le_sum fun m hm => ?_)
  exact pointwise (mem_filter.mp hm).2 (hz m (mem_filter.mp hm).1)

attribute [local irreducible] delta4 E128.L44Base.slot

theorem h4_packed {f : State → ℚ} (hf : Model f) (z w : ℕ → ℤ)
    (hz : ∀ m ∈ pool4, (z m : ℚ) ≤ (H4 : ℚ)*f (state m))
    (ha : (∑ g ∈ pool4, |delta4 z g|) < half)
    (hw : ∀ i < 410, 0 ≤ w i ∧ w i < half)
    (he : (∑ g ∈ pool4, delta4 z g * radix^(E128.L44Base.slot (owner8 g))) =
      E128.L38Outer.code radix 410 w) : Need table4 fourTerm := by
  have hb : 0 < radix := by decide +kernel
  have hh : half + half ≤ radix := by decide +kernel
  have hj : ∀ g ∈ pool4, E128.L44Base.slot (owner8 g) < 410 :=
    fun _ h => (E128.L44Base.indexed _ (locate (in_pool h)).1).1
  have he' : ∀ i < 410, 0 ≤ w i + half ∧ w i + half < radix := by
    intro i h
    obtain ⟨h1,h2⟩ := hw i h
    omega
  apply h4_of_deltas hf z hz
  intro r hr
  have h := packed_buckets pool4 (delta4 z) hb hh (fun g => E128.L44Base.slot (owner8 g))
    hj w ha he' he (E128.L44Base.slot r) (E128.L44Base.indexed r hr).1
  have e : bucket pool4 (delta4 z) (fun g => E128.L44Base.slot (owner8 g)) (E128.L44Base.slot r) =
      ∑ g ∈ file4 r, delta4 z g := by
    rw [file4,bucket,sum_filter]
    refine sum_congr rfl fun g hg => ?_
    have hu : E128.L44Base.slot (owner8 g) = E128.L44Base.slot r ↔ owner8 g = r :=
      ⟨E128.L44Base.unique _ (locate (in_pool hg)).1 r hr,congrArg E128.L44Base.slot⟩
    simp only [hu,mul_ite,mul_one,mul_zero]
  rw [← e,h]
  exact (hw _ (E128.L44Base.indexed r hr).1).1

#print axioms scales4
#print axioms kept_mass
#print axioms h4_of_deltas
#print axioms h4_packed
end
end E128.L46Base
