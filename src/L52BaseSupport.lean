import L46BaseSym

/- Every retained eight-point mask uses two six-point extensions of
   its own four-point prefix. Test membership can therefore be verified
   on the much smaller set of six-point extensions. -/
namespace E128.L52Base
open E128.L27 E128.L28 E128.L29 E128.Seven E128.Eight
open E128.L36Base E128.L38Cubes E128.L40Base E128.L46Base
open E128.L38Join E128.L38Six
open E128.Six (bitsToNat_lt)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def flags (k : ℕ) := (children 4 k).flatMap (children 5)
def unpack4 (m : ℕ) : Test := (m / 64 % 16,m / 1024 % 16,decide (16384 ≤ m))

theorem unpack_flag {k : ℕ} (hk : k < 64) {p : Test} (ha : p.1 < 16) (hb : p.2.1 < 16) :
    unpack4 (flag k p) = p := by
  rcases p with ⟨a,b,e⟩
  change a < 16 at ha
  change b < 16 at hb
  cases e <;> simp [unpack4,flag] <;> omega

theorem smallCell (m i : ℕ) : cellM 4 i m < 16 := by
  have h := bitsToNat_lt ((List.finRange 4).map fun t => adjC m t.val i)
  rw [List.length_map,List.length_finRange] at h
  exact h

attribute [local irreducible] owner8 genD T8 orbit8
theorem prefix_flag {m : ℕ} (hm : m ∈ genD 8) :
    flag (first4 m) (pair m 4 5) = first6 m := by
  obtain ⟨_,σ,he⟩ := locate hm
  have hn : permN 8 m (fun i => i) = m := by
    rw [← he]
    exact permN_id_permN _ _
  rw [← first_half hm]
  calc
    _ = permN 8 m (fun i => i) % 2^cC 6 := by
      unfold subMask permN
      rw [maskC_mod 8 6 (by decide)] <;> rfl
    _ = first6 m := by rw [hn] <;> rfl

theorem origin6 {m : ℕ} (hm : m ∈ genD 8) :
    first6 m ∈ flags (first4 m) := by
  have hr := (locate hm).1
  have ho : m ∈ orbit8 (owner8 m) := (filed_iff hr hm).mp rfl
  obtain ⟨x,hx,h⟩ := gen_step.mp (first6_mem hr ho)
  obtain ⟨k,hk,h'⟩ := gen_step.mp hx
  have he : first6 m % 2^cC 4 = k := by
    rw [← Nat.mod_mod_of_dvd (first6 m) (by decide : 2^cC 4 ∣ 2^cC 5),
      prefix_eq hx h,prefix_eq hk h']
  have hf : first4 m = k := by
    unfold first4
    rw [← Nat.mod_mod_of_dvd m (by decide : 2^cC 4 ∣ 2^cC 6)]
    exact he
  rw [hf]
  exact List.mem_flatMap.mpr ⟨x,h',h⟩

def Possible (k : ℕ) (p : Test) : Prop :=
  ∃ f ∈ flags k, unpack4 f = p

theorem first_possible {m : ℕ} (hm : m ∈ genD 8) :
    Possible (state m).1 (state m).2.1 := by
  refine ⟨first6 m,origin6 hm,?_⟩
  rw [← prefix_flag hm]
  have hk : first4 m < 64 := Nat.mod_lt m (by decide : 0 < 2^cC 4)
  exact unpack_flag hk (p:=pair m 4 5) (smallCell m 4) (smallCell m 5)

theorem second_possible {m : ℕ} (hm : m ∈ genD 8) :
    Possible (state m).1 (state m).2.2 := by
  have hr := (locate hm).1
  have ho : m ∈ orbit8 (owner8 m) := (filed_iff hr hm).mp rfl
  have h := first_possible (orbit_mem hr (stable_orbit ho swapAB))
  rw [actAB ho] at h
  exact h

def validTest (k : ℕ) (p : Test) : Prop := Possible k p ∧ inside p ≠ 0

def checkTest (c : List Test) (n : ℕ) (idx : Test → ℕ) (f : ℕ) :=
  let p := unpack4 f
  decide (inside p ≠ 0 → idx p < n ∧ getElem? c (idx p) = some p)

theorem listed {k n : ℕ} {c : List Test} {idx : Test → ℕ}
    (h : (flags k).all (checkTest c n idx) = true) {p : Test} (hp : validTest k p) :
    idx p < n ∧ getElem? c (idx p) = some p := by
  obtain ⟨⟨f,hf,rfl⟩,hne⟩ := hp
  have he := List.all_eq_true.mp h f hf
  simp only [checkTest,decide_eq_true_eq] at he
  exact he hne


theorem retained {m : ℕ} (hm : m ∈ pool4) :
    first4 m ∈ roots4 ∧ validTest (first4 m) (state m).2.1 ∧
      validTest (first4 m) (state m).2.2 := by
  have h := (Finset.mem_filter.mp hm).2
  rw [retain,decide_eq_true_eq] at h
  have h1 := first_possible (in_pool hm)
  have h2 := second_possible (in_pool hm)
  unfold state at h1 h2 ⊢
  refine ⟨h.1,⟨h1,?_⟩,⟨h2,?_⟩⟩
  · intro hn
    apply h.2
    simp only [weight4,state,hn,zero_mul,mul_zero]
  · intro hn
    apply h.2
    simp only [weight4,state,hn,zero_mul,mul_zero]

def ExactAt (k : ℕ) (z : Test → Test → ℤ) :=
  ∀ p q, validTest k p → validTest k q →
    (z p q : ℚ) = (H4 : ℚ)*kernel4 (k,p,q)

def score (z : Test → Test → ℤ) (m : ℕ) := z (state m).2.1 (state m).2.2
theorem exact_at {k : ℕ} {z : Test → Test → ℤ} (hz : ExactAt k z)
    {m : ℕ} (hm : m ∈ pool4) (hk : first4 m = k) :
    (score z m : ℚ) = (H4 : ℚ)*kernel4 (state m) := by
  subst k
  have h := retained hm
  unfold score state
  exact hz _ _ h.2.1 h.2.2

#print axioms first_possible
#print axioms second_possible
#print axioms retained
#print axioms exact_at
end
end E128.L52Base
