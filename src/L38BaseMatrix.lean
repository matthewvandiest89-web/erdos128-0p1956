import L38BaseTwo
/- Integer Gram matrices with a common denominator and compressed columns. -/
namespace E128.L38Base
open E128.L27
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

abbrev IntFamily := List (ℤ × List ℤ)

/-- Reconstruct sparse rational rows from an integer vector of class values. -/
def expand (c : ℕ → ℤ) (B : ℚ) : List ℕ → Vec
  | [] => []
  | i::s => if c i = 0 then expand c B s else (i,(c i : ℚ)/B)::expand c B s

theorem expand_eq (c : ℕ → ℤ) (B : ℚ) (s : List ℕ) (hs : s.Nodup) (a : ℕ) :
    pval (expand c B s) a = if a ∈ s then (c a : ℚ)/B else 0 := by
  rw [← lookup_eq]
  induction s with
  | nil => simp [expand,lookup]
  | cons i s ih =>
    obtain ⟨hi,htail⟩ := List.nodup_cons.mp hs
    by_cases h : i = a
    · subst i
      by_cases hz : c a = 0 <;> simp [expand,hz,lookup,ih htail,hi]
    · by_cases hz : c i = 0 <;> simp [expand,hz,lookup,h,Ne.symm h,ih htail]

def coeff (idx : ℕ → ℕ) (v : List ℤ) (a : ℕ) := v.getD (idx a) 0

def decode (s : List ℕ) (idx : ℕ → ℕ) (A B : ℚ) (L : IntFamily) : Family :=
  L.map fun q => ((q.1 : ℚ)/A,expand (coeff idx q.2) B s)

def dotZ (L : IntFamily) (i j : ℕ) : ℤ :=
  (L.map fun q => q.1 * (q.2.getD i 0 * q.2.getD j 0)).sum

theorem decode_eq (s : List ℕ) (hs : s.Nodup) (idx : ℕ → ℕ)
    (A B : ℚ) (L : IntFamily) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    zval (decode s idx A B L) a b = (dotZ L (idx a) (idx b) : ℚ) / (A*B*B) := by
  induction L with
  | nil => simp [zval,decode,dotZ]
  | cons q L ih =>
    simp only [zval,decode,dotZ,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul] at ih ⊢
    rw [expand_eq _ _ _ hs,expand_eq _ _ _ hs,if_pos ha,if_pos hb,ih]
    rw [div_mul_div_comm,div_mul_div_comm,← mul_assoc A B B,add_div] <;> rfl

theorem dotZ_symm (L : IntFamily) (i j : ℕ) : dotZ L i j = dotZ L j i := by
  unfold dotZ
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  rw [mul_comm (q.2.getD i 0)]

def mDen : ℤ := 10^31
def vDen : ℤ := 10^28
def gDen : ℤ := mDen*vDen*vDen

theorem floor_bound (s : List ℕ) (hs : s.Nodup) (idx : ℕ → ℕ) (L : IntFamily)
    (V : Family) (hv : V = decode s idx mDen vDen L)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (k : ℤ)
    (hk : k*gDen ≤ -3600000000000000 * dotZ L (idx a) (idx b)) :
    (k : ℚ) ≤ -(36*100000000000000) * zval V a b := by
  rw [hv,decode_eq s hs idx _ _ L ha hb,← mul_div_assoc]
  have h : (0 : ℚ) < (mDen : ℚ)*vDen*vDen := by norm_num [mDen,vDen]
  apply (le_div_iff₀ h).mpr
  unfold gDen at hk
  rw [show -(36*100000000000000 : ℚ) = -3600000000000000 by norm_num]
  exact_mod_cast hk

#print axioms expand_eq
#print axioms decode_eq
#print axioms dotZ_symm
#print axioms floor_bound
end
end E128.L38Base
