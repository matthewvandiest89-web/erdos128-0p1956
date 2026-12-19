import L46BasePure
import L46OddGram

/- Add the two raw Gram coordinates of each test pair before multiplication.
   Read the resulting matrix by the existing signed 512-bit reader. -/
namespace E128.L46Base
open E128.L27 E128.L29
open E128.L30 (Sq)
open E128.L33Five (dot)
open E128.L38Base (IntFamily Family decode decode_eq dotZ)
open E128.L46Odd (admissible batches entry7)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def F4 : ℤ := 2*10^31
def V4 : ℤ := 10^39
def L4 : ℤ := 10^34
def W4 : ℤ := 10^23
theorem factor4 : H4 = L4*F4*V4*V4 ∧ H4 = (2*10^52)*L4*L4*W4 := by
  norm_num [H4,L4,F4,V4,W4]

def rows4 (l : List Sq) (k : ℕ) : Family :=
  (l.filter (fun t => decide (k = t.2.2.1))).flatMap fun t => t.2.2.2
theorem gated_eq (l : List Sq) (s : State) :
    dot l gated s = mixed (rows4 l s.1) s.1 s.2.1 s.2.2 := by
  induction l with
  | nil => simp [dot,mixed,rows4]
  | cons t l ih =>
    have h : dot (t::l) gated s = gated t s + dot l gated s := by
      simp only [dot,List.map_cons,List.sum_cons]
    rw [h,ih]
    by_cases he : s.1 = t.2.2.1 <;>
      simp [gated,he,rows4,mixed,List.filter_cons]

def join4 (k : ℕ) (idx : ℕ → ℕ) (v : List ℤ) (p : Test) :=
  v.getD (idx (flag k p)) 0 + v.getD (idx (flag k (rev p))) 0
def fuse4 (k : ℕ) (idx : ℕ → ℕ) (c : List Test) (l : IntFamily) : IntFamily :=
  l.map fun q => (q.1,c.map (join4 k idx q.2))

private theorem at_column {c : List Test} {i : ℕ} {p : Test} (h : getElem? c i = some p)
    (f : Test → ℤ) : (c.map f).getD i 0 = f p := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,h]

theorem fuse_eq (k : ℕ) (idx : ℕ → ℕ) (c : List Test) (l : IntFamily)
    {i j : ℕ} {p q : Test} (hi : getElem? c i = some p) (hj : getElem? c j = some q) :
    dotZ (fuse4 k idx c l) i j =
      dotZ l (idx (flag k p)) (idx (flag k q)) +
      dotZ l (idx (flag k (rev p))) (idx (flag k q)) +
      (dotZ l (idx (flag k p)) (idx (flag k (rev q))) +
       dotZ l (idx (flag k (rev p))) (idx (flag k (rev q)))) := by
  induction l with
  | nil => simp [dotZ,fuse4]
  | cons v l ih =>
    simp only [dotZ,fuse4,List.map_cons,List.sum_cons,at_column hi,at_column hj] at ih ⊢
    rw [ih]
    unfold join4
    ring

attribute [local irreducible] squares4 rows4 flag H4 F4 V4 L4
theorem recovered4 (k : ℕ) (idx : ℕ → ℕ) (c : List Test) (l : IntFamily)
    (s : List ℕ) (hs : s.Nodup)
    (hd : rows4 squares4 k = decode s idx F4 V4 l)
    {i j : ℕ} {p q : Test} (hi : getElem? c i = some p) (hj : getElem? c j = some q)
    (ha : flag k p ∈ s) (ha' : flag k (rev p) ∈ s)
    (hb : flag k q ∈ s) (hb' : flag k (rev q) ∈ s) :
    dot squares4 gated (k,p,q) =
      (dotZ (fuse4 k idx c l) i j : ℚ) / ((F4 : ℚ)*V4*V4) := by
  rw [gated_eq]
  change mixed (rows4 squares4 k) k p q = _
  rw [hd,expanded_mixed,decode_eq s hs idx _ _ l ha hb,decode_eq s hs idx _ _ l ha' hb,
    decode_eq s hs idx _ _ l ha hb',decode_eq s hs idx _ _ l ha' hb',fuse_eq k idx c l hi hj]
  simp only [Int.cast_add,add_div]

theorem signed4 {x : ℤ} {s : State} (h : 11 < s.1)
    (hx : dot squares4 gated s = (x : ℚ)/((F4 : ℚ)*V4*V4)) :
    ((L4 * (-2*x) : ℤ) : ℚ) = (H4 : ℚ)*kernel4 s := by
  have hf : (F4 : ℚ) ≠ 0 := by norm_num [F4]
  have hv : (V4 : ℚ) ≠ 0 := by norm_num [V4]
  rw [pure_gram h,hx,factor4.1]
  push_cast
  field_simp
  <;> ring

theorem packed4 {k i j n : ℕ} {p q : Test} {z : IntFamily} {l : List IntFamily}
    (hk : 11 < k) (hl : l.flatten = z) (h : l.all admissible = true) (hj : j < n)
    (hx : dot squares4 gated (k,p,q) = (dotZ z i j : ℚ)/((F4 : ℚ)*V4*V4)) :
    ((L4*entry7 n i j l : ℤ) : ℚ) = (H4 : ℚ)*kernel4 (k,p,q) := by
  rw [batches n i j l h hj,hl]
  exact signed4 hk hx

#print axioms factor4
#print axioms gated_eq
#print axioms recovered4
#print axioms packed4
end
end E128.L46Base
