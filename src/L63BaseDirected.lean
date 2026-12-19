import L56BaseGram

/- A rectangular packed integer factorization of the directed part.
   The factors on opposite sides have different scales. No symmetry
   assumption on the resulting matrix is used. -/
namespace E128.L63Base
open E128.L46Base E128.L51Base E128.L52Base
open E128.L33Five (sortPair)
open E128.L38Base (dotZ)
open E128.L41Base.Pack
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

abbrev Factors := List (List ℤ × List ℤ)
def blocksD (c : List Test) (u : ℕ → Linear) (b : List IBlock) : Factors :=
  b.map fun t =>
    (c.map fun p => rowZ (u t.1) (sortPair p),
     c.map fun q => 2 * dotZ t.2 (sortPair q).1 (sortPair q).2.1)
def productsD (c : List Test) (u : ℕ → Linear) (r : List IProd) : Factors :=
  r.map fun t =>
    (c.map fun p => rowZ (u t.2.1) (sortPair p),
     c.map fun q => -coeff * t.1 * rowZ (u t.2.2) (sortPair q))
def evalD (l : Factors) (i j : ℕ) :=
  (l.map fun t => t.1.getD i 0 * t.2.getD j 0).sum

theorem factors_eq (k : ℕ) {c : List Test} (u : ℕ → Linear)
    (b : List IBlock) (r : List IProd) {p q : Test} {i j : ℕ}
    (hi : getElem? c i = some p) (hj : getElem? c j = some q) :
    evalD (blocksD c u b ++ productsD c u r) i j = directZ u b r (k,p,q) := by
  simp only [evalD,blocksD,productsD,List.map_append,List.map_map,List.sum_append,
    directZ,Function.comp_def,List.getD_eq_getElem?_getD,List.getElem?_map,hi,hj]
  <;> rfl

def fitsD (t : List ℤ × List ℤ) :=
  t.1.all (fun a => decide (|a| ≤ 10^36)) && t.2.all (fun a => decide (|a| ≤ 10^115))
def safeD (l : Factors) := decide (l.length ≤ 64) && l.all fitsD

theorem coordD (v : List ℤ) (m : ℕ)
    (h : v.all (fun a => decide (|a| ≤ 10^m)) = true) (i : ℕ) :
    |v.getD i 0| ≤ 10^m := by
  induction v generalizing i with
  | nil =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none,abs_zero]
    positivity
  | cons a v ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      exact of_decide_eq_true h.1
    | succ i =>
      rw [List.getD_cons_succ]
      exact ih h.2 i

theorem boundD (l : Factors) (h : l.all fitsD = true) (i j : ℕ) :
    |evalD l i j| ≤ l.length * ((10:ℤ)^36 * 10^115) := by
  induction l with
  | nil => simp [evalD]
  | cons t l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have ht := h.1
    rw [fitsD,Bool.and_eq_true] at ht
    have ha := coordD t.1 36 ht.1 i
    have hb := coordD t.2 115 ht.2 j
    have hp : |t.1.getD i 0 * t.2.getD j 0| ≤ (10:ℤ)^36 * 10^115 := by
      rw [abs_mul]
      exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    have he : evalD (t::l) i j =
        t.1.getD i 0 * t.2.getD j 0 + evalD l i j := by
      simp only [evalD,List.map_cons,List.sum_cons]
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((l.length:ℤ) * ((10:ℤ)^36 * 10^115))]
    exact (abs_add_le _ _).trans (add_le_add hp (ih h.2))

theorem signedD (l : Factors) (h : safeD l = true) (i j : ℕ) :
    0 ≤ evalD l i j + half ∧ evalD l i j + half < radix := by
  rw [safeD,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc : (l.length : ℤ) ≤ 64 := by exact_mod_cast h.1
  have hb := boundD l h.2 i j
  rw [abs_le] at hb
  norm_num at hb
  norm_num [half,radix]
  omega

def packedD (n i : ℕ) (l : Factors) :=
  (l.map fun t => t.1.getD i 0 * packVec n t.2).sum

theorem packedD_eq (n i : ℕ) (l : Factors) :
    packedD n i l = encode n (fun j => evalD l i j) := by
  induction l with
  | nil => simp [packedD,evalD,encode_zero]
  | cons t l ih =>
    have he : packedD n i (t::l) =
        t.1.getD i 0 * packVec n t.2 + packedD n i l := by
      simp only [packedD,List.map_cons,List.sum_cons]
    rw [he,ih,packVec,encode_mul,encode_plus]
    simp only [evalD,List.map_cons,List.sum_cons]

theorem readD (n i : ℕ) (l : Factors) (h : safeD l = true) (j : ℕ) (hj : j < n) :
    readRow n (packedD n i l) j = evalD l i j := by
  rw [readRow,packedD_eq,pad,encode_plus]
  rw [digit_encode n _ (fun u _ => signedD l h i u) j hj,add_sub_cancel_right]

theorem bindD {k n : ℕ} {u : ℕ → Linear} {b : List IBlock} {r : List IProd}
    {c : List Test} {idx : Test → ℕ} {l : Factors} {words : List ℤ}
    (hc : (flags k).all (checkTest c n idx) = true)
    (hl : l = blocksD c u b ++ productsD c u r)
    (hs : safeD l = true)
    (hw : (List.range n).all (fun i => decide (words.getD i 0 = packedD n i l)) = true)
    {p q : Test} (hp : validTest k p) (hq : validTest k q) :
    readRow n (words.getD (idx p) 0) (idx q) = directZ u b r (k,p,q) := by
  obtain ⟨hi,hi'⟩ := listed hc hp
  obtain ⟨hj,hj'⟩ := listed hc hq
  have he : words.getD (idx p) 0 = packedD n (idx p) l :=
    of_decide_eq_true (List.all_eq_true.mp hw (idx p) (List.mem_range.mpr hi))
  rw [he,readD n (idx p) l hs (idx q) hj,hl]
  exact factors_eq k u b r hi' hj'

#print axioms factors_eq
#print axioms readD
#print axioms bindD
end
end E128.L63Base
