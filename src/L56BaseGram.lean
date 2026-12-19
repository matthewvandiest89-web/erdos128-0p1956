import L52BaseTotals
import L52BaseEleven

/- Unify the Gram-only and directed four-root formulas.  The integer
   reader is independent of the number of packed batches for this key. -/
namespace E128.L56Base
open E128.L46Base E128.L52Base
open E128.L33Five (dot)
open E128.L38Base (IntFamily decode dotZ)
open E128.L46Odd (admissible batches entry7)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def GramAt (k : ℕ) (g : KeyMatrix) : Prop :=
  ∀ p q, validTest k p → validTest k q →
    (g p q : ℚ) = (H4 : ℚ) * (-2 * dot squares4 gated (k,p,q))

def DirectedAt (k : ℕ) (d : KeyMatrix) : Prop :=
  ∀ p q, validTest k q →
    (d p q : ℚ) = (H4 : ℚ) * directed (k,p,q)

def together (d g : KeyMatrix) : KeyMatrix := fun p q => d p q + d q p + g p q

attribute [local irreducible] squares4 kernel4 H4 F4 V4 L4 directed

theorem signedTerm {s : State} {x : ℤ}
    (hx : dot squares4 gated s = (x : ℚ) / ((F4 : ℚ)*V4*V4)) :
    ((L4 * (-2*x) : ℤ) : ℚ) = (H4 : ℚ) * (-2 * dot squares4 gated s) := by
  have hf : (F4 : ℚ) ≠ 0 := by norm_num [F4]
  have hv : (V4 : ℚ) ≠ 0 := by norm_num [V4]
  rw [hx,factor4.1]
  push_cast
  field_simp
  <;> ring

def gramReader (idx : Test → ℕ) (read : ℕ → ℕ → ℤ) : KeyMatrix :=
  fun p q => L4 * read (idx p) (idx q)

theorem gram_batches {k n : ℕ} (tests : List Test) (idx : Test → ℕ)
    (support : List ℕ) (col : ℕ → ℕ) (source : IntFamily)
    (parts : List IntFamily) (read : ℕ → ℕ → ℤ)
    (hc : (flags k).all (checkTest tests n idx) = true)
    (hs : support.Nodup)
    (hv : ∀ p ∈ tests, flag k p ∈ support ∧ flag k (rev p) ∈ support)
    (hd : rows4 squares4 k = decode support col F4 V4 source)
    (hf : fuse4 k col tests source = parts.flatten)
    (hb : parts.all admissible = true)
    (hr : ∀ i j, i < n → j < n → read i j = entry7 n i j parts) :
    GramAt k (gramReader idx read) := by
  intro p q hp hq
  obtain ⟨hi,hi'⟩ := listed hc hp
  obtain ⟨hj,hj'⟩ := listed hc hq
  have hvp := hv p (List.mem_iff_getElem?.mpr ⟨idx p,hi'⟩)
  have hvq := hv q (List.mem_iff_getElem?.mpr ⟨idx q,hj'⟩)
  have hx := recovered4 k col tests source support hs hd hi' hj'
    hvp.1 hvp.2 hvq.1 hvq.2
  rw [hf] at hx
  rw [gramReader,hr _ _ hi hj,batches n (idx p) (idx q) parts hb hj]
  exact signedTerm hx

theorem exact_both {k : ℕ} {d g : KeyMatrix} (hd : DirectedAt k d)
    (hg : GramAt k g) : ExactAt k (together d g) := by
  intro p q hp hq
  exact E128.L51Base.combined (s := (k,p,q)) (x := d p q)
    (y := d q p) (g := g p q) (hd p q hq) (hd q p hp) (hg p q hp hq)

theorem exact_pure {k : ℕ} {g : KeyMatrix} (hk : 11 < k) (hg : GramAt k g) :
    ExactAt k g := by
  intro p q hp hq
  rw [pure_gram (s := (k,p,q)) hk]
  exact hg p q hp hq

theorem direct_of_data {k : ℕ} {u : ℕ → Linear} {b : List IBlock} {r : List IProd}
    (h : Accurate k u b r) : DirectedAt k (fun p q => directZ u b r (k,p,q)) := by
  intro p q hq
  obtain ⟨⟨f,_,rfl⟩,_⟩ := hq
  exact direct_eq h p (unpack4 f) (Nat.mod_lt _ (by decide : 0 < 16))
    (Nat.mod_lt _ (by decide : 0 < 16))

theorem exact_eleven {g : KeyMatrix} (hg : GramAt 11 g) :
    ExactAt 11 (together K11.direct g) :=
  exact_both (k := 11) K11.actual hg

#print axioms signedTerm
#print axioms gram_batches
#print axioms exact_both
#print axioms exact_pure
#print axioms direct_of_data
#print axioms exact_eleven
end
end E128.L56Base
