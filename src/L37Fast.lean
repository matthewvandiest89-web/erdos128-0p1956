import L37Verify

/-! Cheap Boolean equivalent of the stabilizer checker. The supplied
    colours are not trusted. Each vertex value is checked once per row.
    The rest of the scan uses the checked integer colours. -/
namespace E128.L37
open E128.L35 Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 100000

def ix (i : ℕ) : Fin 9 := ⟨i % 9,Nat.mod_lt _ (by decide)⟩
def test9 (f : Fin 9 → Bool) : Bool := scanLabels 9 fun i => f (ix i)

theorem scan_complete {n : ℕ} {f : ℕ → Bool}
    (h : ∀ i, i < n → f i = true) : scanLabels n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scanLabels,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

theorem test9_iff {f : Fin 9 → Bool} : test9 f = true ↔ ∀ i, f i = true := by
  unfold test9
  constructor
  · intro h i
    have hu := scan_sound h i.val i.isLt
    have he : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [he] at hu
    exact hu
  · intro h
    exact scan_complete (fun i _ => h (ix i))

def colour (z : ℕ) (u : Fin 9) := z / 2^(20*u.val) % 1048576

def allowsB (r z : ℕ) (p : Fin 9 → Fin 9) (i v : Fin 9) : Bool :=
  (colour z (p i) == colour z v) && test9 fun j =>
    if j.val < i.val then
      (v != p j) && ((E128.L35.bit r (p i) (p j) == E128.L35.bit r v (p j)) &&
      (co r (p i) (p j) == co r v (p j)))
    else true

attribute [local irreducible] vertex co permN E128.L35.bit colour

theorem allows_iff {r z : ℕ} (h : ∀ u, colour z u = vertex r u)
    (p : Fin 9 → Fin 9) (i v : Fin 9) :
    allowsB r z p i v = true ↔ allowed r p i v := by
  simp only [allowsB,Bool.and_eq_true,beq_iff_eq,test9_iff,h,allowed]
  constructor
  · rintro ⟨hu,hj⟩
    refine ⟨hu,fun j hji => ?_⟩
    have he := hj j
    rw [ite_eq_left hji] at he
    simpa only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] using he
  · rintro ⟨hu,hj⟩
    refine ⟨hu,fun j => ?_⟩
    split
    next hji => simpa only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] using hj j hji
    next => rfl

def cachedFactor (r z : ℕ) (p : Fin 9 → Fin 9) (i : Fin 9) :=
  sum9 fun v => if allowsB r z p i v then 1 else 0

theorem cached_eq {r z : ℕ} (h : ∀ u, colour z u = vertex r u) (p : Fin 9 → Fin 9) :
    cachedFactor r z p = factor r p := by
  funext i
  unfold cachedFactor factor
  apply congrArg sum9
  funext v
  by_cases hv : allowed r p i v
  · rw [ite_eq_left ((allows_iff h p i v).mpr hv),ite_eq_left hv]
  · rw [ite_eq_right (mt (allows_iff h p i v).mp hv),ite_eq_right hv]

def fast (x : AutoRow) (z : ℕ) : Bool :=
  let p := unpack9 x.code
  (orderOK x.code && (permN 9 x.mask (fun i => i) == x.mask)) &&
  (test9 (fun i => colour z i == vertex x.mask i) &&
    (test9 (fun i => test9 fun v =>
      if allowsB x.mask z p i v then
        (v == p i) || x.moves.any (matchesMove x.mask p i v)
      else true) &&
     (product9 (cachedFactor x.mask z p) == x.answer)))

attribute [local irreducible] unpack9 orderOK moveOK allowed factor product9
  E128.L33Top.autCount cachedFactor allowsB matchesMove

theorem fast_sound {x : AutoRow} {z : ℕ} (h : fast x z = true) :
    E128.L33Top.autCount x.mask = x.answer := by
  apply verify_sound
  simp only [fast,Bool.and_eq_true,beq_iff_eq,test9_iff] at h
  simp only [verifyRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨h.1,?_,?_⟩
  · intro i v hv hn
    have he := h.2.2.1 i v
    rw [ite_eq_left ((allows_iff h.2.1 _ _ _).mpr hv)] at he
    simpa [hn] using he
  · rw [← cached_eq h.2.1]
    exact h.2.2.2

#print axioms allows_iff
#print axioms cached_eq
#print axioms fast_sound
end
end E128.L37
