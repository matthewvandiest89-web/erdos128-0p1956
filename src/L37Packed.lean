import L37Stabilizer

/-! Four-bit permutation witnesses. The project decodeP uses base 9 at
this order. These data use base 16. The checker rejects digits above 8
and compares each unordered pair of digits once. -/
namespace E128.L37
open E128.L30 E128.Eight
set_option maxHeartbeats 260000

def label (w i : ℕ) := w / 2^(4*i) % 16

def unpack9 (w : ℕ) (i : Fin 9) : Fin 9 :=
  ⟨label w i.val % 9, Nat.mod_lt _ (by decide)⟩

def scanLabels : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && scanLabels n f

theorem scan_sound {n : ℕ} {f : ℕ → Bool} (h : scanLabels n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [scanLabels,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 _ hl

def orderOK (w : ℕ) : Bool :=
  scanLabels 9 fun j => decide (label w j < 9) &&
    scanLabels j fun i => label w i != label w j

theorem order_digit {w : ℕ} (h : orderOK w = true) (i : Fin 9) :
    (unpack9 w i).val = label w i.val := by
  unfold orderOK at h
  have hi := scan_sound h i.val i.isLt
  rw [Bool.and_eq_true,decide_eq_true_eq] at hi
  exact Nat.mod_eq_of_lt hi.1

theorem order_sound {w : ℕ} (h : orderOK w = true) : Function.Bijective (unpack9 w) := by
  have different (i j : Fin 9) (hij : i.val < j.val) : unpack9 w i ≠ unpack9 w j := by
    intro he
    have d := congrArg Fin.val he
    rw [order_digit h,order_digit h] at d
    unfold orderOK at h
    have hj := scan_sound h j.val j.isLt
    rw [Bool.and_eq_true] at hj
    have bad := scan_sound hj.2 i.val hij
    rw [bne_iff_ne] at bad
    exact bad d
  apply Finite.injective_iff_bijective.mp
  intro i j h
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (different i j hlt h).elim
  · exact Fin.ext heq
  · exact (different j i hgt h.symm).elim

def autOK (r w : ℕ) : Bool := orderOK w && (permN 9 r (unpack9 w) == r)

theorem aut_sound {r w : ℕ} (h : autOK r w = true) :
    ∃ σ ∈ autSet r, ∀ i : Fin 9, σ i = unpack9 w i := by
  rw [autOK,Bool.and_eq_true,beq_iff_eq] at h
  let σ : P := Equiv.ofBijective (unpack9 w) (order_sound h.1)
  exact ⟨σ,aut_mem.mpr h.2,fun _ => rfl⟩

def moveOK (r : ℕ) (p : Fin 9 → Fin 9) (i v : Fin 9) (w : ℕ) : Bool :=
  (autOK r w && decide (∀ j : Fin 9, j.val < i.val → unpack9 w (p j) = p j)) &&
  (unpack9 w (p i) == v)

theorem move_sound {r : ℕ} {p : Fin 9 → Fin 9} {i v : Fin 9} {w : ℕ}
    (h : moveOK r p i v w = true) :
    ∃ σ : P, permN 9 r σ = r ∧ (∀ j : Fin 9, j.val < i.val → σ (p j) = p j) ∧ σ (p i) = v := by
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨σ,hσ,eq⟩ := aut_sound h.1.1
  exact ⟨σ,aut_mem.mp hσ,fun j hj => (eq _).trans (h.1.2 j hj),(eq _).trans h.2⟩

#print axioms order_sound
#print axioms aut_sound
#print axioms move_sound
end E128.L37
