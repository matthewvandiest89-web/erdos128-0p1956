import L30Lift

/-! Erdős 128. Verifiable deletion isomorphisms for the base component of 220b.
The permutation and its inverse are encoded with six bits per label. -/
namespace E128.L30
open E128.L29 E128.L28 E128.Eight E128.Seven Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
attribute [local irreducible] sq220b E128.L27.rows220b E128.L27.blk220b E128.L27.prods cutRows rowAt base total8

def orbQ (n : ℕ) (f : ℕ → ℚ) (m : ℕ) :=
  ∑ α : Equiv.Perm (Fin n), f (permN n m α)

theorem orbQ_perm {n : ℕ} (f : ℕ → ℚ) (m : ℕ) {τ : Fin n → Fin n} (hτ : Function.Injective τ) :
    orbQ n f (permN n m τ) = orbQ n f m := by
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have he (σ : Equiv.Perm (Fin n)) : permN n (permN n m τ) σ = permN n m ⇑(e*σ) := by
    rw [permN_permN_all m τ σ σ.injective, Equiv.Perm.coe_mul]
    rfl
  unfold orbQ
  simp only [he]
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun σ : Equiv.Perm (Fin n) => f (permN n m σ))

theorem orbQ_adj {n : ℕ} (f : ℕ → ℚ) {m u : ℕ}
    (h : ∀ i j : Fin n, i < j → adjC m i j = adjC u i j) :
    orbQ n f m = orbQ n f u := by
  have he (i j : Fin n) : adjC m i j = adjC u i j := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h i j hij
    · simp [adjC_self]
    · rw [adjC_comm m, adjC_comm u]; exact h j i hij
  unfold orbQ
  refine sum_congr rfl fun σ _ => congrArg f ?_
  unfold permN
  exact congrArg (maskC n) (funext fun i => funext fun j => he (σ i) (σ j))

theorem total8_eq (m : ℕ) : total8 m = orbQ 8 base m := by
  unfold total8 orbQ
  rfl

theorem total8_perm (m : ℕ) {τ : Fin 8 → Fin 8} (hτ : Function.Injective τ) :
    total8 (permN 8 m τ) = total8 m := by
  rw [total8_eq,total8_eq]
  exact orbQ_perm base m hτ

theorem total8_adj {m u : ℕ}
    (h : ∀ i j : Fin 8, i < j → adjC m i j = adjC u i j) :
    total8 m = total8 u := by
  rw [total8_eq,total8_eq]
  exact orbQ_adj base h

def scan8 : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && scan8 n f

theorem scan8_sound {n : ℕ} {f : ℕ → Bool} (h : scan8 n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [scan8, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 _ hlt

def fw (p i : ℕ) := p / 2^(6*i) % 8
def bw (p i : ℕ) := p / 2^(6*i+3) % 8
def ins (z i : ℕ) := cond (Nat.beq z i) 8 i
def dec8 (p : ℕ) (i : Fin 8) : Fin 8 := ⟨fw p i, Nat.mod_lt _ (by decide)⟩

def iso8 (r z m p : ℕ) : Bool :=
  scan8 8 fun j => Nat.beq (bw p (fw p j)) j && scan8 j fun i =>
    adjC r (ins z i) (ins z j) == adjC m (fw p i) (fw p j)

theorem ins_eq (z : Fin 9) (i : Fin 8) :
    (tauLast (k:=8) z (Fin.castLE (by decide : 8 ≤ 9) i)).val = ins z i := by
  unfold tauLast ins
  rw [Equiv.swap_apply_def]
  have hi : Fin.castLE (by decide : 8 ≤ 9) i ≠ Fin.last 8 := by
    intro h; have h' := congrArg Fin.val h; simp at h'; omega
  by_cases h : z.val = i.val
  · have hh : Fin.castLE (by decide : 8 ≤ 9) i = z := Fin.ext h.symm
    rw [ite_eq_left hh]
    simp [h]
  · have hh : Fin.castLE (by decide : 8 ≤ 9) i ≠ z := fun e => h (congrArg Fin.val e).symm
    rw [ite_eq_right hh,ite_eq_right hi]
    simp [show Nat.beq z.val i.val = false from Bool.eq_false_iff.mpr
      (fun he => h (Nat.eq_of_beq_eq_true he))]

theorem iso8_sound {r m p : ℕ} {z : Fin 9} (h : iso8 r z m p = true) :
    total8 (delete8 r z) = total8 m := by
  unfold iso8 at h
  have hj (j : Fin 8) := scan8_sound h j j.isLt
  simp only [Bool.and_eq_true] at hj
  have hinj : Function.Injective (dec8 p) := by
    intro i j e
    have e' : fw p i = fw p j := congrArg Fin.val e
    apply Fin.ext
    have a := Nat.eq_of_beq_eq_true (hj i).1
    have b := Nat.eq_of_beq_eq_true (hj j).1
    exact a.symm.trans ((congrArg (bw p) e').trans b)
  refine Eq.trans (total8_adj (m:=delete8 r z) (u:=permN 8 m (dec8 p)) ?_) (total8_perm m hinj)
  intro i j hij
  have hi : (Fin.castLE (by decide : 8 ≤ 9) i) ≠ (Fin.castLE (by decide : 8 ≤ 9) j) :=
    fun e => by
      have he := congrArg Fin.val e
      exact hij.ne (Fin.ext he)
  unfold delete8 trunc8
  rw [adjC_mod i.isLt j.isLt,adjC_permN m _ hij.ne]
  have hh := adjC_permN r (tauLast (k:=8) z) hi
  rw [ins_eq,ins_eq] at hh
  exact hh.trans (beq_iff_eq.mp (scan8_sound (hj j).2 _ hij))

#print axioms total8_perm
#print axioms iso8_sound
end
end E128.L30
