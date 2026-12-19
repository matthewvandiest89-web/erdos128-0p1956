import E128.EightSound

/-!
# Phase 28: the colex mask layer for any number of labels (nine labels included)

The phase-5/6 mask layer (`E128.Seven.pairsC`, `maskC`, `adjC`, `TmC`; `E128.Eight.permN`,
`PosOK`, `ext`, `indepB`, `genD`) is already written for a general number `n` of labels, but its
side conditions `PairsCOK n`, `PosOK n`, `∀ p ∈ pairsC n, p.1 < p.2` were discharged by `decide`
for `n = 6, 7, 8` only. This file proves them **for every `n`** (by induction over the colex
recursion of `pairsC`), so the nine-label instances need no `decide`:

* `pairsC_get`, `pairsCOK_all`, `posOK_all`, `lt_of_mem_pairsC_all`;
* general forms of the eight-label lemmas: `testBit_maskC_all`, `adjC_maskC_all`,
  `permN_maskC_all`, `permN_permN_all`, `indepB_iff_all`, `indep_perm_all`, `tbT_all`,
  `adjC_TmC`, `permN_TmC_all`;
* restriction to the first `k` labels: `maskC_mod`, `adjC_mod`, `TmC_mod`, `permN_mod`;
* the kernel-computable restriction map `subMask` with `subMask_TmC`, `subMask_permN`,
  `adjC_permN` (interface L2);
* nine-label instances `pairsCOK9`, `posOK9`, `lt_of_mem_pairsC9`, `tbT9`, `TmC9_mod7`,
  `TmC9_mod8`.

All definitions are the existing ones; nothing is redefined.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L28

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt)
open E128.Seven (pairsC cC maskC adjC pairMask TmC PairsCOK testBit_maskC testBit_maskC'
  adjC_comm adjC_maskC maskC_succ length_pairsC TmC_symm)
open E128.Eight (PosOK permN ext indepB genD cC_succ cC_lt pos_of_get permN_maskC permN_permN
  indepB_iff indep_perm)

/-! ## The colex positions, for every `n` -/

theorem pairsC_succ_lo (n k : ℕ) (hk : k < cC n) :
    (pairsC (n + 1))[k]? = ((pairsC n)[k]?).map fun p => (p.1.castSucc, p.2.castSucc) := by
  rw [pairsC, List.getElem?_append_left (by simpa [length_pairsC] using hk), List.getElem?_map]

theorem pairsC_succ_hi (n i : ℕ) (hi : i < n) :
    (pairsC (n + 1))[cC n + i]? = some ((⟨i, hi⟩ : Fin n).castSucc, Fin.last n) := by
  rw [pairsC, List.getElem?_append_right (by simp [length_pairsC]), List.getElem?_map]
  simp [length_pairsC, hi]

/-- Every entry of `pairsC n` sits at its colex position `cC j + i` and has `i < j`. -/
theorem pairsC_get : ∀ (n k : ℕ) (p : Fin n × Fin n), (pairsC n)[k]? = some p →
    cC p.2.val + p.1.val = k ∧ p.1 < p.2
  | 0, k, p, h => by simp [pairsC] at h
  | n + 1, k, p, h => by
    by_cases hk : k < cC n
    · rw [pairsC_succ_lo n k hk] at h
      rcases hq : (pairsC n)[k]? with _ | q
      · rw [hq] at h; simp at h
      · rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := pairsC_get n k q hq
        exact ⟨by simpa using h1, by simpa using h2⟩
    · have hlen : (pairsC (n + 1)).length = cC n + n := by rw [length_pairsC]; rfl
      have hk2 : k < cC n + n := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨i, rfl⟩ : ∃ i, k = cC n + i := ⟨k - cC n, by omega⟩
      have hi : i < n := by omega
      rw [pairsC_succ_hi n i hi] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨by simp, ?_⟩
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact hi

theorem posOK_all (n : ℕ) : PosOK n := fun k p h => pairsC_get n k.val p h

theorem lt_of_mem_pairsC_all (n : ℕ) : ∀ p ∈ pairsC n, p.1 < p.2 := by
  intro p hp
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  exact (pairsC_get n k p (by rw [List.getElem?_eq_getElem hk, hkp])).2

theorem pairsCOK_all : ∀ n, PairsCOK n
  | 0 => fun i => i.elim0
  | n + 1 => by
    intro i j hij
    by_cases hj : j.val < n
    · have hk : cC j.val + i.val < cC n := cC_lt hij hj
      rw [pairsC_succ_lo n _ hk, pairsCOK_all n ⟨i.val, by omega⟩ ⟨j.val, hj⟩ hij]
      simp
    · have hjl : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
      subst hjl
      have hi : i.val < n := hij
      rw [Fin.val_last, pairsC_succ_hi n i.val hi]
      simp

/-! ## General forms of the phase-5/6 lemmas -/

theorem testBit_maskC_all {n : ℕ} (A : Fin n → Fin n → Bool) {i j : Fin n} (hij : i < j) :
    (maskC n A).testBit (cC j.val + i.val) = A i j :=
  testBit_maskC (pairsCOK_all n) A hij

theorem adjC_maskC_all {n : ℕ} (A : Fin n → Fin n → Bool) (hA : ∀ i j, A i j = A j i)
    {i j : Fin n} (hij : i ≠ j) : adjC (maskC n A) i j = A i j :=
  adjC_maskC (pairsCOK_all n) A hA hij

theorem permN_maskC_all {n : ℕ} (A : Fin n → Fin n → Bool) (hA : ∀ i j, A i j = A j i)
    (σ : Fin n → Fin n) (hσ : Function.Injective σ) :
    permN n (maskC n A) σ = maskC n fun i j => A (σ i) (σ j) :=
  permN_maskC (pairsCOK_all n) (lt_of_mem_pairsC_all n) A hA σ hσ

theorem permN_permN_all {n : ℕ} (m : ℕ) (σ τ : Fin n → Fin n) (hτ : Function.Injective τ) :
    permN n (permN n m σ) τ = permN n m (σ ∘ τ) :=
  permN_permN (pairsCOK_all n) (lt_of_mem_pairsC_all n) m σ τ hτ

theorem indepB_iff_all {n : ℕ} (m S : ℕ) :
    indepB n m S = true ↔ ∀ i j, i < j → j < n → adjC m i j = true → S.testBit i = true →
      S.testBit j = false :=
  indepB_iff (pairsCOK_all n) (posOK_all n) m S

theorem indep_perm_all {n : ℕ} {R S X : ℕ} {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    (hX : ∀ i : Fin n, X.testBit (σ i) = S.testBit i) (hind : indepB n (permN n R σ) S = true) :
    indepB n R X = true :=
  indep_perm (pairsCOK_all n) (posOK_all n) (lt_of_mem_pairsC_all n) hσ hX hind

/-- `adjC` at two equal labels is `false`. -/
theorem adjC_self (m i : ℕ) : adjC m i i = false := by simp [adjC]

/-- A relabelling of any mask is a valid (normalised) mask. -/
theorem permN_id_permN {n : ℕ} (m : ℕ) (σ : Fin n → Fin n) :
    permN n (permN n m σ) (fun i => i) = permN n m σ :=
  permN_permN_all m σ (fun i => i) (fun _ _ h => h)

/-! ## Restriction to the first `k` labels -/

theorem maskC_mod : ∀ (n k : ℕ) (hk : k ≤ n) (A : Fin n → Fin n → Bool),
    maskC n A % 2 ^ cC k = maskC k fun a b => A (Fin.castLE hk a) (Fin.castLE hk b)
  | n, k, hk, A => by
    induction n with
    | zero =>
      have : k = 0 := by omega
      subst this; simp [maskC, pairsC, bitsToNat, cC]
    | succ n ih =>
      rcases Nat.lt_or_ge k (n + 1) with h | h
      · rw [maskC_succ]
        have hm : maskC n (fun i j => A i.castSucc j.castSucc) < 2 ^ cC n := by
          have := bitsToNat_lt ((pairsC n).map fun p => A p.1.castSucc p.2.castSucc)
          rwa [List.length_map, length_pairsC] at this
        have hdvd : 2 ^ cC k ∣ 2 ^ cC n := pow_dvd_pow 2 (E128.Eight.cC_mono (by omega))
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_mul, Nat.zero_mod,
          add_zero, Nat.mod_mod, ih (by omega)]
        rfl
      · have : k = n + 1 := by omega
        subst this
        rw [Nat.mod_eq_of_lt]
        · rfl
        · have := bitsToNat_lt ((pairsC (n + 1)).map fun p => A p.1 p.2)
          rwa [List.length_map, length_pairsC] at this

theorem adjC_mod {m k a b : ℕ} (ha : a < k) (hb : b < k) :
    adjC (m % 2 ^ cC k) a b = adjC m a b := by
  unfold adjC
  by_cases h1 : a < b
  · rw [if_pos h1, if_pos h1, Nat.testBit_mod_two_pow, decide_eq_true (cC_lt h1 hb), Bool.true_and]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : b < a
    · rw [if_pos h2, if_pos h2, Nat.testBit_mod_two_pow, decide_eq_true (cC_lt h2 ha),
        Bool.true_and]
    · rw [if_neg h2, if_neg h2]

/-- Restricting a relabelled mask to the first `k` labels, when the relabelling maps those
labels among themselves. -/
theorem permN_mod {n k : ℕ} (hk : k ≤ n) (m : ℕ) (ρ : Fin n → Fin n) (α : Fin k → Fin k)
    (hρ : ∀ a : Fin k, ρ (Fin.castLE hk a) = Fin.castLE hk (α a)) :
    permN n m ρ % 2 ^ cC k = permN k (m % 2 ^ cC k) α := by
  unfold permN
  rw [maskC_mod n k hk]
  congr 1
  funext a b
  rw [hρ, hρ, Fin.val_castLE, Fin.val_castLE, adjC_mod (α a).isLt (α b).isLt]

/-! ## Samples: bits, keys, relabelling -/

section Sem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tbT_all {n : ℕ} (x : Fin n → V) {i j : Fin n} (hij : i < j) :
    (TmC G n x).testBit (cC j.val + i.val) = decide (G.Adj (x i) (x j)) :=
  testBit_maskC_all _ hij

theorem adjC_TmC {n : ℕ} (x : Fin n → V) {i j : Fin n} (hij : i ≠ j) :
    adjC (TmC G n x) i j = decide (G.Adj (x i) (x j)) :=
  adjC_maskC_all _ (TmC_symm G x) hij

theorem permN_TmC_all {n : ℕ} (x : Fin n → V) (σ : Fin n → Fin n) (hσ : Function.Injective σ) :
    permN n (TmC G n x) σ = TmC G n (x ∘ σ) :=
  permN_maskC_all _ (TmC_symm G x) σ hσ

/-- The root key of the first `k` samples is the low part of the mask. -/
theorem TmC_mod {n k : ℕ} (hk : k ≤ n) (x : Fin n → V) :
    TmC G n x % 2 ^ cC k = TmC G k fun a => x (Fin.castLE hk a) :=
  maskC_mod n k hk _

/-! ### Sub-tuples: a kernel-computable restriction map -/

/-- The mask of the sub-tuple `ι 0, …, ι (k−1)` of the labels of `m` (computable on `ℕ`).
`permN n m σ` is the case `k = n`, `ι = σ` (`permN_eq_subMask`). -/
def subMask (k : ℕ) (ι : Fin k → ℕ) (m : ℕ) : ℕ := maskC k fun a b => adjC m (ι a) (ι b)

theorem permN_eq_subMask (n m : ℕ) (σ : Fin n → Fin n) :
    permN n m σ = subMask n (fun a => (σ a).val) m := rfl

/-- **Restriction commutes with sampling:** the sub-tuple `x ∘ ι` induces `subMask ι (TmC x)`. -/
theorem subMask_TmC {n k : ℕ} (x : Fin n → V) (ι : Fin k → Fin n) (hι : Function.Injective ι) :
    subMask k (fun a => (ι a).val) (TmC G n x) = TmC G k (x ∘ ι) := by
  unfold subMask TmC
  congr 1
  funext a b
  by_cases hab : a = b
  · subst hab; simp [adjC_self]
  · exact adjC_TmC G x (hι.ne hab)

end Sem

/-- Restriction of a relabelled mask: `subMask ι (σ·m) = subMask (σ ∘ ι) m`. -/
theorem subMask_permN {n k : ℕ} (m : ℕ) (σ : Fin n → Fin n)
    (ι : Fin k → Fin n) (hι : Function.Injective ι) :
    subMask k (fun a => (ι a).val) (permN n m σ) = subMask k (fun a => (σ (ι a)).val) m := by
  unfold subMask
  congr 1
  funext a b
  by_cases hab : a = b
  · subst hab; simp [adjC_self]
  · exact adjC_maskC_all _ (fun i j => adjC_comm m _ _) (hι.ne hab)

/-- `adjC` of a relabelled mask (any two distinct labels). -/
theorem adjC_permN {n : ℕ} (m : ℕ) (σ : Fin n → Fin n) {i j : Fin n} (hij : i ≠ j) :
    adjC (permN n m σ) i j = adjC m (σ i) (σ j) :=
  adjC_maskC_all _ (fun _ _ => adjC_comm m _ _) hij

/-! ## Nine-label instances (no `decide`) -/

theorem pairsCOK9 : PairsCOK 9 := pairsCOK_all 9
theorem posOK9 : PosOK 9 := posOK_all 9
theorem lt_of_mem_pairsC9 : ∀ p ∈ pairsC 9, p.1 < p.2 := lt_of_mem_pairsC_all 9

theorem cC7 : cC 7 = 21 := rfl
theorem cC8 : cC 8 = 28 := rfl
theorem cC9 : cC 9 = 36 := rfl

section Sem9

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bit reading on nine labels: `x_i ∼ x_j` is bit `k = cC j + i`. -/
theorem tbT9 (x : Fin 9 → V) (i j : Fin 9) (hij : i < j) (k : ℕ) (hk : cC j.val + i.val = k) :
    (TmC G 9 x).testBit k = decide (G.Adj (x i) (x j)) := by
  subst hk; exact tbT_all G x hij

/-- The seven-root key (labels `0–6`) of nine samples: bits `0–20` (`cC7 : cC 7 = 21`). -/
theorem TmC9_mod7 (x : Fin 9 → V) :
    TmC G 9 x % 2 ^ cC 7 = TmC G 7 fun a => x (Fin.castLE (by norm_num) a) :=
  TmC_mod G (by norm_num) x

/-- The eight-label part (labels `0–7`) of nine samples: bits `0–27` (`cC8 : cC 8 = 28`). -/
theorem TmC9_mod8 (x : Fin 9 → V) :
    TmC G 9 x % 2 ^ cC 8 = TmC G 8 fun a => x (Fin.castLE (by norm_num) a) :=
  TmC_mod G (by norm_num) x

end Sem9

end E128.L28
