import E128.SixLabel

/-!
# Phase 5, U1b: seven-label certificates with general cell unions (note 193)

Five roots `x₀, …, x₄` and two test vertices `x₅, x₆`, seven i.i.d. samples from `w`. A cut row
uses the set `A = {v : cell(v) ∈ cells}`, `cell(v) = Σ_{i<5} [x_i ∼ v] 2^i`: an arbitrary union of
adjacency cells relative to the roots. This file proves, for an arbitrary certificate (`Cert7`)
and orbit table (`Tab7`), "the finite checks pass ⟹ `D ≤ d₀` implies `β ≤ 1/50`"
(`cert7_sound`). The certificate of note 193 is checked in `Cert019165.lean`.

**Encoding (colexicographic).** A labelled graph on `n` labels is a mask; the pair `(i, j)`,
`i < j`, is bit `cC j + i`, `cC j = j(j−1)/2` (`pairsC`, `maskC`). On seven labels the roots occupy
bits `0–9`, the pairs (root, `x₅`) bits `10–14`, (root, `x₆`) bits `15–19`, and `x₅x₆` bit `20`,
so every quantity of a row or a square is a bit field (`fld`).

**Integer form.** All values are scaled by `Q > 0`: a row stores the eight integers
`Q·λ·L_{s,z}(U, V, e)` (`convOK7` checks them against `lowQ` exactly), a square stores a multiplier
`c ∈ ℕ` and a packed integer table `F`, and contributes `c·F(key(B₁))·F(key(B₂))`, where both keys
are the same function of (roots, block). Soundness does not depend on what `F` is.

**Proof of `cert7_sound`** (note 193 §2.1; Round2.md Q4; referee note 80 §1):
* every triangle-free labelled graph on 7 labels occurs in `genC 7` (`TmC_mem_genC7`; `genC`
  adds one vertex at a time with an independent neighbourhood), and `genC 7` has no repetitions
  (`genC_nodup`);
* `genC 7` is cut into 64 blocks by the neighbourhood of `x₆`; block `S` carries a packed list of
  codes `(k, σ)`, one per mask (`blkOK`), and is cut into `J_S` pieces of length `P`. For each
  piece (`pieceOK`) every code satisfies `m = σ·rep_k`, so `P(m) = P(rep_k)` (exchangeability,
  `PmC_perm`), and the orbit sums of `Q·Φ − 1` equal given literals; `finOK` checks that every
  orbit total is `≥ 0`. Hence `E[QΦ] ≥ 1` (`avg7_ge`);
* if `β > 1/50` and `D ≤ d₀`, then `E[QΦ] ≤ 0` (`exp_Phi7_nonpos`): rows by `inner_flag` and
  `Lval_neg` of `SixLabel.lean`, squares by conditional independence of the blocks.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.Seven

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt lowQ lowR lowQ_cast b2q b2q_cast tauQ
  Lval inner_flag Lval_neg sum_cons_split sq_two sq_four sq_six sum_list_swap list_sum_ind
  list_regroup list_sum_nonpos list_sum_nonneg)

/-! ## Colexicographic masks -/

/-- The pairs `(i, j)`, `i < j`, of `Fin n` in colexicographic order. -/
def pairsC : (n : ℕ) → List (Fin n × Fin n)
  | 0 => []
  | n + 1 => (pairsC n).map (fun p => (p.1.castSucc, p.2.castSucc)) ++
      (List.finRange n).map fun i => (i.castSucc, Fin.last n)

/-- `cC n = n(n−1)/2`. -/
def cC : ℕ → ℕ
  | 0 => 0
  | n + 1 => cC n + n

theorem length_pairsC (n : ℕ) : (pairsC n).length = cC n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairsC, cC, ih]

/-- The mask of a labelled graph given by its adjacency function. -/
def maskC (n : ℕ) (A : Fin n → Fin n → Bool) : ℕ := bitsToNat ((pairsC n).map fun p => A p.1 p.2)

theorem bitsToNat_append (l1 l2 : List Bool) :
    bitsToNat (l1 ++ l2) = bitsToNat l1 + 2 ^ l1.length * bitsToNat l2 := by
  induction l1 with
  | nil => simp [bitsToNat]
  | cons b l ih => simp only [List.cons_append, bitsToNat, ih, List.length_cons, pow_succ]; ring

theorem maskC_succ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → Bool) :
    maskC (n + 1) A = maskC n (fun i j => A i.castSucc j.castSucc) +
      2 ^ cC n * bitsToNat ((List.finRange n).map fun i => A i.castSucc (Fin.last n)) := by
  unfold maskC
  rw [pairsC, List.map_append, List.map_map, List.map_map, bitsToNat_append, List.length_map,
    length_pairsC]
  rfl

theorem testBit_maskC' (n : ℕ) (A : Fin n → Fin n → Bool) (k : ℕ) :
    (maskC n A).testBit k = ((pairsC n)[k]?.map fun p => A p.1 p.2).getD false := by
  rw [maskC, testBit_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- Pair `(i, j)` sits at position `cC j + i`. -/
def PairsCOK (n : ℕ) : Prop := ∀ i j : Fin n, i < j → (pairsC n)[cC j.val + i.val]? = some (i, j)

instance (n : ℕ) : Decidable (PairsCOK n) := by unfold PairsCOK; infer_instance

theorem pairsCOK7 : PairsCOK 7 := by decide

theorem lt_of_mem_pairsC7 : ∀ p ∈ pairsC 7, p.1 < p.2 := by decide

theorem testBit_maskC {n : ℕ} (hn : PairsCOK n) (A : Fin n → Fin n → Bool) {i j : Fin n}
    (hij : i < j) : (maskC n A).testBit (cC j.val + i.val) = A i j := by
  rw [testBit_maskC', hn i j hij]
  rfl

/-- Adjacency of labels `i`, `j` in the mask `m`. -/
def adjC (m i j : ℕ) : Bool :=
  if i < j then m.testBit (cC j + i) else if j < i then m.testBit (cC i + j) else false

theorem adjC_comm (m i j : ℕ) : adjC m i j = adjC m j i := by
  unfold adjC
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le]

theorem adjC_maskC {n : ℕ} (hn : PairsCOK n) (A : Fin n → Fin n → Bool)
    (hA : ∀ i j, A i j = A j i) {i j : Fin n} (hij : i ≠ j) :
    adjC (maskC n A) i j = A i j := by
  unfold adjC
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos (Fin.lt_def.1 h)]; exact testBit_maskC hn A h
  · exact absurd h hij
  · rw [if_neg (not_lt.2 (Fin.le_def.1 h.le)), if_pos (Fin.lt_def.1 h), testBit_maskC hn A h, hA]

/-- Relabelling: `(σ·m)` has `i ∼ j` iff `σ i ∼ σ j` in `m`. -/
def permC (m : ℕ) (σ : Fin 7 → Fin 7) : ℕ := maskC 7 fun i j => adjC m (σ i) (σ j)

theorem permC_maskC (A : Fin 7 → Fin 7 → Bool) (hA : ∀ i j, A i j = A j i)
    (σ : Fin 7 → Fin 7) (hσ : Function.Injective σ) :
    permC (maskC 7 A) σ = maskC 7 fun i j => A (σ i) (σ j) := by
  unfold permC maskC
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact adjC_maskC pairsCOK7 A hA (hσ.ne (lt_of_mem_pairsC7 p hp).ne)

theorem permC_permC (m : ℕ) (σ τ : Fin 7 → Fin 7) (hτ : Function.Injective τ) :
    permC (permC m σ) τ = permC m (σ ∘ τ) :=
  permC_maskC _ (fun i j => adjC_comm m (σ i) (σ j)) τ hτ

/-- A map `Fin 7 → Fin 7` coded in base 7. -/
def decodeP7 (c : ℕ) : Fin 7 → Fin 7 := fun i => ⟨c / 7 ^ i.val % 7, Nat.mod_lt _ (by norm_num)⟩

def permOK7 (c : ℕ) : Bool :=
  (List.finRange 7).all fun a => (List.finRange 7).all fun b =>
    a == b || decodeP7 c a != decodeP7 c b

theorem permOK7_inj {c : ℕ} (h : permOK7 c = true) : Function.Injective (decodeP7 c) := by
  intro a b hab
  simp only [permOK7, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h a b with h | h
  · exact h
  · exact absurd hab h

/-- Bit field: bits `a, …, a+b−1` of `m`. -/
def fld (a b m : ℕ) : ℕ := m / 2 ^ a % 2 ^ b

theorem fld_bits (a b m : ℕ) :
    fld a b m = bitsToNat ((List.range b).map fun i => m.testBit (a + i)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fld, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_bitsToNat,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < b
  · simp [h, List.getElem?_range h, Nat.add_comm]
  · have h' : (List.range b)[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp [h, h']

/-! ## Generating the triangle-free labelled graphs -/

/-- The pairs inside `S` (a set of labels `< n`), as a mask. -/
def pairMask (n S : ℕ) : ℕ := maskC n fun i j => S.testBit i && S.testBit j

/-- Labelled triangle-free graphs on `n` labels: add vertex `n` with an independent
neighbourhood `S`. -/
def genC : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (List.range (2 ^ n)).flatMap fun S =>
      ((genC n).filter fun m => m &&& pairMask n S == 0).map fun m => m + 2 ^ cC n * S

theorem bitsToNat_ofFn_testBit {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (bitsToNat ((List.finRange n).map f)).testBit i = f i := by
  rw [testBit_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp)]
  simp

theorem genC_lt : ∀ n, ∀ m ∈ genC n, m < 2 ^ cC n
  | 0, m, hm => by simp [genC] at hm; simp [hm, cC]
  | n + 1, m, hm => by
    rw [genC] at hm
    obtain ⟨S, hS, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    have h1 := genC_lt n m' (List.mem_filter.1 hm').1
    have h2 : S < 2 ^ n := List.mem_range.1 hS
    rw [cC, pow_add]
    calc m' + 2 ^ cC n * S < 2 ^ cC n + 2 ^ cC n * S := Nat.add_lt_add_right h1 _
      _ = 2 ^ cC n * (S + 1) := by ring
      _ ≤ 2 ^ cC n * 2 ^ n := Nat.mul_le_mul_left _ h2

theorem genC_nodup : ∀ n, (genC n).Nodup
  | 0 => by simp [genC]
  | n + 1 => by
    rw [genC, List.nodup_flatMap]
    refine ⟨fun S _ => List.Nodup.map (fun a b h => Nat.add_right_cancel h)
      ((genC_nodup n).filter _), ?_⟩
    refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun a _ b _ hab => ?_
    intro x hxa hxb
    obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨mb, hmb, hx⟩ := List.mem_map.1 hxb
    have ha := genC_lt n ma (List.mem_filter.1 hma).1
    have hb := genC_lt n mb (List.mem_filter.1 hmb).1
    have hpos : 0 < 2 ^ cC n := by positivity
    have e1 : (ma + 2 ^ cC n * a) / 2 ^ cC n = a := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add]
    have e2 : (mb + 2 ^ cC n * b) / 2 ^ cC n = b := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
    exact hab (e1.symm.trans (hx ▸ e2))

/-- The block of `genC 7` in which `x₆` has neighbourhood `S`. -/
def blk (S : ℕ) : List ℕ :=
  ((genC 6).filter fun m => m &&& pairMask 6 S == 0).map fun m => m + 2 ^ 15 * S

theorem genC7_eq : genC 7 = (List.range 64).flatMap blk := (genC.eq_2 6).trans rfl

section Sem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The mask of the labelled graph induced by the samples `x 0, …, x (n−1)`. -/
def TmC (n : ℕ) (x : Fin n → V) : ℕ := maskC n fun i j => decide (G.Adj (x i) (x j))

theorem TmC_symm {n : ℕ} (x : Fin n → V) (i j : Fin n) :
    decide (G.Adj (x i) (x j)) = decide (G.Adj (x j) (x i)) := by
  simp only [G.adj_comm]

theorem TmC_succ_mem (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (n : ℕ)
    (ih : ∀ y : Fin n → V, TmC G n y ∈ genC n) (x : Fin (n + 1) → V) :
    TmC G (n + 1) x ∈ genC (n + 1) := by
  have hT : TmC G (n + 1) x = TmC G n (fun i => x i.castSucc) + 2 ^ cC n *
      bitsToNat ((List.finRange n).map fun i => decide (G.Adj (x i.castSucc) (x (Fin.last n)))) := by
    unfold TmC; rw [maskC_succ]
  have hSb : ∀ i : Fin n, (bitsToNat ((List.finRange n).map fun i =>
      decide (G.Adj (x i.castSucc) (x (Fin.last n))))).testBit i =
        decide (G.Adj (x i.castSucc) (x (Fin.last n))) := fun i => bitsToNat_ofFn_testBit _ i
  have hSlt : bitsToNat ((List.finRange n).map fun i =>
      decide (G.Adj (x i.castSucc) (x (Fin.last n)))) < 2 ^ n := by
    simpa using bitsToNat_lt ((List.finRange n).map fun i =>
      decide (G.Adj (x i.castSucc) (x (Fin.last n))))
  obtain ⟨S, hS⟩ : ∃ S, S = bitsToNat ((List.finRange n).map fun i =>
      decide (G.Adj (x i.castSucc) (x (Fin.last n)))) := ⟨_, rfl⟩
  rw [← hS] at hT hSb hSlt
  have hind : (TmC G n (fun i => x i.castSucc) &&& pairMask n S == 0) = true := by
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, Nat.zero_testBit, TmC, pairMask, testBit_maskC', testBit_maskC']
    rcases h : (pairsC n)[k]? with _ | ⟨i, j⟩
    · rfl
    · simp only [Option.map_some, Option.getD_some, hSb]
      by_contra hc
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact htf _ _ _ hc.1 hc.2.2 hc.2.1
  rw [hT, genC]
  exact List.mem_flatMap.2 ⟨S, List.mem_range.2 hSlt,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ih _, hind⟩, rfl⟩⟩

/-- **Completeness:** every seven samples induce a mask in `genC 7`. -/
theorem TmC_mem_genC7 (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (x : Fin 7 → V) :
    TmC G 7 x ∈ genC 7 := by
  have h0 : ∀ y : Fin 0 → V, TmC G 0 y ∈ genC 0 := fun y => by
    show maskC 0 _ ∈ [0]; simp [maskC, pairsC, bitsToNat]
  have h1 := TmC_succ_mem G htf 0 h0
  have h2 := TmC_succ_mem G htf 1 h1
  have h3 := TmC_succ_mem G htf 2 h2
  have h4 := TmC_succ_mem G htf 3 h3
  have h5 := TmC_succ_mem G htf 4 h4
  have h6 := TmC_succ_mem G htf 5 h5
  exact TmC_succ_mem G htf 6 h6 x

theorem permC_TmC (x : Fin 7 → V) (σ : Fin 7 → Fin 7) (hσ : Function.Injective σ) :
    permC (TmC G 7 x) σ = TmC G 7 (x ∘ σ) :=
  permC_maskC _ (TmC_symm G x) σ hσ

/-- Bit reading: `x_i ∼ x_j` is bit `k = cC j + i`. -/
theorem tbT (x : Fin 7 → V) (i j : Fin 7) (hij : i < j) (k : ℕ) (hk : cC j.val + i.val = k) :
    (TmC G 7 x).testBit k = decide (G.Adj (x i) (x j)) := by
  subst hk; exact testBit_maskC pairsCOK7 _ hij

/-! ### Probability of a labelled graph and exchangeability -/

noncomputable def mu7 (w : V → ℝ) (x : Fin 7 → V) : ℝ := ∏ i, w (x i)

noncomputable def PmC (w : V → ℝ) (m : ℕ) : ℝ :=
  ∑ x : Fin 7 → V, mu7 w x * (if TmC G 7 x = m then 1 else 0)

theorem mu7_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (x : Fin 7 → V) : 0 ≤ mu7 w x :=
  prod_nonneg fun i _ => hw _

theorem PmC_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (m : ℕ) : 0 ≤ PmC G w m :=
  sum_nonneg fun x _ => mul_nonneg (mu7_nonneg hw x) (by split_ifs <;> norm_num)

theorem sum_mu7 {w : V → ℝ} (hw1 : ∑ v, w v = 1) : ∑ x : Fin 7 → V, mu7 w x = 1 := by
  unfold mu7
  rw [← Fintype.prod_sum (fun (_ : Fin 7) (v : V) => w v)]
  simp [hw1]

/-- **Exchangeability.** -/
theorem PmC_perm (w : V → ℝ) {R : ℕ} (hR : permC R (fun i => i) = R) {σ : Fin 7 → Fin 7}
    (hσ : Function.Injective σ) : PmC G w (permC R σ) = PmC G w R := by
  set e : Equiv.Perm (Fin 7) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have hse : ∀ i, σ (e.symm i) = i := fun i => e.apply_symm_apply i
  have hes : ∀ i, e.symm (σ i) = i := fun i => e.symm_apply_apply i
  let E : (Fin 7 → V) ≃ (Fin 7 → V) :=
    { toFun := fun y => y ∘ σ
      invFun := fun y => y ∘ e.symm
      left_inv := fun y => by funext i; simp [hse]
      right_inv := fun y => by funext i; simp [hes] }
  unfold PmC
  rw [← E.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have hmu : mu7 w (E y) = mu7 w y := Equiv.prod_comp e (fun i => w (y i))
  have hT : TmC G 7 (E y) = permC (TmC G 7 y) σ := (permC_TmC G y σ hσ).symm
  rw [hmu, hT]
  have hiff : permC (TmC G 7 y) σ = permC R σ ↔ TmC G 7 y = R := by
    constructor
    · intro h
      have h2 : permC (permC (TmC G 7 y) σ) e.symm = permC (permC R σ) e.symm := by rw [h]
      rw [permC_permC _ σ e.symm e.symm.injective, permC_permC _ σ e.symm e.symm.injective] at h2
      have hid : σ ∘ e.symm = fun i => i := funext hse
      rw [hid, hR, permC_TmC G y (fun i => i) (fun a b h => h)] at h2
      exact h2
    · rintro rfl; rfl
  simp only [hiff]

end Sem

/-! ## Certificates (integer form) -/

/-- A cut row: root key `rkey` (the colex mask of the five roots), allowed cells (bit `c` of
`cells` set iff cell `c` is in the union), orientation `pos` (`s = +1`), `z > 0`, `λ ≥ 0`, and the
eight values `Q·λ·L(U, V, e)` at index `4U + 2V + e`. -/
structure Row7 where
  rkey : ℕ
  cells : ℕ
  pos : Bool
  z : ℚ
  lam : ℚ
  vals : List ℤ

/-- A square: shape `0, 1, 2` (any other value is read as `2`) for `r = 1, 3, 5` roots, root key,
multiplier `c`, packed integer table `tab` (field width `W`, offset `OFF`). -/
structure Sq7 where
  shape : ℕ
  rkey : ℕ
  c : ℕ
  tab : ℕ

structure Cert7 where
  d0 : ℚ
  Q : ℚ
  W : ℕ
  OFF : ℕ
  rows : List Row7
  sqs : List Sq7

/-- Bits as a little-endian number. -/
def bnum (l : List Bool) : ℕ := bitsToNat l

def rkey5 (m : ℕ) : ℕ := fld 0 10 m
def rkey3 (m : ℕ) : ℕ := fld 0 3 m
def cell5 (m : ℕ) : ℕ := fld 10 5 m
def cell6 (m : ℕ) : ℕ := fld 15 5 m
def key3a (m : ℕ) : ℕ := fld 3 7 m
def key3b (m : ℕ) : ℕ := bnum [m.testBit 10, m.testBit 11, m.testBit 12, m.testBit 15,
  m.testBit 16, m.testBit 17, m.testBit 20]
def key1a (m : ℕ) : ℕ := fld 0 6 m
def key1b (m : ℕ) : ℕ := bnum [m.testBit 6, m.testBit 10, m.testBit 14, m.testBit 15,
  m.testBit 19, m.testBit 20]

def idx3 (b1 b2 b3 : Bool) : ℕ :=
  (if b1 then 4 else 0) + (if b2 then 2 else 0) + (if b3 then 1 else 0)

def rowVal (r : Row7) (m : ℕ) : ℤ :=
  if rkey5 m = r.rkey then
    r.vals.getD (idx3 (r.cells.testBit (cell5 m)) (r.cells.testBit (cell6 m)) (m.testBit 20)) 0
  else 0

def look (C : Cert7) (q : Sq7) (k : ℕ) : ℤ := ((q.tab / 2 ^ (C.W * k) % 2 ^ C.W : ℕ) : ℤ) - C.OFF

def sqVal (C : Cert7) (q : Sq7) (m : ℕ) : ℤ :=
  if q.shape = 0 then (q.c : ℤ) * look C q (key1a m) * look C q (key1b m)
  else if q.shape = 1 then
    (if rkey3 m = q.rkey then (q.c : ℤ) * look C q (key3a m) * look C q (key3b m) else 0)
  else (if rkey5 m = q.rkey then (q.c : ℤ) * look C q (cell5 m) * look C q (cell6 m) else 0)

/-- `Q·Φ(m)`. -/
def PhiI (C : Cert7) (m : ℕ) : ℤ :=
  (C.rows.map fun r => rowVal r m).sum - (C.sqs.map fun q => sqVal C q m).sum

/-- Row values agree with `Q·λ·L`; `τ ≤ d₀`, `Q > 0`, `λ ≥ 0`, `z > 0`. -/
def convOK7 (C : Cert7) : Bool :=
  decide (tauQ ≤ C.d0) && decide (0 < C.Q) &&
    C.rows.all fun r => decide (0 ≤ r.lam) && decide (0 < r.z) &&
      [false, true].all fun b1 => [false, true].all fun b2 => [false, true].all fun b3 =>
        decide (((r.vals.getD (idx3 b1 b2 b3) 0 : ℤ) : ℚ) =
          C.Q * r.lam * lowQ C.d0 r.z r.pos (b2q b1) (b2q b2) (b2q b3))

/-! ## The orbit table -/

/-- Representatives, piece length `P`, number of pieces `J` of each block, number of codes and
packed codes (27 bits each: `k + 128·σ`) per block, and the orbit sums of every piece. -/
structure Tab7 where
  reps : List ℕ
  P : ℕ
  J : List ℕ
  cnt : List ℕ
  cds : List ℕ
  sums : List (List (List ℤ))

def kOf (c : ℕ) : ℕ := c % 128
def sOf (c : ℕ) : ℕ := c / 128

def codesOf (T : Tab7) (S : ℕ) : List ℕ :=
  (List.range (T.cnt.getD S 0)).map fun i => T.cds.getD S 0 / 2 ^ (27 * i) % 2 ^ 27

def paired (T : Tab7) (S : ℕ) : List (ℕ × ℕ) := (blk S).zip (codesOf T S)

def piece (T : Tab7) (S j : ℕ) : List (ℕ × ℕ) := ((paired T S).drop (T.P * j)).take T.P

def Ent (T : Tab7) : List (ℕ × ℕ) := (List.range 64).flatMap (paired T)

/-- Same length (tail recursive). -/
def sameLen {α β : Type} : List α → List β → Bool
  | [], [] => true
  | _ :: l1, _ :: l2 => sameLen l1 l2
  | _, _ => false

theorem length_eq_of_sameLen {α β : Type} :
    ∀ (l1 : List α) (l2 : List β), sameLen l1 l2 = true → l1.length = l2.length
  | [], [], _ => rfl
  | _ :: l1, _ :: l2, h => by simp [length_eq_of_sameLen l1 l2 h]
  | [], _ :: _, h => by simp [sameLen] at h
  | _ :: _, [], h => by simp [sameLen] at h

def entOK (reps : List ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all fun e => decide (kOf e.2 < reps.length) && permOK7 (sOf e.2) &&
    permC (reps.getD (kOf e.2) 0) (decodeP7 (sOf e.2)) == e.1

/-- Block `S`: one code per mask, at most `P·J` masks. -/
def blkOK (T : Tab7) (S : ℕ) : Bool :=
  sameLen (blk S) (codesOf T S) && ((paired T S).drop (T.P * (T.J.getD S 0))).isEmpty

/-- Adds `x` at position `i`. -/
def addAt : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | a :: l, 0, x => (a + x) :: l
  | a :: l, i + 1, x => a :: addAt l i x

/-- The orbit sums of `Q·Φ − 1` over a list of (mask, code) pairs. -/
def accum (C : Cert7) (n : ℕ) : List (ℕ × ℕ) → List ℤ
  | [] => List.replicate n 0
  | e :: L => addAt (accum C n L) (kOf e.2) (PhiI C e.1 - 1)

def sumAt (T : Tab7) (S j : ℕ) : List ℤ := (T.sums.getD S []).getD j []

/-- Piece `j` of block `S`: every code valid, and the orbit sums are the given literals. -/
def pieceOK (C : Cert7) (T : Tab7) (S j : ℕ) : Bool :=
  entOK T.reps (piece T S j) && accum C T.reps.length (piece T S j) == sumAt T S j

def repsOK (reps : List ℕ) : Bool := reps.all fun R => permC R (fun i => i) == R

/-- Componentwise sum (the shorter list is padded with zeros). -/
def vadd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: vadd a b

/-- The sum of all piece literals. -/
def tot (T : Tab7) : List ℤ :=
  ((List.range 64).flatMap fun S => (List.range (T.J.getD S 0)).map fun j => sumAt T S j).foldr vadd []

/-- Representatives are normalised, and every orbit total is `≥ 0`. -/
def finOK (T : Tab7) : Bool :=
  repsOK T.reps && (List.range T.reps.length).all fun k => decide (0 ≤ (tot T).getD k 0)

theorem getD_vadd : ∀ (a b : List ℤ) (k : ℕ), (vadd a b).getD k 0 = a.getD k 0 + b.getD k 0
  | [], b, k => by simp [vadd]
  | x :: a, [], k => by simp [vadd]
  | x :: a, y :: b, 0 => by simp [vadd]
  | x :: a, y :: b, k + 1 => by
    rw [vadd, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_vadd a b k

theorem foldr_vadd_getD (k : ℕ) :
    ∀ L : List (List ℤ), (L.foldr vadd []).getD k 0 = (L.map fun l => l.getD k 0).sum
  | [] => by simp
  | l :: L => by rw [List.foldr_cons, getD_vadd, foldr_vadd_getD k L]; simp

theorem flatMap_map_sum {β : Type*} (f : β → ℤ) (g : ℕ → List β) :
    ∀ Ss : List ℕ, ((Ss.flatMap g).map f).sum = (Ss.map fun S => ((g S).map f).sum).sum
  | [] => by simp
  | S :: Ss => by rw [List.flatMap_cons, List.map_append, List.sum_append, flatMap_map_sum f g Ss]; simp

theorem tot_getD (T : Tab7) (k : ℕ) : (tot T).getD k 0 = ((List.range 64).map fun S =>
    ((List.range (T.J.getD S 0)).map fun j => (sumAt T S j).getD k 0).sum).sum := by
  rw [tot, foldr_vadd_getD, flatMap_map_sum]
  simp only [List.map_map, Function.comp_def]

/-! ### Orbit sums -/

/-- The orbit-`k` sum of `Q·Φ − 1`. -/
def osum (C : Cert7) (L : List (ℕ × ℕ)) (k : ℕ) : ℤ :=
  ((L.filter fun e => kOf e.2 == k).map fun e => PhiI C e.1 - 1).sum

theorem length_addAt : ∀ (l : List ℤ) (i : ℕ) (x : ℤ), (addAt l i x).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, x => by simp [addAt, length_addAt l i x]

theorem getD_addAt : ∀ (l : List ℤ) (i : ℕ) (x : ℤ) (k : ℕ), k < l.length →
    (addAt l i x).getD k 0 = l.getD k 0 + if i = k then x else 0
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | a :: l, 0, x, 0, _ => by simp [addAt]
  | a :: l, 0, x, k + 1, _ => by simp [addAt]
  | a :: l, i + 1, x, 0, _ => by simp [addAt]
  | a :: l, i + 1, x, k + 1, hk => by
      simp only [addAt, List.getD_cons_succ]
      rw [getD_addAt l i x k (by simpa using hk)]
      simp

theorem length_accum (C : Cert7) (n : ℕ) : ∀ L, (accum C n L).length = n
  | [] => by simp [accum]
  | e :: L => by rw [accum, length_addAt, length_accum C n L]

theorem accum_getD (C : Cert7) (n k : ℕ) (hk : k < n) :
    ∀ L, (accum C n L).getD k 0 = osum C L k
  | [] => by simp [accum, osum, hk]
  | e :: L => by
    rw [accum, getD_addAt _ _ _ _ (by rw [length_accum]; exact hk), accum_getD C n k hk L]
    by_cases h : kOf e.2 = k
    · simp [osum, h, add_comm]
    · simp [osum, h]

theorem osum_append (C : Cert7) (L1 L2 : List (ℕ × ℕ)) (k : ℕ) :
    osum C (L1 ++ L2) k = osum C L1 k + osum C L2 k := by
  simp [osum, List.filter_append]

theorem osum_flatMap (C : Cert7) (g : ℕ → List (ℕ × ℕ)) (k : ℕ) :
    ∀ Ss : List ℕ, osum C (Ss.flatMap g) k = (Ss.map fun S => osum C (g S) k).sum
  | [] => by simp [osum]
  | S :: Ss => by rw [List.flatMap_cons, osum_append, osum_flatMap C g k Ss]; simp

theorem osum_split (C : Cert7) (L : List (ℕ × ℕ)) (P k : ℕ) :
    ∀ J, osum C L k = ((List.range J).map fun j => osum C ((L.drop (P * j)).take P) k).sum +
      osum C (L.drop (P * J)) k
  | 0 => by simp
  | J + 1 => by
    rw [osum_split C L P k J, List.range_succ, List.map_append, List.sum_append]
    have h := List.take_append_drop P (L.drop (P * J))
    rw [List.drop_drop] at h
    rw [← h, osum_append, show P * J + P = P * (J + 1) by ring]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

theorem all_split {α : Type*} (p : α → Bool) (L : List α) (P : ℕ) :
    ∀ J, (∀ j < J, ((L.drop (P * j)).take P).all p = true) → (L.drop (P * J)).all p = true →
      L.all p = true
  | 0, _, h => by simpa using h
  | J + 1, hj, h => by
    refine all_split p L P J (fun j hj' => hj j (by omega)) ?_
    rw [← List.take_append_drop P (L.drop (P * J)), List.all_append, Bool.and_eq_true]
    refine ⟨hj J (by omega), ?_⟩
    rw [List.drop_drop, show P * J + P = P * (J + 1) by ring]
    exact h

theorem cast_osum (C : Cert7) (L : List (ℕ × ℕ)) (k : ℕ) :
    ((L.filter fun e => kOf e.2 == k).map fun e => (PhiI C e.1 : ℝ) - 1).sum =
      ((osum C L k : ℤ) : ℝ) := by
  unfold osum
  generalize L.filter (fun e => kOf e.2 == k) = K
  induction K with
  | nil => simp
  | cons e K ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

/-! ## The averaging step -/

section Avg

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem map_fst_Ent {T : Tab7} (hblk : ∀ S < 64, blkOK T S = true) :
    (Ent T).map Prod.fst = genC 7 := by
  rw [genC7_eq, Ent]
  have key : ∀ Ss : List ℕ, (∀ S ∈ Ss, S < 64) →
      (Ss.flatMap (paired T)).map Prod.fst = Ss.flatMap blk := by
    intro Ss
    induction Ss with
    | nil => simp
    | cons S Ss ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append,
        ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS')]
      congr 1
      have hb := hblk S (h S (List.mem_cons_self ..))
      simp only [blkOK, Bool.and_eq_true] at hb
      exact List.map_fst_zip (length_eq_of_sameLen _ _ hb.1).le
  exact key _ fun S hS => List.mem_range.1 hS

theorem ent_valid {C : Cert7} {T : Tab7} (hblk : ∀ S < 64, blkOK T S = true)
    (hpc : ∀ S < 64, ∀ j < T.J.getD S 0, pieceOK C T S j = true) {e : ℕ × ℕ} (he : e ∈ Ent T) :
    kOf e.2 < T.reps.length ∧ permOK7 (sOf e.2) = true ∧
      permC (T.reps.getD (kOf e.2) 0) (decodeP7 (sOf e.2)) = e.1 := by
  obtain ⟨S, hS, he⟩ := List.mem_flatMap.1 he
  have hS' := List.mem_range.1 hS
  have hb := hblk S hS'
  simp only [blkOK, Bool.and_eq_true, List.isEmpty_iff] at hb
  have hall : entOK T.reps (paired T S) = true := by
    refine all_split _ (paired T S) T.P (T.J.getD S 0) (fun j hj => ?_) (by rw [hb.2]; rfl)
    have hp := hpc S hS' j hj
    simp only [pieceOK, Bool.and_eq_true] at hp
    exact hp.1
  simp only [entOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  exact ⟨(hall e he).1.1, (hall e he).1.2, (hall e he).2⟩

theorem osum_Ent {C : Cert7} {T : Tab7} (hblk : ∀ S < 64, blkOK T S = true)
    (hpc : ∀ S < 64, ∀ j < T.J.getD S 0, pieceOK C T S j = true) {k : ℕ} (hk : k < T.reps.length) :
    osum C (Ent T) k = ((List.range 64).map fun S =>
      ((List.range (T.J.getD S 0)).map fun j => (sumAt T S j).getD k 0).sum).sum := by
  rw [Ent, osum_flatMap]
  congr 1
  refine List.map_congr_left fun S hS => ?_
  have hS' := List.mem_range.1 hS
  have hb := hblk S hS'
  simp only [blkOK, Bool.and_eq_true, List.isEmpty_iff] at hb
  rw [osum_split C (paired T S) T.P k (T.J.getD S 0), hb.2]
  simp only [osum, List.filter_nil, List.map_nil, List.sum_nil, add_zero]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hp := hpc S hS' j (List.mem_range.1 hj)
  simp only [pieceOK, Bool.and_eq_true, beq_iff_eq] at hp
  rw [← hp.2, accum_getD C _ k hk]
  rfl

theorem avg7_ge {C : Cert7} {T : Tab7} (hblk : ∀ S < 64, blkOK T S = true)
    (hpc : ∀ S < 64, ∀ j < T.J.getD S 0, pieceOK C T S j = true) (hfin : finOK T = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) :
    (1 : ℝ) ≤ ∑ x : Fin 7 → V, mu7 w x * (PhiI C (TmC G 7 x) : ℝ) := by
  have hfin' := hfin
  simp only [finOK, repsOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at hfin'
  obtain ⟨hreps, hsum⟩ := hfin'
  simp only [tot_getD] at hsum
  have hE := map_fst_Ent hblk
  have hMnd : ((Ent T).map Prod.fst).Nodup := by rw [hE]; exact genC_nodup 7
  have hmem : ∀ x : Fin 7 → V, TmC G 7 x ∈ (Ent T).map Prod.fst := fun x => by
    rw [hE]; exact TmC_mem_genC7 G htf x
  have hexp : ∀ F : ℕ → ℝ, ∑ x : Fin 7 → V, mu7 w x * F (TmC G 7 x) =
      ((Ent T).map fun e => F e.1 * PmC G w e.1).sum := by
    intro F
    calc ∑ x : Fin 7 → V, mu7 w x * F (TmC G 7 x)
        = ∑ x : Fin 7 → V, (((Ent T).map Prod.fst).map
            fun m => mu7 w x * (if TmC G 7 x = m then F m else 0)).sum := by
          refine sum_congr rfl fun x _ => ?_
          rw [List.sum_map_mul_left, list_sum_ind _ hMnd (hmem x)]
      _ = (((Ent T).map Prod.fst).map fun m =>
            ∑ x : Fin 7 → V, mu7 w x * (if TmC G 7 x = m then F m else 0)).sum :=
          sum_list_swap _ _ _
      _ = ((Ent T).map fun e => F e.1 * PmC G w e.1).sum := by
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun e _ => ?_
          simp only [Function.comp, PmC, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
  have hP : ∀ e ∈ Ent T, PmC G w e.1 = PmC G w (T.reps.getD (kOf e.2) 0) := by
    intro e he
    obtain ⟨hk, hperm, hsub⟩ := ent_valid hblk hpc he
    have hR : T.reps.getD (kOf e.2) 0 ∈ T.reps := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    rw [← hsub]
    exact PmC_perm G w (hreps _ hR) (permOK7_inj hperm)
  have hS : 0 ≤ ((Ent T).map fun e =>
      PmC G w (T.reps.getD (kOf e.2) 0) * ((PhiI C e.1 : ℝ) - 1)).sum := by
    have hreg := list_regroup (Ent T) (fun e => kOf e.2) T.reps.length
      (fun e he => (ent_valid hblk hpc he).1)
      (fun k => PmC G w (T.reps.getD k 0)) (fun e => (PhiI C e.1 : ℝ) - 1)
    beta_reduce at hreg
    rw [hreg]
    refine sum_nonneg fun k hk => mul_nonneg (PmC_nonneg G hw _) ?_
    have hk' := mem_range.1 hk
    rw [cast_osum, osum_Ent hblk hpc hk']
    exact_mod_cast hsum k hk'
  have hA := hexp fun m => (PhiI C m : ℝ)
  have hB := hexp fun _ => (1 : ℝ)
  simp only [mul_one, one_mul] at hB
  rw [sum_mu7 hw1] at hB
  have hlin : ∀ L : List (ℕ × ℕ),
      (∀ e ∈ L, PmC G w e.1 = PmC G w (T.reps.getD (kOf e.2) 0)) →
      (L.map fun e => PmC G w (T.reps.getD (kOf e.2) 0) * ((PhiI C e.1 : ℝ) - 1)).sum =
        (L.map fun e => (PhiI C e.1 : ℝ) * PmC G w e.1).sum - (L.map fun e => PmC G w e.1).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun e' he' => hL e' (List.mem_cons_of_mem _ he'), hL e (List.mem_cons_self ..)]
      ring
  rw [hlin _ hP, ← hA] at hS
  have hB' : ((Ent T).map fun e => PmC G w e.1).sum = 1 := hB.symm
  linarith

end Avg

/-! ## The expectation of `Φ` when every cut test fails -/

section Exp

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum7 (w : V → ℝ) (F : (Fin 7 → V) → ℝ) :
    ∑ x : Fin 7 → V, mu7 w x * F x = ∑ a0, w a0 * ∑ a1, w a1 * ∑ a2, w a2 * ∑ a3, w a3 *
      ∑ a4, w a4 * ∑ a5, w a5 * ∑ a6, w a6 * F ![a0, a1, a2, a3, a4, a5, a6] := by
  unfold mu7
  simp only [sum_cons_split, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  refine sum_congr rfl fun a0 _ => congrArg _ <| sum_congr rfl fun a1 _ => congrArg _ <|
    sum_congr rfl fun a2 _ => congrArg _ <| sum_congr rfl fun a3 _ => congrArg _ <|
    sum_congr rfl fun a4 _ => congrArg _ <| sum_congr rfl fun a5 _ => congrArg _ <|
    sum_congr rfl fun a6 _ => congrArg _ <| congrArg _ ?_
  funext i; fin_cases i <;> rfl

/-- Root key of five vertices (colexicographic adjacency bits). -/
def rk5S (r0 r1 r2 r3 r4 : V) : ℕ := bnum [decide (G.Adj r0 r1), decide (G.Adj r0 r2),
  decide (G.Adj r1 r2), decide (G.Adj r0 r3), decide (G.Adj r1 r3), decide (G.Adj r2 r3),
  decide (G.Adj r0 r4), decide (G.Adj r1 r4), decide (G.Adj r2 r4), decide (G.Adj r3 r4)]

def rk3S (r0 r1 r2 : V) : ℕ :=
  bnum [decide (G.Adj r0 r1), decide (G.Adj r0 r2), decide (G.Adj r1 r2)]

/-- The cell of `v` relative to the five roots. -/
def cellS (r0 r1 r2 r3 r4 v : V) : ℕ := bnum [decide (G.Adj r0 v), decide (G.Adj r1 v),
  decide (G.Adj r2 v), decide (G.Adj r3 v), decide (G.Adj r4 v)]

/-- Key of a two-vertex block `(u, v)` over three roots. -/
def g3S (r0 r1 r2 u v : V) : ℕ := bnum [decide (G.Adj r0 u), decide (G.Adj r1 u),
  decide (G.Adj r2 u), decide (G.Adj r0 v), decide (G.Adj r1 v), decide (G.Adj r2 v),
  decide (G.Adj u v)]

/-- Key of a three-vertex block `(u, v, t)` over one root. -/
def g1S (r0 u v t : V) : ℕ := bnum [decide (G.Adj r0 u), decide (G.Adj r0 v), decide (G.Adj u v),
  decide (G.Adj r0 t), decide (G.Adj u t), decide (G.Adj v t)]

theorem rkey5_eq (m : ℕ) : rkey5 m = bnum [m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3,
    m.testBit 4, m.testBit 5, m.testBit 6, m.testBit 7, m.testBit 8, m.testBit 9] := by
  rw [rkey5, fld_bits]; rfl

theorem rkey3_eq (m : ℕ) : rkey3 m = bnum [m.testBit 0, m.testBit 1, m.testBit 2] := by
  rw [rkey3, fld_bits]; rfl

theorem cell5_eq (m : ℕ) : cell5 m = bnum [m.testBit 10, m.testBit 11, m.testBit 12,
    m.testBit 13, m.testBit 14] := by
  rw [cell5, fld_bits]; rfl

theorem cell6_eq (m : ℕ) : cell6 m = bnum [m.testBit 15, m.testBit 16, m.testBit 17,
    m.testBit 18, m.testBit 19] := by
  rw [cell6, fld_bits]; rfl

theorem key3a_eq (m : ℕ) : key3a m = bnum [m.testBit 3, m.testBit 4, m.testBit 5, m.testBit 6,
    m.testBit 7, m.testBit 8, m.testBit 9] := by
  rw [key3a, fld_bits]; rfl

theorem key1a_eq (m : ℕ) : key1a m = bnum [m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3,
    m.testBit 4, m.testBit 5] := by
  rw [key1a, fld_bits]; rfl

section Keys

variable (a0 a1 a2 a3 a4 a5 a6 : V)

local notation "X" => (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → V)

theorem rkey5_T : rkey5 (TmC G 7 X) = rk5S G a0 a1 a2 a3 a4 := by
  rw [rkey5_eq, tbT G X 0 1 (by decide) 0 rfl, tbT G X 0 2 (by decide) 1 rfl,
    tbT G X 1 2 (by decide) 2 rfl, tbT G X 0 3 (by decide) 3 rfl, tbT G X 1 3 (by decide) 4 rfl,
    tbT G X 2 3 (by decide) 5 rfl, tbT G X 0 4 (by decide) 6 rfl, tbT G X 1 4 (by decide) 7 rfl,
    tbT G X 2 4 (by decide) 8 rfl, tbT G X 3 4 (by decide) 9 rfl]
  rfl

theorem rkey3_T : rkey3 (TmC G 7 X) = rk3S G a0 a1 a2 := by
  rw [rkey3_eq, tbT G X 0 1 (by decide) 0 rfl, tbT G X 0 2 (by decide) 1 rfl,
    tbT G X 1 2 (by decide) 2 rfl]
  rfl

theorem cell5_T : cell5 (TmC G 7 X) = cellS G a0 a1 a2 a3 a4 a5 := by
  rw [cell5_eq, tbT G X 0 5 (by decide) 10 rfl, tbT G X 1 5 (by decide) 11 rfl,
    tbT G X 2 5 (by decide) 12 rfl, tbT G X 3 5 (by decide) 13 rfl,
    tbT G X 4 5 (by decide) 14 rfl]
  rfl

theorem cell6_T : cell6 (TmC G 7 X) = cellS G a0 a1 a2 a3 a4 a6 := by
  rw [cell6_eq, tbT G X 0 6 (by decide) 15 rfl, tbT G X 1 6 (by decide) 16 rfl,
    tbT G X 2 6 (by decide) 17 rfl, tbT G X 3 6 (by decide) 18 rfl,
    tbT G X 4 6 (by decide) 19 rfl]
  rfl

theorem e56_T : (TmC G 7 X).testBit 20 = decide (G.Adj a5 a6) := tbT G X 5 6 (by decide) 20 rfl

theorem key3a_T : key3a (TmC G 7 X) = g3S G a0 a1 a2 a3 a4 := by
  rw [key3a_eq, tbT G X 0 3 (by decide) 3 rfl, tbT G X 1 3 (by decide) 4 rfl,
    tbT G X 2 3 (by decide) 5 rfl, tbT G X 0 4 (by decide) 6 rfl, tbT G X 1 4 (by decide) 7 rfl,
    tbT G X 2 4 (by decide) 8 rfl, tbT G X 3 4 (by decide) 9 rfl]
  rfl

theorem key3b_T : key3b (TmC G 7 X) = g3S G a0 a1 a2 a5 a6 := by
  rw [key3b, tbT G X 0 5 (by decide) 10 rfl, tbT G X 1 5 (by decide) 11 rfl,
    tbT G X 2 5 (by decide) 12 rfl, tbT G X 0 6 (by decide) 15 rfl,
    tbT G X 1 6 (by decide) 16 rfl, tbT G X 2 6 (by decide) 17 rfl,
    tbT G X 5 6 (by decide) 20 rfl]
  rfl

theorem key1a_T : key1a (TmC G 7 X) = g1S G a0 a1 a2 a3 := by
  rw [key1a_eq, tbT G X 0 1 (by decide) 0 rfl, tbT G X 0 2 (by decide) 1 rfl,
    tbT G X 1 2 (by decide) 2 rfl, tbT G X 0 3 (by decide) 3 rfl, tbT G X 1 3 (by decide) 4 rfl,
    tbT G X 2 3 (by decide) 5 rfl]
  rfl

theorem key1b_T : key1b (TmC G 7 X) = g1S G a0 a4 a5 a6 := by
  rw [key1b, tbT G X 0 4 (by decide) 6 rfl, tbT G X 0 5 (by decide) 10 rfl,
    tbT G X 4 5 (by decide) 14 rfl, tbT G X 0 6 (by decide) 15 rfl,
    tbT G X 4 6 (by decide) 19 rfl, tbT G X 5 6 (by decide) 20 rfl]
  rfl

end Keys

/-- The union of cells of a row, relative to the roots. -/
def Acell (cells : ℕ) (r0 r1 r2 r3 r4 : V) : Finset V :=
  univ.filter fun v => cells.testBit (cellS G r0 r1 r2 r3 r4 v) = true

theorem row_vals_real {C : Cert7} (hconv : convOK7 C = true) {r : Row7} (hr : r ∈ C.rows)
    (b1 b2 b3 : Bool) :
    ((r.vals.getD (idx3 b1 b2 b3) 0 : ℤ) : ℝ) = (C.Q : ℝ) * (r.lam : ℝ) *
      lowR C.d0 r.z r.pos (if b1 then 1 else 0) (if b2 then 1 else 0) (if b3 then 1 else 0) := by
  simp only [convOK7, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hconv
  obtain ⟨⟨_, _⟩, hrows⟩ := hconv
  obtain ⟨⟨_, _⟩, hv⟩ := hrows r hr
  have h := hv b1 (by cases b1 <;> simp) b2 (by cases b2 <;> simp) b3 (by cases b3 <;> simp)
  have h' : (((r.vals.getD (idx3 b1 b2 b3) 0 : ℤ) : ℚ) : ℝ) =
      ((C.Q * r.lam * lowQ C.d0 r.z r.pos (b2q b1) (b2q b2) (b2q b3) : ℚ) : ℝ) := by rw [h]
  rw [Rat.cast_intCast] at h'
  rw [h']
  push_cast
  rw [lowQ_cast, b2q_cast, b2q_cast, b2q_cast]

/-- **Cut rows.** If `β > 1/50` and `D ≤ d₀`, every row has `E[row value] ≤ 0`. -/
theorem row_exp_nonpos {C : Cert7} (hconv : convOK7 C = true) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2)) (hD : avgDeg G w ≤ C.d0)
    {r : Row7} (hr : r ∈ C.rows) :
    ∑ x : Fin 7 → V, mu7 w x * (rowVal r (TmC G 7 x) : ℝ) ≤ 0 := by
  have hconv' := hconv
  simp only [convOK7, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hconv'
  obtain ⟨⟨hτ, hQ⟩, hrows⟩ := hconv'
  obtain ⟨⟨hl, hz⟩, _⟩ := hrows r hr
  have hτ' : (4 / 25 : ℝ) ≤ C.d0 := by
    have : ((4 / 25 : ℚ) : ℝ) ≤ C.d0 := by exact_mod_cast hτ
    simpa using this
  have hQl : (0 : ℝ) ≤ (C.Q : ℝ) * (r.lam : ℝ) :=
    mul_nonneg (by exact_mod_cast hQ.le) (by exact_mod_cast hl)
  rw [sum7]
  refine sum_nonpos fun a0 _ => mul_nonpos_of_nonneg_of_nonpos (hw a0) ?_
  refine sum_nonpos fun a1 _ => mul_nonpos_of_nonneg_of_nonpos (hw a1) ?_
  refine sum_nonpos fun a2 _ => mul_nonpos_of_nonneg_of_nonpos (hw a2) ?_
  refine sum_nonpos fun a3 _ => mul_nonpos_of_nonneg_of_nonpos (hw a3) ?_
  refine sum_nonpos fun a4 _ => mul_nonpos_of_nonneg_of_nonpos (hw a4) ?_
  by_cases hh : rk5S G a0 a1 a2 a3 a4 = r.rkey
  · have hfv : ∀ a5 a6, (rowVal r (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) =
        (C.Q : ℝ) * (r.lam : ℝ) * lowR C.d0 r.z r.pos
          (if a5 ∈ Acell G r.cells a0 a1 a2 a3 a4 then 1 else 0)
          (if a6 ∈ Acell G r.cells a0 a1 a2 a3 a4 then 1 else 0) (adj G a5 a6) := by
      intro a5 a6
      unfold rowVal
      rw [rkey5_T, cell5_T, cell6_T, e56_T, if_pos hh, row_vals_real hconv hr]
      have he : (if decide (G.Adj a5 a6) = true then (1 : ℝ) else 0) = adj G a5 a6 := by
        simp [adj]
      simp only [Acell, mem_filter, mem_univ, true_and, he]
    simp only [hfv]
    have hinner := inner_flag G hw1 (Acell G r.cells a0 a1 a2 a3 a4) (C.d0 : ℝ) (r.z : ℝ) r.pos
    have hneg := Lval_neg G hw hw1 hβ (Acell G r.cells a0 a1 a2 a3 a4) r.pos hτ' hD
      (show (0 : ℝ) < r.z by exact_mod_cast hz)
    have e : ∑ a5, w a5 * ∑ a6, w a6 * ((C.Q : ℝ) * (r.lam : ℝ) * lowR C.d0 r.z r.pos
        (if a5 ∈ Acell G r.cells a0 a1 a2 a3 a4 then 1 else 0)
        (if a6 ∈ Acell G r.cells a0 a1 a2 a3 a4 then 1 else 0) (adj G a5 a6)) =
        (C.Q : ℝ) * (r.lam : ℝ) * ∑ a5, w a5 * ∑ a6, w a6 * lowR C.d0 r.z r.pos
          (if a5 ∈ Acell G r.cells a0 a1 a2 a3 a4 then 1 else 0)
          (if a6 ∈ Acell G r.cells a0 a1 a2 a3 a4 then 1 else 0) (adj G a5 a6) := by
      rw [mul_sum]; refine sum_congr rfl fun a5 _ => ?_
      rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun a6 _ => ?_; ring
    rw [e, hinner]
    exact mul_nonpos_of_nonneg_of_nonpos hQl hneg.le
  · have hfv : ∀ a5 a6, (rowVal r (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) = 0 := by
      intro a5 a6; unfold rowVal; rw [rkey5_T, if_neg hh, Int.cast_zero]
    simp [hfv]

/-- **Squares.** Every square has nonnegative expectation. -/
theorem sq_exp7_nonneg (C : Cert7) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (q : Sq7) :
    0 ≤ ∑ x : Fin 7 → V, mu7 w x * (sqVal C q (TmC G 7 x) : ℝ) := by
  rw [sum7]
  have hc : (0 : ℝ) ≤ (q.c : ℝ) := by positivity
  by_cases h0 : q.shape = 0
  · -- r = 1: blocks {1,2,3} and {4,5,6}
    refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
    have hq : ∀ a1 a2 a3 a4 a5 a6 : V,
        (sqVal C q (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) =
          (q.c : ℝ) * ((look C q (g1S G a0 a1 a2 a3) : ℝ) * (look C q (g1S G a0 a4 a5 a6) : ℝ)) := by
      intro a1 a2 a3 a4 a5 a6
      rw [sqVal, if_pos h0, key1a_T, key1b_T]; push_cast; ring
    simp only [hq]
    have e : ∑ a1, w a1 * ∑ a2, w a2 * ∑ a3, w a3 * ∑ a4, w a4 * ∑ a5, w a5 * ∑ a6, w a6 *
        ((q.c : ℝ) * ((look C q (g1S G a0 a1 a2 a3) : ℝ) * (look C q (g1S G a0 a4 a5 a6) : ℝ))) =
        (q.c : ℝ) * ∑ a1, w a1 * ∑ a2, w a2 * ∑ a3, w a3 * ∑ a4, w a4 * ∑ a5, w a5 * ∑ a6, w a6 *
        ((look C q (g1S G a0 a1 a2 a3) : ℝ) * (look C q (g1S G a0 a4 a5 a6) : ℝ)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e, sq_six w (fun u v t => (look C q (g1S G a0 u v t) : ℝ))]
    exact mul_nonneg hc (sq_nonneg _)
  by_cases h1 : q.shape = 1
  · -- r = 3: blocks {3,4} and {5,6}
    refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
    refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
    refine sum_nonneg fun a2 _ => mul_nonneg (hw a2) ?_
    by_cases hh : rk3S G a0 a1 a2 = q.rkey
    · have hq : ∀ a3 a4 a5 a6 : V,
          (sqVal C q (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) =
            (q.c : ℝ) * ((look C q (g3S G a0 a1 a2 a3 a4) : ℝ) *
              (look C q (g3S G a0 a1 a2 a5 a6) : ℝ)) := by
        intro a3 a4 a5 a6
        rw [sqVal, if_neg h0, if_pos h1, rkey3_T, if_pos hh, key3a_T, key3b_T]; push_cast; ring
      simp only [hq]
      have e : ∑ a3, w a3 * ∑ a4, w a4 * ∑ a5, w a5 * ∑ a6, w a6 * ((q.c : ℝ) *
          ((look C q (g3S G a0 a1 a2 a3 a4) : ℝ) * (look C q (g3S G a0 a1 a2 a5 a6) : ℝ))) =
          (q.c : ℝ) * ∑ a3, w a3 * ∑ a4, w a4 * ∑ a5, w a5 * ∑ a6, w a6 *
          ((look C q (g3S G a0 a1 a2 a3 a4) : ℝ) * (look C q (g3S G a0 a1 a2 a5 a6) : ℝ)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => by ring
      rw [e, sq_four w (fun u v => (look C q (g3S G a0 a1 a2 u v) : ℝ))]
      exact mul_nonneg hc (sq_nonneg _)
    · have hq : ∀ a3 a4 a5 a6 : V,
          (sqVal C q (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) = 0 := by
        intro a3 a4 a5 a6
        rw [sqVal, if_neg h0, if_pos h1, rkey3_T, if_neg hh, Int.cast_zero]
      simp [hq]
  · -- r = 5: blocks {5} and {6}
    refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
    refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
    refine sum_nonneg fun a2 _ => mul_nonneg (hw a2) ?_
    refine sum_nonneg fun a3 _ => mul_nonneg (hw a3) ?_
    refine sum_nonneg fun a4 _ => mul_nonneg (hw a4) ?_
    by_cases hh : rk5S G a0 a1 a2 a3 a4 = q.rkey
    · have hq : ∀ a5 a6 : V,
          (sqVal C q (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) =
            (q.c : ℝ) * ((look C q (cellS G a0 a1 a2 a3 a4 a5) : ℝ) *
              (look C q (cellS G a0 a1 a2 a3 a4 a6) : ℝ)) := by
        intro a5 a6
        rw [sqVal, if_neg h0, if_neg h1, rkey5_T, if_pos hh, cell5_T, cell6_T]; push_cast; ring
      simp only [hq]
      have e : ∑ a5, w a5 * ∑ a6, w a6 * ((q.c : ℝ) * ((look C q (cellS G a0 a1 a2 a3 a4 a5) : ℝ) *
          (look C q (cellS G a0 a1 a2 a3 a4 a6) : ℝ))) =
          (q.c : ℝ) * ∑ a5, w a5 * ∑ a6, w a6 * ((look C q (cellS G a0 a1 a2 a3 a4 a5) : ℝ) *
          (look C q (cellS G a0 a1 a2 a3 a4 a6) : ℝ)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [e, sq_two w (fun u => (look C q (cellS G a0 a1 a2 a3 a4 u) : ℝ))]
      exact mul_nonneg hc (sq_nonneg _)
    · have hq : ∀ a5 a6 : V,
          (sqVal C q (TmC G 7 ![a0, a1, a2, a3, a4, a5, a6]) : ℝ) = 0 := by
        intro a5 a6
        rw [sqVal, if_neg h0, if_neg h1, rkey5_T, if_neg hh, Int.cast_zero]
      simp [hq]

theorem exp_list7 {α : Type*} (w : V → ℝ) (L : List α) (F : α → (Fin 7 → V) → ℝ) :
    ∑ x : Fin 7 → V, mu7 w x * (L.map fun a => F a x).sum =
      (L.map fun a => ∑ x : Fin 7 → V, mu7 w x * F a x).sum := by
  calc ∑ x : Fin 7 → V, mu7 w x * (L.map fun a => F a x).sum
      = ∑ x : Fin 7 → V, (L.map fun a => mu7 w x * F a x).sum :=
        sum_congr rfl fun x _ => (List.sum_map_mul_left ..).symm
    _ = (L.map fun a => ∑ x : Fin 7 → V, mu7 w x * F a x).sum := sum_list_swap _ _ _

/-- **`E[QΦ] ≤ 0` when `β > 1/50` and `D ≤ d₀`.** -/
theorem exp_Phi7_nonpos (C : Cert7) (hconv : convOK7 C = true) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2)) (hD : avgDeg G w ≤ C.d0) :
    ∑ x : Fin 7 → V, mu7 w x * (PhiI C (TmC G 7 x) : ℝ) ≤ 0 := by
  have hcast : ∀ x : Fin 7 → V, (PhiI C (TmC G 7 x) : ℝ) =
      (C.rows.map fun r => (rowVal r (TmC G 7 x) : ℝ)).sum -
        (C.sqs.map fun q => (sqVal C q (TmC G 7 x) : ℝ)).sum := by
    intro x
    simp only [PhiI, Int.cast_sub, Int.cast_list_sum, List.map_map, Function.comp_def]
  simp only [hcast, mul_sub, sum_sub_distrib]
  rw [exp_list7 w C.rows (fun r x => (rowVal r (TmC G 7 x) : ℝ)),
    exp_list7 w C.sqs (fun q x => (sqVal C q (TmC G 7 x) : ℝ))]
  have hF := list_sum_nonpos C.rows
    (fun r => ∑ x : Fin 7 → V, mu7 w x * (rowVal r (TmC G 7 x) : ℝ))
    (fun r hr => row_exp_nonpos G hconv hw hw1 hβ hD hr)
  have hS := list_sum_nonneg C.sqs
    (fun q => ∑ x : Fin 7 → V, mu7 w x * (sqVal C q (TmC G 7 x) : ℝ))
    (fun q _ => sq_exp7_nonneg G C hw q)
  linarith

end Exp

/-- **Certificate ⟹ theorem (seven labels, cell unions).** For any certificate and orbit table
passing the finite checks, every finite triangle-free graph with a probability weighting and
`D ≤ d₀` has `β(G, w, 1/2) ≤ 1/50`. -/
theorem cert7_sound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Cert7) (T : Tab7)
    (hconv : convOK7 C = true) (hblk : ∀ S < 64, blkOK T S = true)
    (hpc : ∀ S < 64, ∀ j < T.J.getD S 0, pieceOK C T S j = true) (hfin : finOK T = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hD : avgDeg G w ≤ C.d0) : beta G w (1 / 2) ≤ 1 / 50 := by
  by_contra hβ
  push Not at hβ
  have h1 := avg7_ge G hblk hpc hfin htf hw hw1
  have h2 := exp_Phi7_nonpos G C hconv hw hw1 hβ hD
  linarith

end E128.Seven
