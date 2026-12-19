import E128.AvgDegree

/-!
# Phase 5, U1: the six-label certificate method (outside round 2, Q4; referee note 80)

This file proves, for an *arbitrary* certificate (`Cert`), the reduction "the finite check passes
⟹ the theorem": if the certificate satisfies the sign conventions (`convOK`), its orbit table is
valid (`globOK`) and every orbit average of the certificate polynomial `Φ` is at least `η > 0`
(`orbitOK`), then every finite triangle-free graph with a probability weighting `w` and
`D = Σ_v w_v d_v ≤ d₀` has `β(G, w, 1/2) ≤ 1/50` (`cert_sound`).
The certificate `cert188745.json` itself is checked in `Cert188745.lean`.

**Labelled graphs.** A labelled graph on `n` labels is a mask `m : ℕ`; bit `pidx n i j` is the
pair `(i, j)`, `i < j`, in lexicographic order (`adjM`). `sub n k m L` is the induced labelled
graph on the labels `L 0, …, L (k−1)`. For six samples `x : Fin 6 → V`, `Tm G 6 x` is the mask of
the labelled graph they induce (a repeated vertex gives a non-edge).

**The polynomial** (Round2.md, "Exact certificate convention"; γ = 0):
`Φ(m) = Σ_i λ_i I_i L_{s_i,z_i}(d₀) + t(W₀₁ − d₀) − Σ_j c_j v_j(B₁) v_j(B₂)`, where `I_i` is the
indicator that roots `0..3` induce the type `ρ_i`, the test vertices are `4, 5` with
`U = 1_A(4)`, `V = 1_A(5)`, `e = W₄₅`, `A` = complement of the neighbourhoods of the three roots
other than `j_i`, and
`L = U(1−V)e + s(d₀U − Ue) + τ/4 − d₀/2 + (τ/4)(2U−1)(2V−1) − ((d₀−τ)/4)(z + (2U−1)(2V−1)/z)`.
Squares are stored with integer vectors (`sqZ`) and the scale folded into `c`.

**Proof of `cert_sound`** (referee note 80 §1).
* `avg_ge`: `E Φ(T(x)) ≥ η` for six i.i.d. samples `x ~ w`. The law of the labelled graph is
  invariant under relabelling (`Pm_perm`), the table `glob` assigns every triangle-free mask its
  orbit and a permutation from the representative, and each orbit sum is `≥ η·|orbit|`.
* `exp_Phi_nonpos`: if `β > 1/50` and `D ≤ d₀` then `E Φ(T(x)) ≤ 0`: the cut rows have
  conditional expectation `L_{s,z}(A)` given the roots (`inner_flag`), and `L_{s,z}(A) < 0`
  because otherwise the cut test of note 192 passes (`Lval_neg`, via `criterion`); `E W₀₁ = D`
  (`e01_exp`); every square has nonnegative expectation (`sq_exp_nonneg`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.Six

/-! ## Labelled graphs as masks (computable) -/

/-- Lexicographic list of the pairs `(i, j)`, `i < j`, of `Fin n`. -/
def pairsF (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Little-endian bits to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToNat l

/-- Position of the pair `(i, j)`, `i < j`, in the lexicographic order on `n` labels. -/
def pidx (n i j : ℕ) : ℕ := i * (2 * n - i - 1) / 2 + (j - i - 1)

/-- Adjacency of `i` and `j` in the labelled graph with mask `m` on `n` labels. -/
def adjM (n m : ℕ) (i j : Fin n) : Bool :=
  if i.val < j.val then m.testBit (pidx n i j)
  else if j.val < i.val then m.testBit (pidx n j i) else false

/-- The mask of a labelled graph given by its adjacency function. -/
def maskOf (n : ℕ) (A : Fin n → Fin n → Bool) : ℕ :=
  bitsToNat ((pairsF n).map fun p => A p.1 p.2)

/-- The induced labelled subgraph on the labels `L 0, …, L (k−1)` (relabelled `0, …, k−1`). -/
def sub (n k m : ℕ) (L : Fin k → Fin n) : ℕ := maskOf k fun a b => adjM n m (L a) (L b)

/-- A map `Fin 6 → Fin 6` coded in base 6. -/
def decodePerm (c : ℕ) : Fin 6 → Fin 6 := fun i => ⟨c / 6 ^ i.val % 6, Nat.mod_lt _ (by norm_num)⟩

def permOK (c : ℕ) : Bool :=
  (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    a == b || decodePerm c a != decodePerm c b

def tri6 : List (Fin 6 × Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b => (List.finRange 6).filterMap
    fun c => if a < b ∧ b < c then some (a, b, c) else none

/-- No triangle among the labels. -/
def tfree6 (m : ℕ) : Bool :=
  tri6.all fun t => !(adjM 6 m t.1 t.2.1 && adjM 6 m t.2.1 t.2.2 && adjM 6 m t.1 t.2.2)

/-- The triangle-free labelled graphs on six labels, increasing. -/
def tfreeList : List ℕ := (List.range 32768).filter tfree6

/-- A cut row: root type `rho` (mask on the four roots), free root `j` (allowed cells
`{0, 2^j}`), orientation `pos` (`s = +1` iff `pos`), `z > 0`, multiplier `lam`. -/
structure Flag where
  rho : ℕ
  j : Fin 4
  pos : Bool
  z : ℚ
  lam : ℚ

/-- A square row: shape `0, 1, 2` for `r = 0, 2, 4` roots, multiplier `c` (scale included),
and the integer vector as a list of (extension mask, entry). -/
structure Sq where
  shape : Fin 3
  c : ℚ
  vals : List (ℕ × ℤ)

structure Cert where
  d0 : ℚ
  t : ℚ
  flags : List Flag
  sqs : List Sq

def tauQ : ℚ := 4 / 25

def r4 : Fin 4 → Fin 6 := ![0, 1, 2, 3]

/-- The test vertex `v` lies in `A`: it is adjacent to no root other than `j`. -/
def inA (m : ℕ) (j : Fin 4) (v : Fin 6) : Bool :=
  (List.finRange 4).all fun k => k == j || !adjM 6 m (r4 k) v

def b2q (b : Bool) : ℚ := if b then 1 else 0

/-- `L_{s,z}(d₀)` with the unbiased substitutions `a ← U`, `h ← Ue`, `p ← U(1−V)e`,
`m² ← (2U−1)(2V−1)`. -/
def lowQ (d0 z : ℚ) (pos : Bool) (U V e : ℚ) : ℚ :=
  U * (1 - V) * e + (if pos then 1 else -1) * (d0 * U - U * e) + tauQ / 4 - d0 / 2
    + tauQ / 4 * ((2 * U - 1) * (2 * V - 1)) - (d0 - tauQ) / 4 * (z + (2 * U - 1) * (2 * V - 1) / z)

def flagVal (d0 : ℚ) (f : Flag) (m : ℕ) : ℚ :=
  if sub 6 4 m r4 = f.rho then
    lowQ d0 f.z f.pos (b2q (inA m f.j 4)) (b2q (inA m f.j 5)) (b2q (adjM 6 m 4 5))
  else 0

def lookZ (l : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  match l.find? (fun p => p.1 == k) with
  | some p => p.2
  | none => 0

/-- `v(B₁)·v(B₂)` for a square row. -/
def sqZ (q : Sq) (m : ℕ) : ℤ :=
  match q.shape with
  | 0 => lookZ q.vals (sub 6 3 m ![0, 1, 2]) * lookZ q.vals (sub 6 3 m ![3, 4, 5])
  | 1 => lookZ q.vals (sub 6 4 m ![0, 1, 2, 3]) * lookZ q.vals (sub 6 4 m ![0, 1, 4, 5])
  | 2 => lookZ q.vals (sub 6 5 m ![0, 1, 2, 3, 4]) * lookZ q.vals (sub 6 5 m ![0, 1, 2, 3, 5])

/-- Cut rows and the degree term of `Φ`. -/
def PhiFT (C : Cert) (m : ℕ) : ℚ :=
  (C.flags.map fun f => f.lam * flagVal C.d0 f m).sum + C.t * (b2q (adjM 6 m 0 1) - C.d0)

/-- The certificate polynomial `Φ` on the labelled graph with mask `m` on six labels. -/
def Phi (C : Cert) (m : ℕ) : ℚ := PhiFT C m - (C.sqs.map fun q => q.c * (sqZ q m : ℚ)).sum

/-- Sign conventions: `τ ≤ d₀`, `t ≥ 0`, `λ ≥ 0`, `z > 0`, `c ≥ 0`. -/
def convOK (C : Cert) : Bool :=
  decide (tauQ ≤ C.d0) && decide (0 ≤ C.t) &&
    C.flags.all (fun f => decide (0 ≤ f.lam) && decide (0 < f.z)) &&
    C.sqs.all fun q => decide (0 ≤ q.c)

/-- The orbit table: its masks are exactly the triangle-free ones; each entry `(m, k, σ)` has
`m = sub rep_k σ` with `σ` injective; the representatives are normalised masks. -/
def globOK (reps : List ℕ) (glob : List (ℕ × ℕ × ℕ)) : Bool :=
  (glob.map Prod.fst == tfreeList) && reps.all (fun R => sub 6 6 R id == R) &&
    glob.all fun e => decide (e.2.1 < reps.length) && permOK e.2.2 &&
      sub 6 6 (reps.getD e.2.1 0) (decodePerm e.2.2) == e.1

/-- The masks of orbit `k`. -/
def orbitL (glob : List (ℕ × ℕ × ℕ)) (k : ℕ) : List ℕ := (glob.filter fun e => e.2.1 == k).map Prod.fst

/-- Orbit `k` has `Σ_{m ∈ orbit} Φ(m) ≥ η·|orbit|` (squares summed in `ℤ` first). -/
def orbitOK (C : Cert) (glob : List (ℕ × ℕ × ℕ)) (η : ℚ) (k : ℕ) : Bool :=
  decide (η * (orbitL glob k).length ≤ ((orbitL glob k).map (PhiFT C)).sum -
    (C.sqs.map fun q => q.c * ((((orbitL glob k).map (sqZ q)).sum : ℤ) : ℚ)).sum)

/-! ## Bits and masks -/

theorem bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = Nat.bit b (bitsToNat l) := by
  cases b <;> simp [bitsToNat, Nat.bit_val] <;> omega

theorem testBit_bitsToNat (l : List Bool) (k : ℕ) : (bitsToNat l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    rw [bitsToNat_cons]
    cases k with
    | zero => simp [Nat.testBit_bit_zero]
    | succ k => rw [Nat.testBit_bit_succ, ih]; simp

theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    split_ifs <;> omega

/-- The lexicographic pair list puts `(i, j)` at position `pidx n i j`. -/
def PairsOK (n : ℕ) : Prop := ∀ i j : Fin n, i < j → (pairsF n)[pidx n i j]? = some (i, j)

theorem pairsOK3 : PairsOK 3 := by unfold PairsOK; decide
theorem pairsOK4 : PairsOK 4 := by unfold PairsOK; decide
theorem pairsOK5 : PairsOK 5 := by unfold PairsOK; decide
theorem pairsOK6 : PairsOK 6 := by unfold PairsOK; decide

theorem mem_pairsF {n : ℕ} {p : Fin n × Fin n} (h : p ∈ pairsF n) : p.1 < p.2 := by
  simp only [pairsF, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨i, -, j, ⟨-, hij⟩, rfl⟩ := h
  exact hij

theorem adjM_comm (n m : ℕ) (i j : Fin n) : adjM n m i j = adjM n m j i := by
  unfold adjM
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le]

theorem ne_of_adjM {n m : ℕ} {i j : Fin n} (h : adjM n m i j = true) : i ≠ j := by
  rintro rfl; simp [adjM] at h

theorem adjM_maskOf {n : ℕ} (hn : PairsOK n) (A : Fin n → Fin n → Bool)
    (hA : ∀ i j, A i j = A j i) {i j : Fin n} (hij : i ≠ j) :
    adjM n (maskOf n A) i j = A i j := by
  have key : ∀ a b : Fin n, a < b → (maskOf n A).testBit (pidx n a b) = A a b := by
    intro a b hab
    rw [maskOf, testBit_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_map, hn a b hab]
    rfl
  unfold adjM
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos (Fin.lt_def.1 h)]; exact key i j h
  · exact absurd h hij
  · rw [if_neg (not_lt.2 (Fin.le_def.1 h.le)), if_pos (Fin.lt_def.1 h), key j i h, hA]

theorem sub_maskOf {n k : ℕ} (hn : PairsOK n) (A : Fin n → Fin n → Bool)
    (hA : ∀ i j, A i j = A j i) (L : Fin k → Fin n) (hL : Function.Injective L) :
    sub n k (maskOf n A) L = maskOf k fun a b => A (L a) (L b) := by
  show bitsToNat _ = bitsToNat _
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact adjM_maskOf hn A hA (hL.ne (mem_pairsF hp).ne)

theorem sub_sub {n k : ℕ} (hn : PairsOK n) (m : ℕ) (σ : Fin n → Fin n) (τ : Fin k → Fin n)
    (hτ : Function.Injective τ) : sub n k (sub n n m σ) τ = sub n k m (σ ∘ τ) :=
  sub_maskOf hn _ (fun i j => adjM_comm n m (σ i) (σ j)) τ hτ

theorem permOK_inj {c : ℕ} (h : permOK c = true) : Function.Injective (decodePerm c) := by
  intro a b hab
  simp only [permOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h a b with h | h
  · exact h
  · exact absurd hab h

/-! ## Six samples and the labelled graph they induce -/

section Sem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The mask of the labelled graph induced by the samples `x 0, …, x (n−1)`. -/
def Tm (n : ℕ) (x : Fin n → V) : ℕ := maskOf n fun i j => decide (G.Adj (x i) (x j))

theorem Tm_symm {n : ℕ} (x : Fin n → V) (i j : Fin n) :
    decide (G.Adj (x i) (x j)) = decide (G.Adj (x j) (x i)) := by
  simp only [G.adj_comm]

theorem adjM_Tm {n : ℕ} (hn : PairsOK n) (x : Fin n → V) {i j : Fin n} (hij : i ≠ j) :
    adjM n (Tm G n x) i j = decide (G.Adj (x i) (x j)) :=
  adjM_maskOf hn _ (Tm_symm G x) hij

theorem adj_of_adjM_Tm {n : ℕ} (hn : PairsOK n) (x : Fin n → V) {i j : Fin n}
    (h : adjM n (Tm G n x) i j = true) : G.Adj (x i) (x j) := by
  rw [adjM_Tm G hn x (ne_of_adjM h)] at h; simpa using h

theorem sub_Tm {n k : ℕ} (hn : PairsOK n) (x : Fin n → V) (L : Fin k → Fin n)
    (hL : Function.Injective L) : sub n k (Tm G n x) L = Tm G k (x ∘ L) :=
  sub_maskOf hn _ (Tm_symm G x) L hL

theorem tfree6_Tm (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (x : Fin 6 → V) :
    tfree6 (Tm G 6 x) = true := by
  unfold tfree6
  rw [List.all_eq_true]
  intro t _
  cases h1 : adjM 6 (Tm G 6 x) t.1 t.2.1 <;> cases h2 : adjM 6 (Tm G 6 x) t.2.1 t.2.2 <;>
    cases h3 : adjM 6 (Tm G 6 x) t.1 t.2.2 <;> simp
  exact htf _ _ _ (adj_of_adjM_Tm G pairsOK6 x h1) (adj_of_adjM_Tm G pairsOK6 x h2)
    (adj_of_adjM_Tm G pairsOK6 x h3)

theorem Tm_lt (x : Fin 6 → V) : Tm G 6 x < 32768 := by
  have h := bitsToNat_lt ((pairsF 6).map fun p => decide (G.Adj (x p.1) (x p.2)))
  rw [List.length_map, show (pairsF 6).length = 15 by decide] at h
  exact h

/-- The weight of a sample: `μ(x) = Π_i w(x_i)`. -/
noncomputable def mu6 (w : V → ℝ) (x : Fin 6 → V) : ℝ := ∏ i, w (x i)

/-- `P(m)`: probability that six i.i.d. samples induce the labelled graph `m`. -/
noncomputable def Pm (w : V → ℝ) (m : ℕ) : ℝ :=
  ∑ x : Fin 6 → V, mu6 w x * (if Tm G 6 x = m then 1 else 0)

theorem mu6_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (x : Fin 6 → V) : 0 ≤ mu6 w x :=
  prod_nonneg fun i _ => hw _

theorem Pm_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (m : ℕ) : 0 ≤ Pm G w m :=
  sum_nonneg fun x _ => mul_nonneg (mu6_nonneg hw x) (by split_ifs <;> norm_num)

theorem sum_mu6 {w : V → ℝ} (hw1 : ∑ v, w v = 1) : ∑ x : Fin 6 → V, mu6 w x = 1 := by
  unfold mu6
  rw [← Fintype.prod_sum (fun (_ : Fin 6) (v : V) => w v)]
  simp [hw1]

/-- **Exchangeability.** Relabelling the samples does not change the law of the labelled graph. -/
theorem Pm_perm (w : V → ℝ) {R : ℕ} (hR : sub 6 6 R id = R) {σ : Fin 6 → Fin 6}
    (hσ : Function.Injective σ) : Pm G w (sub 6 6 R σ) = Pm G w R := by
  set e : Equiv.Perm (Fin 6) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ) with he
  have hse : ∀ i, σ (e.symm i) = i := fun i => e.apply_symm_apply i
  have hes : ∀ i, e.symm (σ i) = i := fun i => e.symm_apply_apply i
  let E : (Fin 6 → V) ≃ (Fin 6 → V) :=
    { toFun := fun y => y ∘ σ
      invFun := fun y => y ∘ e.symm
      left_inv := fun y => by funext i; simp [hse]
      right_inv := fun y => by funext i; simp [hes] }
  unfold Pm
  rw [← E.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have hmu : mu6 w (E y) = mu6 w y := Equiv.prod_comp e (fun i => w (y i))
  have hT : Tm G 6 (E y) = sub 6 6 (Tm G 6 y) σ := (sub_Tm G pairsOK6 y σ hσ).symm
  rw [hmu, hT]
  have hiff : sub 6 6 (Tm G 6 y) σ = sub 6 6 R σ ↔ Tm G 6 y = R := by
    constructor
    · intro h
      have h2 : sub 6 6 (sub 6 6 (Tm G 6 y) σ) e.symm = sub 6 6 (sub 6 6 R σ) e.symm := by rw [h]
      rw [sub_sub pairsOK6 _ σ e.symm e.symm.injective,
        sub_sub pairsOK6 _ σ e.symm e.symm.injective] at h2
      have hid : σ ∘ e.symm = id := funext hse
      rw [hid, hR, sub_Tm G pairsOK6 y id Function.injective_id] at h2
      simpa using h2
    · rintro rfl; rfl
  simp only [hiff]

/-! ## Lists -/

theorem sum_list_swap {ι α : Type*} (s : Finset ι) (L : List α) (F : ι → α → ℝ) :
    ∑ x ∈ s, (L.map (F x)).sum = (L.map fun a => ∑ x ∈ s, F x a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem list_sum_ind (L : List ℕ) (hL : L.Nodup) {a : ℕ} (ha : a ∈ L) (f : ℕ → ℝ) :
    (L.map fun m => if a = m then f m else 0).sum = f a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, List.sum_eq_zero, add_zero]
      intro y hy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
      rw [if_neg]; rintro rfl; exact hL.1 hm
    · rw [if_neg hab, zero_add]
      exact ih hL.2 ((List.mem_cons.1 ha).resolve_left hab)

theorem list_regroup {β : Type*} (L : List β) (key : β → ℕ) (N : ℕ) (hk : ∀ e ∈ L, key e < N)
    (f : ℕ → ℝ) (g : β → ℝ) :
    (L.map fun e => f (key e) * g e).sum =
      ∑ k ∈ range N, f k * ((L.filter fun e => key e == k).map g).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, ih fun e' he' => hk e' (List.mem_cons_of_mem _ he')]
    have hstep : ∀ k, f k * (((e :: L).filter fun e => key e == k).map g).sum =
        (if key e = k then f k * g e else 0) +
          f k * ((L.filter fun e => key e == k).map g).sum := by
      intro k
      by_cases h : key e = k
      · simp [List.filter_cons, h, mul_add]
      · simp [List.filter_cons, h]
    rw [sum_congr rfl fun k _ => hstep k, sum_add_distrib, sum_ite_eq,
      if_pos (mem_range.2 (hk e (List.mem_cons_self ..)))]

theorem list_sum_nonpos {α : Type*} (L : List α) (g : α → ℝ) (h : ∀ a ∈ L, g a ≤ 0) :
    (L.map g).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonpos (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem list_sum_nonneg {α : Type*} (L : List α) (g : α → ℝ) (h : ∀ a ∈ L, 0 ≤ g a) :
    0 ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The orbit sum of `Φ` with the squares summed first. -/
theorem orbit_sum (C : Cert) (L : List ℕ) :
    (L.map (Phi C)).sum = (L.map (PhiFT C)).sum -
      (C.sqs.map fun q => q.c * (((L.map (sqZ q)).sum : ℤ) : ℚ)).sum := by
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Phi, Int.cast_add, mul_add]
    have : ∀ (Q : List Sq) (f g : Sq → ℚ), (Q.map fun q => f q + g q).sum =
        (Q.map f).sum + (Q.map g).sum := by
      intro Q f g
      induction Q with
      | nil => simp
      | cons q Q ihQ => simp only [List.map_cons, List.sum_cons, ihQ]; ring
    rw [this]; ring

/-! ## The averaging step: `E Φ(T(x)) ≥ η` -/

theorem avg_ge {C : Cert} {reps : List ℕ} {glob : List (ℕ × ℕ × ℕ)} {η : ℚ}
    (hglob : globOK reps glob = true) (horb : ∀ k < reps.length, orbitOK C glob η k = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) :
    (η : ℝ) ≤ ∑ x : Fin 6 → V, mu6 w x * (Phi C (Tm G 6 x) : ℝ) := by
  simp only [globOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hglob
  obtain ⟨⟨h1, h2⟩, h3⟩ := hglob
  have hMnd : (glob.map Prod.fst).Nodup := by
    rw [h1]; exact (List.nodup_range).filter _
  have hmem : ∀ x : Fin 6 → V, Tm G 6 x ∈ glob.map Prod.fst := fun x => by
    rw [h1, tfreeList, List.mem_filter, List.mem_range]
    exact ⟨Tm_lt G x, tfree6_Tm G htf x⟩
  have hexp : ∀ F : ℕ → ℝ, ∑ x : Fin 6 → V, mu6 w x * F (Tm G 6 x) =
      (glob.map fun e => F e.1 * Pm G w e.1).sum := by
    intro F
    calc ∑ x : Fin 6 → V, mu6 w x * F (Tm G 6 x)
        = ∑ x : Fin 6 → V, ((glob.map Prod.fst).map
            fun m => mu6 w x * (if Tm G 6 x = m then F m else 0)).sum := by
          refine sum_congr rfl fun x _ => ?_
          rw [List.sum_map_mul_left, list_sum_ind _ hMnd (hmem x)]
      _ = ((glob.map Prod.fst).map fun m =>
            ∑ x : Fin 6 → V, mu6 w x * (if Tm G 6 x = m then F m else 0)).sum :=
          sum_list_swap _ _ _
      _ = (glob.map fun e => F e.1 * Pm G w e.1).sum := by
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun e _ => ?_
          simp only [Function.comp, Pm, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
  have hP : ∀ e ∈ glob, Pm G w e.1 = Pm G w (reps.getD e.2.1 0) := by
    intro e he
    obtain ⟨⟨hk, hperm⟩, hsub⟩ := h3 e he
    have hR : reps.getD e.2.1 0 ∈ reps := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    rw [← hsub]
    exact Pm_perm G w (h2 _ hR) (permOK_inj hperm)
  have hS : 0 ≤ (glob.map fun e => Pm G w (reps.getD e.2.1 0) * ((Phi C e.1 : ℝ) - η)).sum := by
    have hreg := list_regroup glob (fun e => e.2.1) reps.length (fun e he => (h3 e he).1.1)
      (fun k => Pm G w (reps.getD k 0)) (fun e => (Phi C e.1 : ℝ) - η)
    beta_reduce at hreg
    rw [hreg]
    refine sum_nonneg fun k hk => mul_nonneg (Pm_nonneg G hw _) ?_
    have hk' := horb k (mem_range.1 hk)
    simp only [orbitOK, decide_eq_true_eq] at hk'
    rw [← orbit_sum] at hk'
    have hcast : ((glob.filter fun e => e.2.1 == k).map fun e => (Phi C e.1 : ℝ) - η).sum =
        ((((orbitL glob k).map (Phi C)).sum - η * (orbitL glob k).length : ℚ) : ℝ) := by
      unfold orbitL
      generalize glob.filter (fun e => e.2.1 == k) = K
      induction K with
      | nil => simp
      | cons e K ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
    rw [hcast]
    exact_mod_cast sub_nonneg.2 hk'
  have hA := hexp fun m => (Phi C m : ℝ)
  have hB := hexp fun _ => (1 : ℝ)
  simp only [mul_one, one_mul] at hB
  rw [sum_mu6 hw1] at hB
  have hlin : ∀ L : List (ℕ × ℕ × ℕ), (∀ e ∈ L, Pm G w e.1 = Pm G w (reps.getD e.2.1 0)) →
      (L.map fun e => Pm G w (reps.getD e.2.1 0) * ((Phi C e.1 : ℝ) - η)).sum =
        (L.map fun e => (Phi C e.1 : ℝ) * Pm G w e.1).sum - η * (L.map fun e => Pm G w e.1).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun e' he' => hL e' (List.mem_cons_of_mem _ he'), hL e (List.mem_cons_self ..)]
      ring
  rw [hlin glob hP, ← hA, ← hB] at hS
  linarith

/-! ## The expectation of `Φ` when every cut test fails -/

theorem sum_cons_split {n : ℕ} (w : V → ℝ) (F : (Fin (n + 1) → V) → ℝ) :
    ∑ x : Fin (n + 1) → V, (∏ i, w (x i)) * F x =
      ∑ a, w a * ∑ y : Fin n → V, (∏ i, w (y i)) * F (Fin.cons a y) := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- `E F(x)` as six nested sums. -/
theorem sum6 (w : V → ℝ) (F : (Fin 6 → V) → ℝ) :
    ∑ x : Fin 6 → V, mu6 w x * F x = ∑ a0, w a0 * ∑ a1, w a1 * ∑ a2, w a2 * ∑ a3, w a3 *
      ∑ a4, w a4 * ∑ a5, w a5 * F ![a0, a1, a2, a3, a4, a5] := by
  unfold mu6
  simp only [sum_cons_split, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  refine sum_congr rfl fun a0 _ => congrArg _ <| sum_congr rfl fun a1 _ => congrArg _ <|
    sum_congr rfl fun a2 _ => congrArg _ <| sum_congr rfl fun a3 _ => congrArg _ <|
    sum_congr rfl fun a4 _ => congrArg _ <| sum_congr rfl fun a5 _ => congrArg _ <|
    congrArg _ ?_
  funext i; fin_cases i <;> rfl

theorem sum_w_mul {w : V → ℝ} (hw1 : ∑ v, w v = 1) (c : ℝ) : ∑ a, w a * c = c := by
  rw [← sum_mul, hw1, one_mul]

/-- `E W₀₁ = D`. -/
theorem e01_exp {w : V → ℝ} (hw1 : ∑ v, w v = 1) :
    ∑ x : Fin 6 → V, mu6 w x * (b2q (adjM 6 (Tm G 6 x) 0 1) : ℝ) = avgDeg G w := by
  rw [sum6]
  have h : ∀ a0 a1 a2 a3 a4 a5 : V,
      (b2q (adjM 6 (Tm G 6 ![a0, a1, a2, a3, a4, a5]) 0 1) : ℝ) = adj G a0 a1 := by
    intro a0 a1 a2 a3 a4 a5
    rw [adjM_Tm G pairsOK6 _ (by decide)]
    by_cases hh : G.Adj a0 a1 <;> simp [b2q, adj, hh]
  simp only [h, sum_w_mul hw1]
  unfold avgDeg bil
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The set `A` of the cut row: vertices adjacent to no root other than `j`. -/
def Aset (r : Fin 4 → V) (j : Fin 4) : Finset V :=
  univ.filter fun u => ∀ k : Fin 4, k ≠ j → ¬ G.Adj (r k) u

theorem inA_Tm (x : Fin 6 → V) (j : Fin 4) (v : Fin 6) (hv : ∀ k : Fin 4, r4 k ≠ v) :
    inA (Tm G 6 x) j v = decide (x v ∈ Aset G (x ∘ r4) j) := by
  rw [Bool.eq_iff_iff]
  simp only [inA, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq, Aset, mem_filter, mem_univ, true_and, Function.comp]
  refine forall_congr' fun k => ?_
  rw [adjM_Tm G pairsOK6 x (hv k)]
  by_cases hk : k = j <;> simp [hk]

/-- The lower test over `ℝ`. -/
noncomputable def lowR (d0 z : ℝ) (pos : Bool) (U V e : ℝ) : ℝ :=
  U * (1 - V) * e + (if pos then 1 else -1) * (d0 * U - U * e) + (4 / 25) / 4 - d0 / 2
    + (4 / 25) / 4 * ((2 * U - 1) * (2 * V - 1))
    - (d0 - 4 / 25) / 4 * (z + (2 * U - 1) * (2 * V - 1) / z)

theorem lowQ_cast (d0 z : ℚ) (pos : Bool) (U V e : ℚ) :
    ((lowQ d0 z pos U V e : ℚ) : ℝ) = lowR d0 z pos U V e := by
  cases pos <;> (simp only [lowQ, lowR, tauQ, Bool.false_eq_true, ↓reduceIte]; push_cast; ring)

theorem b2q_cast (b : Bool) : ((b2q b : ℚ) : ℝ) = if b then 1 else 0 := by
  cases b <;> simp [b2q]

/-- `L_{s,z}(d₀)` for the set `A`: `p + s(d₀a − h) + τ/4 − d₀/2 + (τ/4)m² − ((d₀−τ)/4)(z + m²/z)`,
`a = w(A)`, `h = Σ_{v∈A} w_v d_v`, `b = 2e(A)`, `p = h − b`, `m = 2a − 1`. -/
noncomputable def Lval (w : V → ℝ) (A : Finset V) (d0 z : ℝ) (pos : Bool) : ℝ :=
  (bil G (restrictW w A) w - bil G (restrictW w A) (restrictW w A)) +
    (if pos then 1 else -1) * (d0 * ∑ v ∈ A, w v - bil G (restrictW w A) w) + (4 / 25) / 4 - d0 / 2
    + (4 / 25) / 4 * (2 * ∑ v ∈ A, w v - 1) ^ 2
    - (d0 - 4 / 25) / 4 * (z + (2 * ∑ v ∈ A, w v - 1) ^ 2 / z)

/-- **Conditional expectation of a cut row** given the roots. -/
theorem inner_flag {w : V → ℝ} (hw1 : ∑ v, w v = 1) (A : Finset V) (d0 z : ℝ) (pos : Bool) :
    ∑ u, w u * ∑ v, w v *
      lowR d0 z pos (if u ∈ A then 1 else 0) (if v ∈ A then 1 else 0) (adj G u v) =
      Lval G w A d0 z pos := by
  set I : V → ℝ := fun u => if u ∈ A then 1 else 0 with hI
  have hrw : restrictW w A = fun u => w u * I u := by
    funext u; simp only [restrictW, hI]; split_ifs <;> simp
  have ha : ∑ v ∈ A, w v = ∑ v, w v * I v := by
    simp only [hI, mul_ite, mul_one, mul_zero]; rw [sum_ite_mem, univ_inter]
  set s : ℝ := if pos then 1 else -1
  set a := ∑ v ∈ A, w v
  have hpt : ∀ u v, w u * (w v * lowR d0 z pos (I u) (I v) (adj G u v)) =
      (1 - s) * (adj G u v * (w u * I u) * w v) - adj G u v * (w u * I u) * (w v * I v)
        + s * d0 * ((w u * I u) * w v)
        + ((4 / 25) / 4 - d0 / 2 - (d0 - 4 / 25) * z / 4) * (w u * w v)
        + ((4 / 25) / 4 - (d0 - 4 / 25) / (4 * z)) *
            ((w u * (2 * I u - 1)) * (w v * (2 * I v - 1))) := by
    intro u v; simp only [lowR, s]; ring
  have hS1 : ∑ u, ∑ v, adj G u v * (w u * I u) * w v = bil G (restrictW w A) w := by
    rw [hrw]; rfl
  have hS2 : ∑ u, ∑ v, adj G u v * (w u * I u) * (w v * I v) =
      bil G (restrictW w A) (restrictW w A) := by rw [hrw]; rfl
  have hS3 : ∑ u, ∑ v, (w u * I u) * w v = a := by
    simp only [← mul_sum, hw1, mul_one]; exact ha.symm
  have hS4 : ∑ u, ∑ v, w u * w v = 1 := by simp only [← mul_sum, hw1, mul_one]
  have hlin : ∑ v, w v * (2 * I v - 1) = 2 * a - 1 := by
    rw [ha]; simp only [mul_sub, mul_one, sum_sub_distrib, hw1, mul_left_comm _ (2 : ℝ), ← mul_sum]
  have hS5 : ∑ u, ∑ v, (w u * (2 * I u - 1)) * (w v * (2 * I v - 1)) = (2 * a - 1) ^ 2 := by
    rw [← sum_mul_sum, hlin, sq]
  calc ∑ u, w u * ∑ v, w v * lowR d0 z pos (I u) (I v) (adj G u v)
      = ∑ u, ∑ v, w u * (w v * lowR d0 z pos (I u) (I v) (adj G u v)) := by simp only [mul_sum]
    _ = (1 - s) * ∑ u, ∑ v, adj G u v * (w u * I u) * w v
          - ∑ u, ∑ v, adj G u v * (w u * I u) * (w v * I v)
          + s * d0 * ∑ u, ∑ v, (w u * I u) * w v
          + ((4 / 25) / 4 - d0 / 2 - (d0 - 4 / 25) * z / 4) * ∑ u, ∑ v, w u * w v
          + ((4 / 25) / 4 - (d0 - 4 / 25) / (4 * z)) *
              ∑ u, ∑ v, (w u * (2 * I u - 1)) * (w v * (2 * I v - 1)) := by
        simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    _ = Lval G w A d0 z pos := by
        rw [hS1, hS2, hS3, hS4, hS5]; unfold Lval; ring

/-- The cut test of note 192: `P − Dx + τx² ≥ 0` for `A` gives `β ≤ 1/50`. -/
theorem beta_le_of_F {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (A : Finset V)
    (hF : 0 ≤ score G w A - avgDeg G w * max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v) +
      4 / 25 * max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v) ^ 2) :
    beta G w (1 / 2) ≤ 1 / 50 := by
  obtain ⟨y, hy, hle⟩ := criterion G hw hw1 A
  refine (beta_le_cost G hy).trans ?_
  have hx := half_le_max (∑ v ∈ A, w v)
  set x := max (∑ v ∈ A, w v) (1 - ∑ v ∈ A, w v)
  have h8 : 8 * x ^ 2 * cost G y ≤ 8 * x ^ 2 * (1 / 50) := by nlinarith
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- `P(Aᶜ) = 2h − b − Da`. -/
theorem score_compl {w : V → ℝ} (hw1 : ∑ v, w v = 1) (A : Finset V) :
    score G w Aᶜ = 2 * bil G (restrictW w A) w - bil G (restrictW w A) (restrictW w A) -
      avgDeg G w * ∑ v ∈ A, w v := by
  have h1 := avgDeg_split G w A
  have h2 := bil_restrict_w G w A
  have h3 := sum_compl_eq hw1 A
  unfold score; rw [h3]; unfold cost at h1 h2 ⊢; linarith

/-- **Every lower test fails when `β > 1/50`.** -/
theorem Lval_neg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hβ : 1 / 50 < beta G w (1 / 2)) (A : Finset V) {d0 z : ℝ} (pos : Bool)
    (hτ : 4 / 25 ≤ d0) (hD : avgDeg G w ≤ d0) (hz : 0 < z) : Lval G w A d0 z pos < 0 := by
  by_contra hL
  push Not at hL
  set a := ∑ v ∈ A, w v with ha
  set D := avgDeg G w
  set h := bil G (restrictW w A) w
  set b := bil G (restrictW w A) (restrictW w A)
  set x := max a (1 - a) with hx
  have hx1 : a ≤ x := le_max_left _ _
  have hx2 : 1 - a ≤ x := le_max_right _ _
  have hmsq : (2 * a - 1) ^ 2 = (2 * x - 1) ^ 2 := by
    rcases max_choice a (1 - a) with h' | h' <;> rw [hx, h'] <;> ring
  have hkey : -d0 * x + 4 / 25 * x ^ 2 - ((4 / 25) / 4 - d0 / 2 - (d0 - 4 / 25) * z / 4)
      - ((4 / 25) / 4 - (d0 - 4 / 25) / (4 * z)) * (2 * a - 1) ^ 2 =
      (d0 - 4 / 25) * (z - (2 * x - 1)) ^ 2 / (4 * z) := by
    rw [hmsq]; field_simp; ring
  have hbr : 0 ≤ (d0 - 4 / 25) * (z - (2 * x - 1)) ^ 2 / (4 * z) := by
    apply div_nonneg _ (by positivity); exact mul_nonneg (by linarith) (sq_nonneg _)
  have hLv : Lval G w A d0 z pos = (h - b) + (if pos then 1 else -1) * (d0 * a - h) + (4 / 25) / 4
      - d0 / 2 + (4 / 25) / 4 * (2 * a - 1) ^ 2 - (d0 - 4 / 25) / 4 * (z + (2 * a - 1) ^ 2 / z) := rfl
  have hsplit : (d0 - 4 / 25) / 4 * (z + (2 * a - 1) ^ 2 / z) =
      (d0 - 4 / 25) * z / 4 + (d0 - 4 / 25) / (4 * z) * (2 * a - 1) ^ 2 := by
    field_simp; try ring
  cases pos with
  | true =>
    have hsc : score G w A = D * a - b := by unfold score cost; ring
    apply absurd (beta_le_of_F G hw hw1 A ?_) (not_le.2 hβ)
    rw [hsc, ← hx]
    have hL' : 0 ≤ (h - b) + 1 * (d0 * a - h) + (4 / 25) / 4 - d0 / 2 + (4 / 25) / 4 * (2 * a - 1) ^ 2
        - ((d0 - 4 / 25) * z / 4 + (d0 - 4 / 25) / (4 * z) * (2 * a - 1) ^ 2) := by
      rw [← hsplit]; simpa [hLv] using hL
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d0 - D) (by linarith : (0 : ℝ) ≤ x - a)]
  | false =>
    have hsc : score G w Aᶜ = 2 * h - b - D * a := score_compl G hw1 A
    have hxc : max (∑ v ∈ Aᶜ, w v) (1 - ∑ v ∈ Aᶜ, w v) = x := by
      rw [sum_compl_eq hw1 A, sub_sub_cancel, max_comm]
    apply absurd (beta_le_of_F G hw hw1 Aᶜ ?_) (not_le.2 hβ)
    rw [hsc, hxc]
    have hL' : 0 ≤ (h - b) + (-1) * (d0 * a - h) + (4 / 25) / 4 - d0 / 2 +
        (4 / 25) / 4 * (2 * a - 1) ^ 2
        - ((d0 - 4 / 25) * z / 4 + (d0 - 4 / 25) / (4 * z) * (2 * a - 1) ^ 2) := by
      rw [← hsplit]; simpa [hLv] using hL
    have ha0 : 0 ≤ a + x := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d0 - D) ha0]

theorem r4_inj : Function.Injective r4 := by decide

/-- **Cut rows.** If `β > 1/50` and `D ≤ d₀`, every cut row has `E[I·L] ≤ 0`. -/
theorem flag_exp_nonpos {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hβ : 1 / 50 < beta G w (1 / 2)) (d0 : ℚ) (f : Flag) (hτ : (4 / 25 : ℝ) ≤ d0)
    (hD : avgDeg G w ≤ d0) (hz : (0 : ℝ) < f.z) :
    ∑ x : Fin 6 → V, mu6 w x * (flagVal d0 f (Tm G 6 x) : ℝ) ≤ 0 := by
  rw [sum6]
  refine sum_nonpos fun a0 _ => mul_nonpos_of_nonneg_of_nonpos (hw a0) ?_
  refine sum_nonpos fun a1 _ => mul_nonpos_of_nonneg_of_nonpos (hw a1) ?_
  refine sum_nonpos fun a2 _ => mul_nonpos_of_nonneg_of_nonpos (hw a2) ?_
  refine sum_nonpos fun a3 _ => mul_nonpos_of_nonneg_of_nonpos (hw a3) ?_
  set r : Fin 4 → V := ![a0, a1, a2, a3]
  have hfv : ∀ a4 a5, (flagVal d0 f (Tm G 6 ![a0, a1, a2, a3, a4, a5]) : ℝ) =
      if Tm G 4 r = f.rho then lowR d0 f.z f.pos (if a4 ∈ Aset G r f.j then 1 else 0)
        (if a5 ∈ Aset G r f.j then 1 else 0) (adj G a4 a5) else 0 := by
    intro a4 a5
    have hr : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ r4 = r := by
      funext i; fin_cases i <;> rfl
    have hs : sub 6 4 (Tm G 6 ![a0, a1, a2, a3, a4, a5]) r4 = Tm G 4 r := by
      rw [sub_Tm G pairsOK6 _ r4 r4_inj, hr]
    have hU4 : inA (Tm G 6 ![a0, a1, a2, a3, a4, a5]) f.j 4 = decide (a4 ∈ Aset G r f.j) := by
      rw [inA_Tm G _ f.j 4 (by decide), hr]; rfl
    have hU5 : inA (Tm G 6 ![a0, a1, a2, a3, a4, a5]) f.j 5 = decide (a5 ∈ Aset G r f.j) := by
      rw [inA_Tm G _ f.j 5 (by decide), hr]; rfl
    have he : adjM 6 (Tm G 6 ![a0, a1, a2, a3, a4, a5]) 4 5 = decide (G.Adj a4 a5) :=
      adjM_Tm G pairsOK6 _ (by decide)
    unfold flagVal
    rw [hs]
    by_cases hh : Tm G 4 r = f.rho
    · rw [if_pos hh, if_pos hh, lowQ_cast, b2q_cast, b2q_cast, b2q_cast, hU4, hU5, he]
      by_cases h4 : a4 ∈ Aset G r f.j <;> by_cases h5 : a5 ∈ Aset G r f.j <;>
        by_cases he' : G.Adj a4 a5 <;> simp [h4, h5, he', adj]
    · rw [if_neg hh, if_neg hh, Rat.cast_zero]
  by_cases hh : Tm G 4 r = f.rho
  · have hfv' : ∀ a4 a5, (flagVal d0 f (Tm G 6 ![a0, a1, a2, a3, a4, a5]) : ℝ) =
        lowR d0 f.z f.pos (if a4 ∈ Aset G r f.j then 1 else 0)
          (if a5 ∈ Aset G r f.j then 1 else 0) (adj G a4 a5) := fun a4 a5 => by
      rw [hfv, if_pos hh]
    simp only [hfv']
    rw [inner_flag G hw1]
    exact (Lval_neg G hw hw1 hβ _ f.pos hτ hD hz).le
  · have hfv' : ∀ a4 a5, (flagVal d0 f (Tm G 6 ![a0, a1, a2, a3, a4, a5]) : ℝ) = 0 :=
      fun a4 a5 => by rw [hfv, if_neg hh]
    simp [hfv']

theorem sq_two {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ℝ) :
    ∑ i, W i * ∑ j, W j * (g i * g j) = (∑ i, W i * g i) ^ 2 := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem sq_four {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ι → ℝ) :
    ∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * (g a b * g c d) =
      (∑ a, W a * ∑ b, W b * g a b) ^ 2 := by
  rw [sq]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem sq_six {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ι → ι → ℝ) :
    ∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * ∑ e, W e * ∑ f, W f * (g a b c * g d e f) =
      (∑ a, W a * ∑ b, W b * ∑ c, W c * g a b c) ^ 2 := by
  rw [sq]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **Squares.** Every square row has nonnegative expectation (the two blocks are independent
given the roots). -/
theorem sq_exp_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (q : Sq) :
    0 ≤ ∑ x : Fin 6 → V, mu6 w x * ((sqZ q (Tm G 6 x) : ℤ) : ℝ) := by
  rw [sum6]
  obtain ⟨⟨s, hs⟩, c, vals⟩ := q
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs' with rfl | rfl | rfl
  · -- r = 0: blocks {0,1,2} and {3,4,5}
    have hq : ∀ a0 a1 a2 a3 a4 a5 : V,
        ((sqZ ⟨⟨0, hs⟩, c, vals⟩ (Tm G 6 ![a0, a1, a2, a3, a4, a5]) : ℤ) : ℝ) =
          (lookZ vals (Tm G 3 ![a0, a1, a2]) : ℝ) * (lookZ vals (Tm G 3 ![a3, a4, a5]) : ℝ) := by
      intro a0 a1 a2 a3 a4 a5
      have e1 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ ![0, 1, 2] = ![a0, a1, a2] := by
        funext i; fin_cases i <;> rfl
      have e2 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ ![3, 4, 5] = ![a3, a4, a5] := by
        funext i; fin_cases i <;> rfl
      show ((lookZ vals (sub 6 3 (Tm G 6 _) ![0, 1, 2]) *
        lookZ vals (sub 6 3 (Tm G 6 _) ![3, 4, 5]) : ℤ) : ℝ) = _
      rw [sub_Tm G pairsOK6 _ _ (by decide), sub_Tm G pairsOK6 _ _ (by decide), e1, e2,
        Int.cast_mul]
    simp only [hq]
    exact le_of_le_of_eq (sq_nonneg _)
      (sq_six w fun a b c => (lookZ vals (Tm G 3 ![a, b, c]) : ℝ)).symm
  · -- r = 2: blocks {0,1,2,3} and {0,1,4,5}
    refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
    refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
    have hq : ∀ a2 a3 a4 a5 : V,
        ((sqZ ⟨⟨1, hs⟩, c, vals⟩ (Tm G 6 ![a0, a1, a2, a3, a4, a5]) : ℤ) : ℝ) =
          (lookZ vals (Tm G 4 ![a0, a1, a2, a3]) : ℝ) *
            (lookZ vals (Tm G 4 ![a0, a1, a4, a5]) : ℝ) := by
      intro a2 a3 a4 a5
      have e1 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ ![0, 1, 2, 3] = ![a0, a1, a2, a3] := by
        funext i; fin_cases i <;> rfl
      have e2 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ ![0, 1, 4, 5] = ![a0, a1, a4, a5] := by
        funext i; fin_cases i <;> rfl
      show ((lookZ vals (sub 6 4 (Tm G 6 _) ![0, 1, 2, 3]) *
        lookZ vals (sub 6 4 (Tm G 6 _) ![0, 1, 4, 5]) : ℤ) : ℝ) = _
      rw [sub_Tm G pairsOK6 _ _ (by decide), sub_Tm G pairsOK6 _ _ (by decide), e1, e2,
        Int.cast_mul]
    simp only [hq]
    exact le_of_le_of_eq (sq_nonneg _)
      (sq_four w fun b c => (lookZ vals (Tm G 4 ![a0, a1, b, c]) : ℝ)).symm
  · -- r = 4: blocks {0,1,2,3,4} and {0,1,2,3,5}
    refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
    refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
    refine sum_nonneg fun a2 _ => mul_nonneg (hw a2) ?_
    refine sum_nonneg fun a3 _ => mul_nonneg (hw a3) ?_
    have hq : ∀ a4 a5 : V,
        ((sqZ ⟨⟨2, hs⟩, c, vals⟩ (Tm G 6 ![a0, a1, a2, a3, a4, a5]) : ℤ) : ℝ) =
          (lookZ vals (Tm G 5 ![a0, a1, a2, a3, a4]) : ℝ) *
            (lookZ vals (Tm G 5 ![a0, a1, a2, a3, a5]) : ℝ) := by
      intro a4 a5
      have e1 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ ![0, 1, 2, 3, 4] =
          ![a0, a1, a2, a3, a4] := by
        funext i; fin_cases i <;> rfl
      have e2 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → V) ∘ ![0, 1, 2, 3, 5] =
          ![a0, a1, a2, a3, a5] := by
        funext i; fin_cases i <;> rfl
      show ((lookZ vals (sub 6 5 (Tm G 6 _) ![0, 1, 2, 3, 4]) *
        lookZ vals (sub 6 5 (Tm G 6 _) ![0, 1, 2, 3, 5]) : ℤ) : ℝ) = _
      rw [sub_Tm G pairsOK6 _ _ (by decide), sub_Tm G pairsOK6 _ _ (by decide), e1, e2,
        Int.cast_mul]
    simp only [hq]
    exact le_of_le_of_eq (sq_nonneg _)
      (sq_two w fun b => (lookZ vals (Tm G 5 ![a0, a1, a2, a3, b]) : ℝ)).symm

theorem Phi_cast (C : Cert) (m : ℕ) : (Phi C m : ℝ) =
    (C.flags.map fun f => (f.lam : ℝ) * (flagVal C.d0 f m : ℝ)).sum +
      (C.t : ℝ) * ((b2q (adjM 6 m 0 1) : ℝ) - C.d0) -
      (C.sqs.map fun q => (q.c : ℝ) * ((sqZ q m : ℤ) : ℝ)).sum := by
  simp only [Phi, PhiFT, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_list_sum, List.map_map,
    Function.comp_def, Rat.cast_intCast]

theorem exp_list {α : Type*} (w : V → ℝ) (L : List α) (c : α → ℝ) (F : α → (Fin 6 → V) → ℝ) :
    ∑ x : Fin 6 → V, mu6 w x * (L.map fun a => c a * F a x).sum =
      (L.map fun a => c a * ∑ x : Fin 6 → V, mu6 w x * F a x).sum := by
  calc ∑ x : Fin 6 → V, mu6 w x * (L.map fun a => c a * F a x).sum
      = ∑ x : Fin 6 → V, (L.map fun a => mu6 w x * (c a * F a x)).sum :=
        sum_congr rfl fun x _ => (List.sum_map_mul_left ..).symm
    _ = (L.map fun a => ∑ x : Fin 6 → V, mu6 w x * (c a * F a x)).sum := sum_list_swap _ _ _
    _ = (L.map fun a => c a * ∑ x : Fin 6 → V, mu6 w x * F a x).sum := by
        congr 1
        refine List.map_congr_left fun a _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

/-- **`E Φ ≤ 0` when `β > 1/50` and `D ≤ d₀`.** -/
theorem exp_Phi_nonpos (C : Cert) (hconv : convOK C = true) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2)) (hD : avgDeg G w ≤ C.d0) :
    ∑ x : Fin 6 → V, mu6 w x * (Phi C (Tm G 6 x) : ℝ) ≤ 0 := by
  simp only [convOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hconv
  obtain ⟨⟨⟨hτ, ht⟩, hfl⟩, hsq⟩ := hconv
  have hτ' : (4 / 25 : ℝ) ≤ C.d0 := by
    have : ((4 / 25 : ℚ) : ℝ) ≤ C.d0 := by exact_mod_cast hτ
    simpa using this
  have ht' : (0 : ℝ) ≤ C.t := by exact_mod_cast ht
  simp only [Phi_cast, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [exp_list w C.flags (fun f => (f.lam : ℝ)) (fun f x => (flagVal C.d0 f (Tm G 6 x) : ℝ)),
    exp_list w C.sqs (fun q => (q.c : ℝ)) (fun q x => ((sqZ q (Tm G 6 x) : ℤ) : ℝ))]
  have hF := list_sum_nonpos C.flags
    (fun f => (f.lam : ℝ) * ∑ x : Fin 6 → V, mu6 w x * (flagVal C.d0 f (Tm G 6 x) : ℝ))
    (fun f hf => by
      obtain ⟨hl, hz⟩ := hfl f hf
      exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hl)
        (flag_exp_nonpos G hw hw1 hβ C.d0 f hτ' hD (by exact_mod_cast hz)))
  have hS := list_sum_nonneg C.sqs
    (fun q => (q.c : ℝ) * ∑ x : Fin 6 → V, mu6 w x * ((sqZ q (Tm G 6 x) : ℤ) : ℝ))
    (fun q hq => mul_nonneg (by exact_mod_cast hsq q hq) (sq_exp_nonneg G hw q))
  have e1 : ∑ x : Fin 6 → V, mu6 w x * ((C.t : ℝ) * (b2q (adjM 6 (Tm G 6 x) 0 1) : ℝ)) =
      (C.t : ℝ) * avgDeg G w := by
    rw [← e01_exp G hw1, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have e2 : ∑ x : Fin 6 → V, mu6 w x * ((C.t : ℝ) * (C.d0 : ℝ)) = (C.t : ℝ) * C.d0 := by
    rw [← sum_mul, sum_mu6 hw1, one_mul]
  have hT' : (C.t : ℝ) * (avgDeg G w - C.d0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht' (by linarith)
  linarith

/-- **Certificate ⟹ theorem.** For any certificate passing the finite checks, every finite
triangle-free graph with a probability weighting and `D ≤ d₀` has `β(G, w, 1/2) ≤ 1/50`. -/
theorem cert_sound (C : Cert) (reps : List ℕ) (glob : List (ℕ × ℕ × ℕ)) (η : ℚ) (hη : 0 < η)
    (hconv : convOK C = true) (hglob : globOK reps glob = true)
    (horb : ∀ k < reps.length, orbitOK C glob η k = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hD : avgDeg G w ≤ C.d0) : beta G w (1 / 2) ≤ 1 / 50 := by
  by_contra hβ
  push Not at hβ
  have h1 := avg_ge G hglob horb htf hw hw1
  have h2 := exp_Phi_nonpos G C hconv hw hw1 hβ hD
  have : (0 : ℝ) < η := by exact_mod_cast hη
  linarith

end Sem

end E128.Six

#print axioms E128.Six.cert_sound
