import E128.EightChecks

/-!
# Phase 6: soundness of the eight-label checks

For an arbitrary certificate `C : Cert8`, orbit tables `T : Tab8` and a list of state pieces
`PL` whose runs return the literals `AL`, the finite checks imply: `D ≤ d₀` gives `β ≤ 1/50`
(`cert8_sound`).

* **Enumeration.** The masks of the labelled graphs produced by `leaves` over all states are
  exactly `genD 8` (`leaves_eq`, `masks_eq`), which has no repetitions and contains the
  mask of every eight samples (`genD_nodup`, `TmC_mem_genD`).
* **Orbits.** For every produced labelled graph, the propagated index `k` satisfies
  `mask = ρ·R₈[k]` with `ρ` injective (`leaf_orbit`), so it has the probability of `R₈[k]`.
* **Sums.** The packed accumulators give the exact orbit sums of `Q·Φ − 1` (no slot overflow);
  `finOK8` checks that each is `≥ 0`. Hence `E[Q·Φ − 1] ≥ 0`.
* **Semantics.** If `β > 1/50` and `D ≤ d₀`, every row has `E ≤ 0` and every square `E ≥ 0`, so
  `E[Q·Φ − 1] ≤ −1`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.Eight

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt lowQ lowR lowQ_cast b2q b2q_cast tauQ
  Lval inner_flag Lval_neg sum_cons_split sq_two sq_four sq_six sum_list_swap list_sum_ind
  list_regroup list_sum_nonpos list_sum_nonneg)
open E128.Seven (pairsC cC maskC adjC pairMask idx3 TmC PairsCOK testBit_maskC testBit_maskC'
  adjC_comm adjC_maskC maskC_succ length_pairsC bitsToNat_append TmC_symm bnum fld fld_bits)

/-! ## List combinators -/

theorem lmap_eq {α β : Type} (f : α → β) (l : List α) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => show f x :: lmap f l = _; rw [ih]; rfl

theorem lfilter_eq {α : Type} (p : α → Bool) (l : List α) : lfilter p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (p x) (x :: lfilter p l) (lfilter p l) = _
    rw [ih, List.filter_cons]
    cases p x <;> rfl

theorem lapp_eq {α : Type} (l1 l2 : List α) : lapp l1 l2 = l1 ++ l2 := by
  induction l1 with
  | nil => rfl
  | cons x l ih => show x :: lapp l l2 = _; rw [ih]; rfl

theorem lflat_eq {α β : Type} (f : α → List β) (l : List α) : lflat f l = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x l ih => show lapp (f x) (lflat f l) = _; rw [lapp_eq, ih, List.flatMap_cons]

theorem psum_eq (L : List (ℕ × ℕ)) : psum L = ((L.map Prod.fst).sum, (L.map Prod.snd).sum) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    show (Nat.add x.1 (psum L).1, Nat.add x.2 (psum L).2) = _
    rw [ih]; simp

theorem slot_eq (w P k : ℕ) : slot w P k = P / 2 ^ (w * k) % 2 ^ w := by
  show P >>> (w * k) % 2 ^ w = _
  rw [Nat.shiftRight_eq_div_pow]

/-! ## Colex positions -/

theorem pairsCOK6 : PairsCOK 6 := by decide
theorem pairsCOK7 : PairsCOK 7 := by decide
theorem pairsCOK8 : PairsCOK 8 := by decide

theorem lt_of_mem_pairsC6 : ∀ p ∈ pairsC 6, p.1 < p.2 := by decide
theorem lt_of_mem_pairsC7 : ∀ p ∈ pairsC 7, p.1 < p.2 := by decide
theorem lt_of_mem_pairsC8 : ∀ p ∈ pairsC 8, p.1 < p.2 := by decide

/-- Every position `k < cC n` holds the pair `(i, j)` with `k = cC j + i`. -/
def PosOK (n : ℕ) : Prop :=
  ∀ k : Fin (cC n), ∀ p : Fin n × Fin n, (pairsC n)[k.val]? = some p →
    cC p.2.val + p.1.val = k.val ∧ p.1 < p.2

instance (n : ℕ) : Decidable (PosOK n) := by unfold PosOK; infer_instance

theorem posOK6 : PosOK 6 := by decide
theorem posOK7 : PosOK 7 := by decide

theorem pos_of_get {n : ℕ} (hp : PosOK n) {k : ℕ} {p : Fin n × Fin n}
    (h : (pairsC n)[k]? = some p) : cC p.2.val + p.1.val = k ∧ p.1 < p.2 := by
  have hk : k < cC n := by
    rw [← length_pairsC n]
    exact (List.getElem?_eq_some_iff.1 h).1
  exact hp ⟨k, hk⟩ p h

theorem cC_succ (n : ℕ) : cC (n + 1) = cC n + n := rfl

theorem cC_mono {a b : ℕ} (h : a ≤ b) : cC a ≤ cC b := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [cC_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [Nat.le_antisymm h h']

theorem cC_lt {i j n : ℕ} (hij : i < j) (hjn : j < n) : cC j + i < cC n :=
  lt_of_lt_of_le (show cC j + i < cC (j + 1) by rw [cC_succ]; omega) (cC_mono (by omega))

/-! ## Extensions -/

theorem testBit_ext_lo {n m S k : ℕ} (hm : m < 2 ^ cC n) (hk : k < cC n) :
    (ext n m S).testBit k = m.testBit k := by
  rw [ext, Nat.add_comm, Nat.testBit_two_pow_mul_add S hm, if_pos hk]

theorem testBit_ext_hi {n m S : ℕ} (hm : m < 2 ^ cC n) (i : ℕ) :
    (ext n m S).testBit (cC n + i) = S.testBit i := by
  rw [ext, Nat.add_comm, Nat.testBit_two_pow_mul_add S hm, if_neg (by omega), Nat.add_sub_cancel_left]

theorem ext_lt {n m S : ℕ} (hm : m < 2 ^ cC n) (hS : S < 2 ^ n) : ext n m S < 2 ^ cC (n + 1) := by
  rw [ext, cC_succ, pow_add]
  calc m + 2 ^ cC n * S < 2 ^ cC n + 2 ^ cC n * S := Nat.add_lt_add_right hm _
    _ = 2 ^ cC n * (S + 1) := by ring
    _ ≤ 2 ^ cC n * 2 ^ n := Nat.mul_le_mul_left _ hS

theorem adjC_ext_lo {n m S a b : ℕ} (hm : m < 2 ^ cC n) (ha : a < n) (hb : b < n) :
    adjC (ext n m S) a b = adjC m a b := by
  unfold adjC
  by_cases h1 : a < b
  · rw [if_pos h1, if_pos h1, testBit_ext_lo hm (cC_lt h1 hb)]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : b < a
    · rw [if_pos h2, if_pos h2, testBit_ext_lo hm (cC_lt h2 ha)]
    · rw [if_neg h2, if_neg h2]

theorem adjC_ext_hi {n m S a : ℕ} (hm : m < 2 ^ cC n) (ha : a < n) :
    adjC (ext n m S) a n = S.testBit a := by
  unfold adjC
  rw [if_pos ha, testBit_ext_hi hm]

theorem ext_mod {n m S : ℕ} (hm : m < 2 ^ cC n) : ext n m S % 2 ^ cC n = m := by
  rw [ext, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

theorem ext_div {n m S : ℕ} (hm : m < 2 ^ cC n) : ext n m S / 2 ^ cC n = S := by
  rw [ext, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm, zero_add]

/-! ## Independence -/

theorem indepB_iff {n : ℕ} (hn : PairsCOK n) (hp : PosOK n) (m S : ℕ) :
    indepB n m S = true ↔ ∀ i j, i < j → j < n → adjC m i j = true → S.testBit i = true →
      S.testBit j = false := by
  unfold indepB
  rw [beq_iff_eq]
  constructor
  · intro h i j hij hjn ha hi
    have h1 := congrArg (fun x => x.testBit (cC j + i)) h
    simp only [Nat.testBit_land, Nat.zero_testBit] at h1
    have h2 := testBit_maskC hn (fun a b => S.testBit a && S.testBit b)
      (i := ⟨i, by omega⟩) (j := ⟨j, hjn⟩) (Fin.lt_def.2 hij)
    simp only at h2
    rw [pairMask, h2] at h1
    unfold adjC at ha
    rw [if_pos hij] at ha
    rw [ha, hi] at h1
    simpa using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, Nat.zero_testBit, pairMask, testBit_maskC']
    rcases hk : (pairsC n)[k]? with _ | ⟨i, j⟩
    · simp
    · obtain ⟨hk', hij⟩ := pos_of_get hp hk
      simp only [Option.map_some, Option.getD_some]
      have ha : m.testBit k = adjC m i j := by
        unfold adjC; rw [if_pos (Fin.lt_def.1 hij), hk']
      rw [ha]
      cases hA : adjC m i j
      · simp
      · cases hI : S.testBit i
        · simp
        · simp [h i j (Fin.lt_def.1 hij) j.isLt hA hI]

/-! ## Images under coded maps -/

theorem testBit_foldr_lor (L : List ℕ) (k : ℕ) :
    (L.foldr (· ||| ·) 0).testBit k = L.any fun x => x.testBit k := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.foldr_cons, Nat.testBit_lor, ih]

theorem foldr_lor_lt (L : List ℕ) (n : ℕ) (h : ∀ x ∈ L, x < 2 ^ n) :
    L.foldr (· ||| ·) 0 < 2 ^ n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons]
    exact Nat.or_lt_two_pow (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem decodeP_val (n c : ℕ) (i : Fin n) : (decodeP n c i).val = c / n ^ i.val % n := rfl

theorem permOKN_inj {n c : ℕ} (h : permOKN n c = true) : Function.Injective (decodeP n c) := by
  intro a b hab
  simp only [permOKN, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h a b with h | h
  · exact h
  · exact absurd hab h

theorem imgc_lt (n c S : ℕ) : imgc n c S < 2 ^ n := by
  apply foldr_lor_lt
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · rcases n with _ | n
    · simp at hi
    · exact Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by omega))
  · positivity

theorem testBit_imgc {n c : ℕ} (h : permOKN n c = true) (S : ℕ) (i : Fin n) :
    (imgc n c S).testBit (decodeP n c i) = S.testBit i := by
  have hinj := permOKN_inj h
  rw [imgc, testBit_foldr_lor]
  cases hS : S.testBit i
  · rw [List.any_eq_false]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj' := List.mem_range.1 hj
    split_ifs with hb
    · rw [Nat.testBit_two_pow, decide_eq_true_eq]
      intro he
      have : (⟨j, hj'⟩ : Fin n) = i := hinj (Fin.ext (by rw [decodeP_val, decodeP_val]; exact he))
      subst this
      simp_all
    · simp
  · rw [List.any_eq_true]
    refine ⟨_, List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩, ?_⟩
    rw [if_pos hS, Nat.testBit_two_pow, decodeP_val]
    simp

/-! ## Relabelling -/

theorem permN_maskC {n : ℕ} (hn : PairsCOK n) (hlt : ∀ p ∈ pairsC n, p.1 < p.2)
    (A : Fin n → Fin n → Bool) (hA : ∀ i j, A i j = A j i) (σ : Fin n → Fin n)
    (hσ : Function.Injective σ) :
    permN n (maskC n A) σ = maskC n fun i j => A (σ i) (σ j) := by
  unfold permN maskC
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact adjC_maskC hn A hA (hσ.ne (hlt p hp).ne)

theorem permN_permN {n : ℕ} (hn : PairsCOK n) (hlt : ∀ p ∈ pairsC n, p.1 < p.2) (m : ℕ)
    (σ τ : Fin n → Fin n) (hτ : Function.Injective τ) :
    permN n (permN n m σ) τ = permN n m (σ ∘ τ) :=
  permN_maskC hn hlt _ (fun i j => adjC_comm m (σ i) (σ j)) τ hτ

theorem permN_lt (n m : ℕ) (σ : Fin n → Fin n) : permN n m σ < 2 ^ cC n := by
  have := bitsToNat_lt ((pairsC n).map fun p => adjC m (σ p.1) (σ p.2))
  rwa [List.length_map, length_pairsC] at this

/-- `σ` extended by `n ↦ n`. -/
def hat {n : ℕ} (σ : Fin n → Fin n) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then (σ ⟨i.val, h⟩).castSucc else Fin.last n

theorem hat_castSucc {n : ℕ} (σ : Fin n → Fin n) (i : Fin n) : hat σ i.castSucc = (σ i).castSucc := by
  simp [hat]

theorem hat_last {n : ℕ} (σ : Fin n → Fin n) : hat σ (Fin.last n) = Fin.last n := by
  simp [hat]

theorem hat_inj {n : ℕ} {σ : Fin n → Fin n} (hσ : Function.Injective σ) :
    Function.Injective (hat σ) := by
  intro a b h
  unfold hat at h
  split_ifs at h with ha hb hb
  · have := hσ (Fin.castSucc_injective _ h)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · exact absurd (congrArg Fin.val h) (by simp; omega)
  · exact absurd (congrArg Fin.val h) (by simp; omega)
  · exact Fin.ext (by omega)

theorem bitsToNat_finRange {n T : ℕ} (hT : T < 2 ^ n) :
    bitsToNat ((List.finRange n).map fun i => T.testBit i.val) = T := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < n
  · rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_finRange]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by norm_num)
      (by omega)))).symm

/-- **Extension of a relabelled mask.** -/
theorem ext_perm {n m T S : ℕ} (hm : m < 2 ^ cC n) (hT : T < 2 ^ n) (σ : Fin n → Fin n)
    (hS : ∀ i : Fin n, S.testBit (σ i) = T.testBit i) :
    ext n (permN n m σ) T = permN (n + 1) (ext n m S) (hat σ) := by
  conv_rhs => rw [permN, maskC_succ]
  simp only [hat_castSucc, hat_last, Fin.coe_castSucc, Fin.val_last]
  rw [ext]
  congr 1
  · unfold permN maskC
    congr 1
    refine List.map_congr_left fun p _ => ?_
    exact (adjC_ext_lo hm (σ p.1).isLt (σ p.2).isLt).symm
  · congr 1
    conv_lhs => rw [← bitsToNat_finRange hT]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [adjC_ext_hi hm (σ i).isLt, hS]

/-- **Independence is carried along a relabelling.** -/
theorem indep_perm {n : ℕ} (hn : PairsCOK n) (hp : PosOK n) (hlt : ∀ p ∈ pairsC n, p.1 < p.2)
    {R S X : ℕ} {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    (hX : ∀ i : Fin n, X.testBit (σ i) = S.testBit i) (hind : indepB n (permN n R σ) S = true) :
    indepB n R X = true := by
  rw [indepB_iff hn hp] at hind ⊢
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.1 hσ
  intro a b hab hbn hadj ha
  by_contra hb
  rw [Bool.not_eq_false] at hb
  obtain ⟨i, hi⟩ := hsurj ⟨a, by omega⟩
  obtain ⟨j, hj⟩ := hsurj ⟨b, hbn⟩
  have hij : i ≠ j := by
    rintro rfl; rw [hi] at hj; have := congrArg Fin.val hj; simp at this; omega
  have hSi : S.testBit i = true := by rw [← hX i, hi]; exact ha
  have hSj : S.testBit j = true := by rw [← hX j, hj]; exact hb
  have hm : adjC (permN n R σ) i j = true := by
    rw [permN, adjC_maskC hn _ (fun i j => adjC_comm R _ _) hij, hi, hj]
    exact hadj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · have := hind i j h j.isLt hm hSi; rw [hSj] at this; exact absurd this (by simp)
  · rw [adjC_comm] at hm
    have := hind j i h i.isLt hm hSj; rw [hSi] at this; exact absurd this (by simp)

/-! ## Depth-first generation -/

theorem genD_succ (n : ℕ) : genD (n + 1) =
    (genD n).flatMap fun m => ((List.range (2 ^ n)).filter (indepB n m)).map (ext n m) := rfl

theorem genD_lt : ∀ n, ∀ m ∈ genD n, m < 2 ^ cC n
  | 0, m, hm => by simp [genD] at hm; simp [hm, cC]
  | n + 1, m, hm => by
    rw [genD_succ] at hm
    obtain ⟨m', hm', hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hm
    exact ext_lt (genD_lt n m' hm') (List.mem_range.1 (List.mem_filter.1 hS).1)

theorem genD_nodup : ∀ n, (genD n).Nodup
  | 0 => by simp [genD]
  | n + 1 => by
    rw [genD_succ, List.nodup_flatMap]
    refine ⟨fun m hm => List.Nodup.map (fun a b h => ?_) ((List.nodup_range).filter _), ?_⟩
    · have := congrArg (· / 2 ^ cC n) h
      simp only [ext_div (genD_lt n m hm)] at this
      exact this
    refine List.Nodup.pairwise_of_forall_ne (genD_nodup n) fun a ha b hb hab => ?_
    intro x hxa hxb
    obtain ⟨Sa, _, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨Sb, _, hx⟩ := List.mem_map.1 hxb
    have := congrArg (· % 2 ^ cC n) hx
    simp only [ext_mod (genD_lt n a ha), ext_mod (genD_lt n b hb)] at this
    exact hab this.symm

section Sem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem TmC_succ {n : ℕ} (x : Fin (n + 1) → V) :
    TmC G (n + 1) x = ext n (TmC G n fun i => x i.castSucc)
      (bitsToNat ((List.finRange n).map fun i => decide (G.Adj (x i.castSucc) (x (Fin.last n))))) := by
  unfold TmC; rw [maskC_succ]; rfl

theorem TmC_lt (n : ℕ) (x : Fin n → V) : TmC G n x < 2 ^ cC n := by
  have := bitsToNat_lt ((pairsC n).map fun p => decide (G.Adj (x p.1) (x p.2)))
  rwa [List.length_map, length_pairsC] at this

theorem TmC_mem_genD (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ∀ n (x : Fin n → V), TmC G n x ∈ genD n
  | 0, x => by show maskC 0 _ ∈ [0]; simp [maskC, pairsC, bitsToNat]
  | n + 1, x => by
    rw [TmC_succ, genD_succ]
    set S := bitsToNat ((List.finRange n).map fun i => decide (G.Adj (x i.castSucc) (x (Fin.last n))))
    have hSb : ∀ i : Fin n, S.testBit i = decide (G.Adj (x i.castSucc) (x (Fin.last n))) :=
      fun i => E128.Seven.bitsToNat_ofFn_testBit _ i
    have hSlt : S < 2 ^ n := by simpa using bitsToNat_lt ((List.finRange n).map fun i =>
      decide (G.Adj (x i.castSucc) (x (Fin.last n))))
    have hind : indepB n (TmC G n fun i => x i.castSucc) S = true := by
      unfold indepB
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
    exact List.mem_flatMap.2 ⟨_, TmC_mem_genD htf n _,
      List.mem_map.2 ⟨S, List.mem_filter.2 ⟨List.mem_range.2 hSlt, hind⟩, rfl⟩⟩

end Sem

/-! ## The labelled graphs below a state -/

def I6 (m6 : ℕ) : List ℕ := (List.range 64).filter (indepB 6 m6)
def I7 (m7 : ℕ) : List ℕ := (List.range 128).filter (indepB 7 m7)

/-- The propagated orbit index of `(m6, S6, S7)` below the state `st`. -/
def korb (T : Tab8) (st : ℕ × ℕ × ℕ) (S6 S7 : ℕ) : ℕ :=
  let e := slot T.W6 (slot (Nat.mul T.W6 64) T.E6 st.2.1) (imgc 6 st.2.2 S6)
  slot 9 (slot 1152 T.E7 (Nat.mod e 128))
    (slot 7 (slot 896 T.IM (Nat.div e 128)) (imgc 6 st.2.2 (S7 % 64) + 64 * (S7 / 64)))

def leafOf (C : Cert8) (T : Tab8) (st : ℕ × ℕ × ℕ) (S6 S7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (ext 7 (ext 6 st.1 S6) S7, korb T st S6 S7, val C st.1 S6 S7)

theorem testBit_64_add {T : ℕ} (hT : T < 64) (i : ℕ) :
    (64 + T).testBit i = if i < 6 then T.testBit i else (1 : ℕ).testBit (i - 6) := by
  have := Nat.testBit_two_pow_mul_add 1 (show T < 2 ^ 6 by simpa using hT) i
  simpa using this

theorem indep7_lo {m6 S6 T : ℕ} (hm : m6 < 2 ^ 15) (hT : T < 64) :
    indepB 7 (ext 6 m6 S6) T = indepB 6 m6 T := by
  have hm' : m6 < 2 ^ cC 6 := hm
  rw [Bool.eq_iff_iff, indepB_iff pairsCOK7 posOK7, indepB_iff pairsCOK6 posOK6]
  have h6 : T.testBit 6 = false := Nat.testBit_lt_two_pow (by simpa using hT)
  constructor
  · intro h i j hij hj ha hi
    exact h i j hij (by omega) (by rw [adjC_ext_lo hm' (by omega) hj]; exact ha) hi
  · intro h i j hij hj ha hi
    rcases Nat.lt_or_ge j 6 with hj6 | hj6
    · exact h i j hij hj6 (by rw [adjC_ext_lo hm' (by omega) hj6] at ha; exact ha) hi
    · rw [show j = 6 by omega]; exact h6

theorem indep7_hi {m6 S6 T : ℕ} (hm : m6 < 2 ^ 15) (hS : S6 < 64) (hT : T < 64) :
    indepB 7 (ext 6 m6 S6) (64 + T) = (indepB 6 m6 T && (T &&& S6 == 0)) := by
  have hm' : m6 < 2 ^ cC 6 := hm
  have hb : ∀ i, i < 6 → (64 + T).testBit i = T.testBit i := fun i hi => by
    rw [testBit_64_add hT, if_pos hi]
  have hb6 : (64 + T).testBit 6 = true := by rw [testBit_64_add hT]; rfl
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, indepB_iff pairsCOK7 posOK7,
    indepB_iff pairsCOK6 posOK6]
  constructor
  · intro h
    refine ⟨fun i j hij hj ha hi => ?_, ?_⟩
    · have := h i j hij (by omega) (by rw [adjC_ext_lo hm' (by omega) hj]; exact ha)
        (by rw [hb i (by omega)]; exact hi)
      rwa [hb j hj] at this
    · apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_land, Nat.zero_testBit]
      rcases Nat.lt_or_ge k 6 with hk | hk
      · cases hTk : T.testBit k
        · rfl
        · cases hSk : S6.testBit k
          · rfl
          · have := h k 6 hk (by omega) (by rw [adjC_ext_hi hm' hk]; exact hSk)
              (by rw [hb k hk]; exact hTk)
            rw [hb6] at this; exact absurd this (by simp)
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (by
          calc 64 = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk))]
        rfl
  · rintro ⟨h, hTS⟩ i j hij hj ha hi
    rcases Nat.lt_or_ge j 6 with hj6 | hj6
    · rw [hb j hj6]
      exact h i j hij hj6 (by rw [adjC_ext_lo hm' (by omega) hj6] at ha; exact ha)
        (by rw [hb i (by omega)] at hi; exact hi)
    · exfalso
      obtain rfl : j = 6 := by omega
      rw [adjC_ext_hi hm' hij] at ha
      rw [hb i hij] at hi
      have := congrArg (fun x => x.testBit i) hTS
      simp only [Nat.testBit_land, Nat.zero_testBit, hi, ha] at this
      exact absurd this (by simp)

theorem I7_ext {m6 S6 : ℕ} (hm : m6 < 2 ^ 15) (hS : S6 < 64) :
    I7 (ext 6 m6 S6) = I6 m6 ++ ((I6 m6).filter fun T => T &&& S6 == 0).map (· + 64) := by
  unfold I7 I6
  rw [show (128 : ℕ) = 64 + 64 from rfl, List.range_add, List.filter_append, List.filter_map,
    List.filter_filter]
  congr 1
  · exact List.filter_congr fun T hT => indep7_lo hm (List.mem_range.1 hT)
  · rw [show (fun T => T + 64) = (fun T => 64 + T) from funext fun T => Nat.add_comm T 64]
    congr 1
    exact List.filter_congr fun T hT => by
      simp only [Function.comp]
      rw [indep7_hi hm hS (List.mem_range.1 hT), Bool.and_comm]

theorem mem_I6 {m6 S : ℕ} (h : S ∈ I6 m6) : S < 64 ∧ indepB 6 m6 S = true := by
  unfold I6 at h
  exact ⟨List.mem_range.1 (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩

theorem mem_I7 {m7 S : ℕ} (h : S ∈ I7 m7) : S < 128 ∧ indepB 7 m7 S = true := by
  unfold I7 at h
  exact ⟨List.mem_range.1 (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩

/-- **Canonical form of `leaves`.** -/
theorem leaves_eq (C : Cert8) (T : Tab8) (st : ℕ × ℕ × ℕ) (hm : st.1 < 2 ^ 15) :
    leaves C T st = (I6 st.1).flatMap fun S6 => (I7 (ext 6 st.1 S6)).map (leafOf C T st S6) := by
  unfold leaves
  simp only [lmap_eq, lfilter_eq, lapp_eq, lflat_eq, List.flatMap_map]
  refine List.flatMap_congr fun S6 hS6 => ?_
  rw [I7_ext hm (mem_I6 hS6).1, List.map_append, List.map_map, List.filter_map, List.map_map,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun S7 hS7 => ?_
    have h7 := (mem_I6 hS7).1
    simp only [Function.comp, leafOf, korb, Nat.mod_eq_of_lt h7, Nat.div_eq_of_lt h7, mul_zero,
      add_zero, Nat.add_eq]
  · refine List.map_congr_left fun S7 hS7 => ?_
    have h7 := (mem_I6 (List.mem_filter.1 hS7).1).1
    have e1 : (S7 + 64) % 64 = S7 := by omega
    have e2 : (S7 + 64) / 64 = 1 := by omega
    simp only [Function.comp, leafOf, korb, e1, e2, mul_one, Nat.add_eq]

/-! ## Orbits -/

theorem rep_lt {n : ℕ} {L : List ℕ} (h : repsOK n L = true) (k : ℕ) : L.getD k 0 < 2 ^ cC n := by
  by_cases hk : k < L.length
  · have hm : L.getD k 0 ∈ L := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    simp only [repsOK, List.all_eq_true, beq_iff_eq] at h
    rw [← h _ hm]
    exact permN_lt _ _ _
  · rw [List.getD_eq_default _ _ (by omega)]; positivity

theorem rep_norm {n : ℕ} {L : List ℕ} (h : repsOK n L = true) {k : ℕ} (hk : k < L.length) :
    permN n (L.getD k 0) (fun i => i) = L.getD k 0 := by
  have hm : L.getD k 0 ∈ L := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  simp only [repsOK, List.all_eq_true, beq_iff_eq] at h
  exact h _ hm

theorem testBit_lo6 {Y b : ℕ} (hY : Y < 64) (i : ℕ) (hi : i < 6) :
    (Y + 64 * b).testBit i = Y.testBit i := by
  rw [Nat.add_comm, show (64 : ℕ) = 2 ^ 6 by norm_num,
    Nat.testBit_two_pow_mul_add b (show Y < 2 ^ 6 by simpa using hY), if_pos hi]

theorem testBit_six {Y b : ℕ} (hY : Y < 64) : (Y + 64 * b).testBit 6 = b.testBit 0 := by
  rw [Nat.add_comm, show (64 : ℕ) = 2 ^ 6 by norm_num,
    Nat.testBit_two_pow_mul_add b (show Y < 2 ^ 6 by simpa using hY), if_neg (by omega)]

/-- **Orbit propagation.** The propagated index is the orbit of the labelled graph. -/
theorem leaf_orbit {T : Tab8} (hr6 : repsOK 6 T.R6 = true) (hr7 : repsOK 7 T.R7 = true)
    (he6 : ∀ k6 < T.R6.length, e6OK T k6 = true) (he7 : ∀ k7 < T.R7.length, e7OK T k7 = true)
    {st : ℕ × ℕ × ℕ} (hst : stOK T st = true) {S6 S7 : ℕ} (h6 : S6 ∈ I6 st.1)
    (h7 : S7 ∈ I7 (ext 6 st.1 S6)) :
    korb T st S6 S7 < T.R8.length ∧ ∃ ρ : Fin 8 → Fin 8, Function.Injective ρ ∧
      ext 7 (ext 6 st.1 S6) S7 = permN 8 (T.R8.getD (korb T st S6 S7) 0) ρ := by
  simp only [stOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
  obtain ⟨⟨hk6, hc6⟩, hm6⟩ := hst
  set k6 := st.2.1
  set c := st.2.2
  set R6k := T.R6.getD k6 0
  set σ := decodeP 6 c
  have hσ : Function.Injective σ := permOKN_inj hc6
  have hR6 : R6k < 2 ^ cC 6 := rep_lt hr6 k6
  obtain ⟨hS6lt, hS6i⟩ := mem_I6 h6
  obtain ⟨hS7lt, hS7i⟩ := mem_I7 h7
  -- level 6
  set X6 := imgc 6 c S6
  have hX6b : ∀ i : Fin 6, X6.testBit (σ i) = S6.testBit i := testBit_imgc hc6 S6
  have hX6lt : X6 < 64 := by simpa using imgc_lt 6 c S6
  have hX6i : indepB 6 R6k X6 = true := by
    rw [← hm6] at hS6i
    exact indep_perm pairsCOK6 posOK6 lt_of_mem_pairsC6 hσ hX6b hS6i
  have h := he6 k6 hk6
  unfold e6OK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h X6 hX6lt
  rw [hX6i] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hk7, hc7⟩, hE6⟩, hIM⟩ := h
  set e := slot T.W6 (slot (Nat.mul T.W6 64) T.E6 k6) X6
  set k7 := Nat.mod e 128
  set c7 := slot 20 T.TC (Nat.div e 128)
  set R7k := T.R7.getD k7 0
  set τ7 := decodeP 7 c7
  have hτ7 : Function.Injective τ7 := permOKN_inj hc7
  have hR7 : R7k < 2 ^ cC 7 := rep_lt hr7 k7
  set ρ7 := τ7 ∘ hat σ
  have hρ7 : Function.Injective ρ7 := hτ7.comp (hat_inj hσ)
  have hm7 : ext 6 st.1 S6 = permN 7 R7k ρ7 := by
    rw [← hm6, ext_perm hR6 (by simpa using hS6lt) σ hX6b, ← hE6,
      permN_permN pairsCOK7 lt_of_mem_pairsC7 _ _ _ (hat_inj hσ)]
  -- level 7
  set Y := imgc 6 c (S7 % 64)
  have hYlt : Y < 64 := by simpa using imgc_lt 6 c (S7 % 64)
  set X7 := Y + 64 * (S7 / 64)
  have hX7lt : X7 < 128 := by
    have : S7 / 64 ≤ 1 := by omega
    have : 64 * (S7 / 64) ≤ 64 := by omega
    omega
  set S'' := slot 7 (slot 896 T.IM (Nat.div e 128)) X7
  have hS''e : S'' = imgc 7 c7 X7 := hIM X7 hX7lt
  have hX7b : ∀ i : Fin 7, X7.testBit (hat σ i) = S7.testBit i := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [hat_castSucc, Fin.coe_castSucc, Fin.coe_castSucc, testBit_lo6 hYlt _ (σ i').isLt,
        testBit_imgc hc6, show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow]
      simp [i'.isLt]
    · simp only [hat_last, Fin.val_last]
      rw [testBit_six hYlt, show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.testBit_div_two_pow]
  have hS''b : ∀ i : Fin 7, S''.testBit (ρ7 i) = S7.testBit i := by
    intro i
    rw [hS''e]
    show (imgc 7 c7 X7).testBit (τ7 (hat σ i)) = _
    rw [testBit_imgc hc7, hX7b]
  have hS''i : indepB 7 R7k S'' = true := by
    rw [hm7] at hS7i
    exact indep_perm pairsCOK7 posOK7 lt_of_mem_pairsC7 hρ7 hS''b hS7i
  have hS''lt : S'' < 128 := by rw [hS''e]; simpa using imgc_lt 7 c7 X7
  have h := he7 k7 hk7
  unfold e7OK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h S'' hS''lt
  rw [hS''i] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hk8, hc8⟩, hE7⟩ := h
  have hk : korb T st S6 S7 = slot 9 (slot 1152 T.E7 k7) S'' := rfl
  rw [hk]
  refine ⟨hk8, decodeP 8 (slot 24 T.T8 (128 * k7 + S'')) ∘ hat ρ7,
    (permOKN_inj hc8).comp (hat_inj hρ7), ?_⟩
  rw [hm7, ext_perm hR7 (by simpa using hS7lt) ρ7 hS''b, ← hE7,
    permN_permN pairsCOK8 lt_of_mem_pairsC8 _ _ _ (hat_inj hρ7)]

/-! ## Probabilities and exchangeability -/

section Prob

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def mu8 (w : V → ℝ) (x : Fin 8 → V) : ℝ := ∏ i, w (x i)

noncomputable def Pm8 (w : V → ℝ) (m : ℕ) : ℝ :=
  ∑ x : Fin 8 → V, mu8 w x * (if TmC G 8 x = m then 1 else 0)

theorem mu8_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (x : Fin 8 → V) : 0 ≤ mu8 w x :=
  prod_nonneg fun i _ => hw _

theorem Pm8_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (m : ℕ) : 0 ≤ Pm8 G w m :=
  sum_nonneg fun x _ => mul_nonneg (mu8_nonneg hw x) (by split_ifs <;> norm_num)

theorem sum_mu8 {w : V → ℝ} (hw1 : ∑ v, w v = 1) : ∑ x : Fin 8 → V, mu8 w x = 1 := by
  unfold mu8
  rw [← Fintype.prod_sum (fun (_ : Fin 8) (v : V) => w v)]
  simp [hw1]

theorem permN_TmC (x : Fin 8 → V) (σ : Fin 8 → Fin 8) (hσ : Function.Injective σ) :
    permN 8 (TmC G 8 x) σ = TmC G 8 (x ∘ σ) :=
  permN_maskC pairsCOK8 lt_of_mem_pairsC8 _ (TmC_symm G x) σ hσ

/-- **Exchangeability.** -/
theorem Pm8_perm (w : V → ℝ) {R : ℕ} (hR : permN 8 R (fun i => i) = R) {σ : Fin 8 → Fin 8}
    (hσ : Function.Injective σ) : Pm8 G w (permN 8 R σ) = Pm8 G w R := by
  set e : Equiv.Perm (Fin 8) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have hse : ∀ i, σ (e.symm i) = i := fun i => e.apply_symm_apply i
  have hes : ∀ i, e.symm (σ i) = i := fun i => e.symm_apply_apply i
  let E : (Fin 8 → V) ≃ (Fin 8 → V) :=
    { toFun := fun y => y ∘ σ
      invFun := fun y => y ∘ e.symm
      left_inv := fun y => by funext i; simp [hse]
      right_inv := fun y => by funext i; simp [hes] }
  unfold Pm8
  rw [← E.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have hmu : mu8 w (E y) = mu8 w y := Equiv.prod_comp e (fun i => w (y i))
  have hT : TmC G 8 (E y) = permN 8 (TmC G 8 y) σ := (permN_TmC G y σ hσ).symm
  rw [hmu, hT]
  have hiff : permN 8 (TmC G 8 y) σ = permN 8 R σ ↔ TmC G 8 y = R := by
    constructor
    · intro h
      have h2 : permN 8 (permN 8 (TmC G 8 y) σ) e.symm = permN 8 (permN 8 R σ) e.symm := by rw [h]
      rw [permN_permN pairsCOK8 lt_of_mem_pairsC8 _ σ e.symm e.symm.injective,
        permN_permN pairsCOK8 lt_of_mem_pairsC8 _ σ e.symm e.symm.injective] at h2
      have hid : σ ∘ e.symm = fun i => i := funext hse
      rw [hid, hR, permN_TmC G y (fun i => i) (fun a b h => h)] at h2
      exact h2
    · rintro rfl; rfl
  simp only [hiff]

end Prob

/-! ## All labelled graphs -/

/-- The labelled graphs of a list of pieces. -/
def allLeaves (C : Cert8) (T : Tab8) (PL : List (List (ℕ × ℕ × ℕ))) : List (ℕ × ℕ × ℕ × ℕ) :=
  PL.flatten.flatMap (leaves C T)

theorem I6_eq (m : ℕ) : (List.range (2 ^ 6)).filter (indepB 6 m) = I6 m := rfl
theorem I7_eq (m : ℕ) : (List.range (2 ^ 7)).filter (indepB 7 m) = I7 m := rfl

/-- **The produced masks are exactly `genD 8`.** -/
theorem masks_eq (C : Cert8) (T : Tab8) (PL : List (List (ℕ × ℕ × ℕ)))
    (hgen : PL.flatten.map Prod.fst = genD 6) :
    (allLeaves C T PL).map Prod.fst = genD 8 := by
  have hlt : ∀ st ∈ PL.flatten, st.1 < 2 ^ 15 := fun st hst =>
    genD_lt 6 st.1 (hgen ▸ List.mem_map_of_mem hst)
  rw [allLeaves, List.map_flatMap, genD_succ, genD_succ, ← hgen, List.flatMap_assoc,
    List.flatMap_map]
  refine List.flatMap_congr fun st hst => ?_
  rw [leaves_eq C T st (hlt st hst), List.map_flatMap, I6_eq, List.flatMap_map]
  refine List.flatMap_congr fun S6 _ => ?_
  rw [List.map_map, I7_eq]
  rfl

theorem decode1 {m6 S6 S7 : ℕ} (hm : m6 < 2 ^ 15) (hS : S6 < 64) :
    ext 7 (ext 6 m6 S6) S7 % 2 ^ 15 = m6 := by
  have h6 : cC 6 = 15 := rfl
  have h7 : cC 7 = 21 := rfl
  simp only [ext, h6, h7]
  norm_num at hm ⊢
  omega

theorem decode2 {m6 S6 S7 : ℕ} (hm : m6 < 2 ^ 15) (hS : S6 < 64) :
    ext 7 (ext 6 m6 S6) S7 / 2 ^ 15 % 64 = S6 := by
  have h6 : cC 6 = 15 := rfl
  have h7 : cC 7 = 21 := rfl
  simp only [ext, h6, h7]
  norm_num at hm ⊢
  omega

theorem decode3 {m6 S6 S7 : ℕ} (hm : m6 < 2 ^ 15) (hS : S6 < 64) :
    ext 7 (ext 6 m6 S6) S7 / 2 ^ 21 = S7 := by
  have h6 : cC 6 = 15 := rfl
  have h7 : cC 7 = 21 := rfl
  simp only [ext, h6, h7]
  norm_num at hm ⊢
  omega

/-- `Q·Φ − 1` of a mask. -/
def valM (C : Cert8) (M : ℕ) : ℤ :=
  ((val C (M % 2 ^ 15) (M / 2 ^ 15 % 64) (M / 2 ^ 21)).1 : ℤ) -
    (val C (M % 2 ^ 15) (M / 2 ^ 15 % 64) (M / 2 ^ 21)).2

theorem mem_allLeaves {C : Cert8} {T : Tab8} {PL : List (List (ℕ × ℕ × ℕ))}
    (hgen : PL.flatten.map Prod.fst = genD 6) {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ allLeaves C T PL) :
    ∃ st ∈ PL.flatten, ∃ S6 ∈ I6 st.1, ∃ S7 ∈ I7 (ext 6 st.1 S6), e = leafOf C T st S6 S7 := by
  obtain ⟨st, hst, he⟩ := List.mem_flatMap.1 he
  have hlt : st.1 < 2 ^ 15 := genD_lt 6 st.1 (hgen ▸ List.mem_map_of_mem hst)
  rw [leaves_eq C T st hlt] at he
  obtain ⟨S6, hS6, he⟩ := List.mem_flatMap.1 he
  obtain ⟨S7, hS7, rfl⟩ := List.mem_map.1 he
  exact ⟨st, hst, S6, hS6, S7, hS7, rfl⟩

theorem leaf_val {C : Cert8} {T : Tab8} {PL : List (List (ℕ × ℕ × ℕ))}
    (hgen : PL.flatten.map Prod.fst = genD 6) {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ allLeaves C T PL) :
    valM C e.1 = (e.2.2.1 : ℤ) - e.2.2.2 := by
  obtain ⟨st, hst, S6, hS6, S7, _, rfl⟩ := mem_allLeaves hgen he
  have hlt : st.1 < 2 ^ 15 := genD_lt 6 st.1 (hgen ▸ List.mem_map_of_mem hst)
  have hS := (mem_I6 hS6).1
  simp only [valM, leafOf, decode1 hlt hS, decode2 hlt hS, decode3 hlt hS]

/-! ## Packed accumulators -/

theorem accum_cons (W B : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (a b : ℕ) :
    accum W B (e :: L) a b = if e.2.2.1 < B ∧ e.2.2.2 < B then
      accum W B L (a + e.2.2.1 * 2 ^ (W * e.2.1)) (b + e.2.2.2 * 2 ^ (W * e.2.1)) else none := by
  have h0 : accum W B (e :: L) a b = cond (Nat.blt e.2.2.1 B && Nat.blt e.2.2.2 B)
      (force (Nat.add a (Nat.shiftLeft e.2.2.1 (Nat.mul W e.2.1))) fun a' =>
        force (Nat.add b (Nat.shiftLeft e.2.2.2 (Nat.mul W e.2.1))) fun b' => accum W B L a' b')
      none := rfl
  rw [h0, force_eq, force_eq]
  by_cases h : e.2.2.1 < B ∧ e.2.2.2 < B
  · rw [if_pos h]
    have h1 : Nat.blt e.2.2.1 B = true := Nat.blt_eq ▸ h.1
    have h2 : Nat.blt e.2.2.2 B = true := Nat.blt_eq ▸ h.2
    rw [h1, h2]
    simp only [Bool.and_self, cond_true, Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  · rw [if_neg h]
    have : (Nat.blt e.2.2.1 B && Nat.blt e.2.2.2 B) = false := by
      rw [Bool.and_eq_false_iff]
      by_contra hc
      push Not at hc
      simp only [ne_eq, Bool.not_eq_false, Nat.blt_eq] at hc
      exact h hc
    rw [this]; rfl

/-- `Σ_e x_e·2^(W·k_e)` -/
def packS (W : ℕ) (f : ℕ × ℕ × ℕ × ℕ → ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  (L.map fun e => f e * 2 ^ (W * e.2.1)).sum

theorem accum_some {W B : ℕ} : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (a b a' b' : ℕ),
    accum W B L a b = some (a', b') →
      a' = a + packS W (fun e => e.2.2.1) L ∧ b' = b + packS W (fun e => e.2.2.2) L ∧
        ∀ e ∈ L, e.2.2.1 < B ∧ e.2.2.2 < B
  | [], a, b, a', b', h => by
    have h' : some (a, b) = some (a', b') := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    simp [packS, h'.1, h'.2]
  | e :: L, a, b, a', b', h => by
    rw [accum_cons] at h
    split_ifs at h with hB
    obtain ⟨h1, h2, h3⟩ := accum_some L _ _ a' b' h
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp only [packS, List.map_cons, List.sum_cons]; ring
    · rw [h2]; simp only [packS, List.map_cons, List.sum_cons]; ring
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hB
      · exact h3 e' he'

theorem run_some {C : Cert8} {T : Tab8} {sts : List (ℕ × ℕ × ℕ)} {a : ℕ × ℕ}
    (h : run C T sts = some a) :
    (∀ st ∈ sts, stOK T st = true) ∧ a.1 = packS T.WA (fun e => e.2.2.1) (sts.flatMap (leaves C T)) ∧
      a.2 = packS T.WA (fun e => e.2.2.2) (sts.flatMap (leaves C T)) ∧
        ∀ e ∈ sts.flatMap (leaves C T), e.2.2.1 < T.B ∧ e.2.2.2 < T.B := by
  unfold run at h
  rw [lflat_eq] at h
  cases hall : sts.all (stOK T)
  · rw [hall] at h; exact absurd h (by simp)
  · rw [hall] at h
    obtain ⟨h1, h2, h3⟩ := accum_some _ 0 0 a.1 a.2 h
    refine ⟨fun st hst => (List.all_eq_true.1 hall) st hst, by rw [h1, zero_add], by rw [h2, zero_add], h3⟩

theorem packS_append (W : ℕ) (f : ℕ × ℕ × ℕ × ℕ → ℕ) (L1 L2 : List (ℕ × ℕ × ℕ × ℕ)) :
    packS W f (L1 ++ L2) = packS W f L1 + packS W f L2 := by
  simp [packS]

/-- **All pieces.** -/
theorem runs_sum {C : Cert8} {T : Tab8} :
    ∀ {PL : List (List (ℕ × ℕ × ℕ))} {AL : List (ℕ × ℕ)},
      List.Forall₂ (fun p a => run C T p = some a) PL AL →
      (∀ st ∈ PL.flatten, stOK T st = true) ∧
      (AL.map Prod.fst).sum = packS T.WA (fun e => e.2.2.1) (allLeaves C T PL) ∧
      (AL.map Prod.snd).sum = packS T.WA (fun e => e.2.2.2) (allLeaves C T PL) ∧
      ∀ e ∈ allLeaves C T PL, e.2.2.1 < T.B ∧ e.2.2.2 < T.B
  | [], [], .nil => by simp [allLeaves, packS]
  | p :: PL, a :: AL, .cons h hs => by
    obtain ⟨h1, h2, h3, h4⟩ := run_some h
    obtain ⟨g1, g2, g3, g4⟩ := runs_sum hs
    have hL : allLeaves C T (p :: PL) = p.flatMap (leaves C T) ++ allLeaves C T PL := by
      simp [allLeaves, List.flatten_cons, List.flatMap_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st hst
      rw [List.flatten_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact h1 st hst
      · exact g1 st hst
    · rw [List.map_cons, List.sum_cons, hL, packS_append, h2, g2]
    · rw [List.map_cons, List.sum_cons, hL, packS_append, h3, g3]
    · intro e he
      rw [hL, List.mem_append] at he
      rcases he with he | he
      · exact h4 e he
      · exact g4 e he

/-! ### Slots of packed sums -/

theorem sum_range_pack_lt (W : ℕ) (z : ℕ → ℕ) (hz : ∀ k, z k < 2 ^ W) :
    ∀ n, ∑ k ∈ range n, z k * 2 ^ (W * k) < 2 ^ (W * n)
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ]
    have ih := sum_range_pack_lt W z hz n
    have h1 : z n * 2 ^ (W * n) ≤ (2 ^ W - 1) * 2 ^ (W * n) :=
      Nat.mul_le_mul_right _ (by have := hz n; omega)
    have h2 : (2 ^ W - 1) * 2 ^ (W * n) + 2 ^ (W * n) = 2 ^ (W * (n + 1)) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity)),
        mul_add, mul_one, pow_add, mul_comm]
    have key : ∑ k ∈ range n, z k * 2 ^ (W * k) + z n * 2 ^ (W * n) <
        (2 ^ W - 1) * 2 ^ (W * n) + 2 ^ (W * n) := by omega
    rwa [h2] at key

theorem slot_pack (W : ℕ) (z : ℕ → ℕ) (hz : ∀ k, z k < 2 ^ W) :
    ∀ n j, j < n → (∑ k ∈ range n, z k * 2 ^ (W * k)) / 2 ^ (W * j) % 2 ^ W = z j
  | 0, j, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    rw [sum_range_succ]
    rcases Nat.lt_or_ge j n with hj | hj
    · have e : z n * 2 ^ (W * n) = (z n * 2 ^ (W * (n - j))) * 2 ^ (W * j) := by
        rw [mul_assoc, ← pow_add, ← mul_add, Nat.sub_add_cancel hj.le]
      rw [e, Nat.add_mul_div_right _ _ (by positivity)]
      have e2 : 2 ^ (W * (n - j)) = 2 ^ W * 2 ^ (W * (n - j - 1)) := by
        rw [← pow_add]; congr 1
        have : 1 ≤ n - j := by omega
        calc W * (n - j) = W * (1 + (n - j - 1)) := by congr 1; omega
          _ = W + W * (n - j - 1) := by ring
      rw [e2, ← mul_assoc, Nat.mul_comm (z n), mul_assoc, Nat.add_mul_mod_self_left]
      exact slot_pack W z hz n j hj
    · obtain rfl : j = n := by omega
      rw [Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (sum_range_pack_lt W z hz j), zero_add, Nat.mod_eq_of_lt (hz j)]

theorem pack_regroup (W K : ℕ) (f : ℕ × ℕ × ℕ × ℕ → ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hk : ∀ e ∈ L, e.2.1 < K) :
    packS W f L = ∑ k ∈ range K, ((L.filter fun e => e.2.1 == k).map f).sum * 2 ^ (W * k) := by
  induction L with
  | nil => simp [packS]
  | cons e L ih =>
    rw [packS, List.map_cons, List.sum_cons, ← packS, ih fun e' he' => hk e' (List.mem_cons_of_mem _ he')]
    have hstep : ∀ k, ((((e :: L).filter fun e => e.2.1 == k).map f).sum * 2 ^ (W * k)) =
        (if e.2.1 = k then f e * 2 ^ (W * k) else 0) +
          ((L.filter fun e => e.2.1 == k).map f).sum * 2 ^ (W * k) := by
      intro k
      by_cases h : e.2.1 = k
      · simp [List.filter_cons, h, add_mul]
      · simp [List.filter_cons, h]
    rw [sum_congr rfl fun k _ => hstep k, sum_add_distrib, sum_ite_eq,
      if_pos (mem_range.2 (hk e (List.mem_cons_self ..)))]

theorem sum_le_len (L : List (ℕ × ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ)
    (h : ∀ e ∈ L, f e < B) : (L.map f).sum ≤ L.length * (B - 1) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h e (List.mem_cons_self ..)
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rw [Nat.succ_mul]
    omega

theorem length_le_of_nodup_lt (L : List ℕ) (N : ℕ) (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) :
    L.length ≤ N := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc L.toFinset.card ≤ (range N).card :=
        card_le_card fun x hx => mem_range.2 (hlt x (List.mem_toFinset.1 hx))
    _ = N := card_range N

/-- Orbit sums are nonnegative (from the packed totals). -/
theorem osum_nonneg {C : Cert8} {T : Tab8} {PL : List (List (ℕ × ℕ × ℕ))} {AL : List (ℕ × ℕ)}
    (hgen : PL.flatten.map Prod.fst = genD 6)
    (hruns : List.Forall₂ (fun p a => run C T p = some a) PL AL)
    (hfin : finOK8 T (AL.map Prod.fst).sum (AL.map Prod.snd).sum = true)
    (hk : ∀ e ∈ allLeaves C T PL, e.2.1 < T.R8.length) {k : ℕ} (hkK : k < T.R8.length) :
    0 ≤ (((allLeaves C T PL).filter fun e => e.2.1 == k).map
      fun e => ((e.2.2.1 : ℝ) - e.2.2.2)).sum := by
  obtain ⟨_, hP, hN, hB⟩ := runs_sum hruns
  simp only [finOK8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hfin
  obtain ⟨⟨hB0, hBW⟩, hsl⟩ := hfin
  set LL := allLeaves C T PL
  have hlen : LL.length ≤ 2 ^ 28 := by
    have h := masks_eq C T PL hgen
    have := length_le_of_nodup_lt (LL.map Prod.fst) (2 ^ 28) (h ▸ genD_nodup 8)
      (fun x hx => genD_lt 8 x (h ▸ hx))
    simpa using this
  have hz : ∀ (f : ℕ × ℕ × ℕ × ℕ → ℕ), (∀ e ∈ LL, f e < T.B) → ∀ j,
      ((LL.filter fun e => e.2.1 == j).map f).sum < 2 ^ T.WA := by
    intro f hf j
    have h1 := sum_le_len (LL.filter fun e => e.2.1 == j) f T.B
      (fun e he => hf e (List.mem_filter.1 he).1)
    have h2 : (LL.filter fun e => e.2.1 == j).length ≤ 2 ^ 28 :=
      (List.length_filter_le _ _).trans hlen
    have h3 : (LL.filter fun e => e.2.1 == j).length * (T.B - 1) ≤ 2 ^ 28 * (T.B - 1) :=
      Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ 28 * (T.B - 1) < 2 ^ 28 * T.B := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [Nat.mul_comm] at hBW
    omega
  have hX := hz (fun e => e.2.2.1) fun e he => (hB e he).1
  have hY := hz (fun e => e.2.2.2) fun e he => (hB e he).2
  have hs := hsl k hkK
  rw [slot_eq, slot_eq, hP, hN, pack_regroup _ _ _ _ hk, pack_regroup _ _ _ _ hk,
    slot_pack _ _ hY _ _ hkK, slot_pack _ _ hX _ _ hkK] at hs
  have hcast : (((LL.filter fun e => e.2.1 == k).map fun e => ((e.2.2.1 : ℝ) - e.2.2.2)).sum) =
      ((((LL.filter fun e => e.2.1 == k).map fun e => e.2.2.1).sum : ℕ) : ℝ) -
        ((((LL.filter fun e => e.2.1 == k).map fun e => e.2.2.2).sum : ℕ) : ℝ) := by
    generalize LL.filter (fun e => e.2.1 == k) = K
    induction K with
    | nil => simp
    | cons e K ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
  rw [hcast, sub_nonneg]
  exact_mod_cast hs

section Avg

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The averaging step:** `E[Q·Φ − 1] ≥ 0`. -/
theorem avg8_ge {C : Cert8} {T : Tab8} {PL : List (List (ℕ × ℕ × ℕ))} {AL : List (ℕ × ℕ)}
    (hgen : PL.flatten.map Prod.fst = genD 6) (hr6 : repsOK 6 T.R6 = true)
    (hr7 : repsOK 7 T.R7 = true) (hr8 : repsOK 8 T.R8 = true)
    (he6 : ∀ k6 < T.R6.length, e6OK T k6 = true) (he7 : ∀ k7 < T.R7.length, e7OK T k7 = true)
    (hruns : List.Forall₂ (fun p a => run C T p = some a) PL AL)
    (hfin : finOK8 T (AL.map Prod.fst).sum (AL.map Prod.snd).sum = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ ∑ x : Fin 8 → V, mu8 w x * (valM C (TmC G 8 x) : ℝ) := by
  set LL := allLeaves C T PL
  have hst := (runs_sum hruns).1
  have hE := masks_eq C T PL hgen
  have hMnd : (LL.map Prod.fst).Nodup := by rw [hE]; exact genD_nodup 8
  have hmem : ∀ x : Fin 8 → V, TmC G 8 x ∈ LL.map Prod.fst := fun x => by
    rw [hE]; exact TmC_mem_genD G htf 8 x
  -- orbit facts
  have horb : ∀ e ∈ LL, e.2.1 < T.R8.length ∧ Pm8 G w e.1 = Pm8 G w (T.R8.getD e.2.1 0) := by
    intro e he
    obtain ⟨st, hst', S6, hS6, S7, hS7, rfl⟩ := mem_allLeaves hgen he
    obtain ⟨hk, ρ, hρ, hM⟩ := leaf_orbit hr6 hr7 he6 he7 (hst st hst') hS6 hS7
    refine ⟨hk, ?_⟩
    show Pm8 G w (ext 7 (ext 6 st.1 S6) S7) = _
    rw [hM]
    exact Pm8_perm G w (rep_norm hr8 hk) hρ
  have hexp : ∀ F : ℕ → ℝ, ∑ x : Fin 8 → V, mu8 w x * F (TmC G 8 x) =
      (LL.map fun e => F e.1 * Pm8 G w e.1).sum := by
    intro F
    calc ∑ x : Fin 8 → V, mu8 w x * F (TmC G 8 x)
        = ∑ x : Fin 8 → V, ((LL.map Prod.fst).map
            fun m => mu8 w x * (if TmC G 8 x = m then F m else 0)).sum := by
          refine sum_congr rfl fun x _ => ?_
          rw [List.sum_map_mul_left, list_sum_ind _ hMnd (hmem x)]
      _ = ((LL.map Prod.fst).map fun m =>
            ∑ x : Fin 8 → V, mu8 w x * (if TmC G 8 x = m then F m else 0)).sum :=
          sum_list_swap _ _ _
      _ = (LL.map fun e => F e.1 * Pm8 G w e.1).sum := by
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun e _ => ?_
          simp only [Function.comp, Pm8, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
  rw [hexp fun m => (valM C m : ℝ)]
  have h1 : (LL.map fun e => (valM C e.1 : ℝ) * Pm8 G w e.1) =
      LL.map fun e => Pm8 G w (T.R8.getD e.2.1 0) * ((e.2.2.1 : ℝ) - e.2.2.2) := by
    refine List.map_congr_left fun e he => ?_
    rw [leaf_val hgen he, (horb e he).2]
    push_cast; ring
  rw [h1]
  have hreg := list_regroup LL (fun e => e.2.1) T.R8.length (fun e he => (horb e he).1)
    (fun k => Pm8 G w (T.R8.getD k 0)) (fun e => (e.2.2.1 : ℝ) - e.2.2.2)
  beta_reduce at hreg
  rw [hreg]
  exact sum_nonneg fun k hk => mul_nonneg (Pm8_nonneg G hw _)
    (osum_nonneg hgen hruns hfin (fun e he => (horb e he).1) (mem_range.1 hk))

end Avg

/-! ## Square groups: the packed Gram rows are exact -/

theorem slot2_eq (w P b : ℕ) : slot2 w P b = slot w P b := by
  unfold slot2
  rw [force_eq]
  show slot w (slot (w * 32) P (b / 32)) (b % 32) = slot w P b
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [slot_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < w
  · have h1 : i + w * (b % 32) < w * 32 := by
      have : b % 32 < 32 := Nat.mod_lt _ (by norm_num)
      nlinarith
    have h2 : i + w * (b % 32) + w * 32 * (b / 32) = i + w * b := by
      conv_rhs => rw [← Nat.mod_add_div b 32]
      ring
    simp [hi, h1, h2]
  · simp [hi]

/-- Digit expansion. -/
theorem sum_slots (W : ℕ) : ∀ n X, ∑ b ∈ range n, slot W X b * 2 ^ (W * b) = X % 2 ^ (W * n)
  | 0, X => by simp [Nat.mod_one]
  | n + 1, X => by
    rw [sum_range_succ, sum_slots W n X, slot_eq, mul_add, mul_one, pow_add, Nat.mod_mul,
      Nat.mul_comm (2 ^ (W * n))]

theorem slot_zero_of_lt {W X b n : ℕ} (hX : X < 2 ^ (W * n)) (hb : n ≤ b) : slot W X b = 0 := by
  rw [slot_eq, Nat.div_eq_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left _ hb))), Nat.zero_mod]

theorem list_sum_finset {α : Type*} (g : List α) (F : α → ℕ → ℕ) (n : ℕ) :
    (g.map fun q => ∑ k ∈ range n, F q k).sum = ∑ k ∈ range n, (g.map fun q => F q k).sum := by
  induction g with
  | nil => simp
  | cons q g ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

/-- `slot` of a nonnegative combination of packed vectors without overflow. -/
theorem slot_comb (W n : ℕ) (g : List (ℕ × ℕ)) (t : ℕ × ℕ → ℕ)
    (hU : ∀ q ∈ g, q.2 < 2 ^ (W * n))
    (hz : ∀ b, ((g.map fun q => t q * slot W q.2 b).sum) < 2 ^ W) (b : ℕ) :
    slot W ((g.map fun q => t q * q.2).sum) b = (g.map fun q => t q * slot W q.2 b).sum := by
  have hexp : (g.map fun q => t q * q.2).sum =
      ∑ k ∈ range n, (g.map fun q => t q * slot W q.2 k).sum * 2 ^ (W * k) := by
    have : ∀ q ∈ g, t q * q.2 = ∑ k ∈ range n, t q * slot W q.2 k * 2 ^ (W * k) := fun q hq => by
      conv_lhs => rw [← Nat.mod_eq_of_lt (hU q hq), ← sum_slots]
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [List.map_congr_left this, list_sum_finset]
    exact sum_congr rfl fun k _ => by rw [List.sum_map_mul_right]
  rw [hexp]
  rcases Nat.lt_or_ge b n with hb | hb
  · rw [slot_eq]; exact slot_pack W _ hz n b hb
  · have hlt := sum_range_pack_lt W _ hz n
    rw [slot_zero_of_lt (n := n) hlt hb]
    symm
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    rw [slot_zero_of_lt (hU q hq) hb, mul_zero]

/-- Positive and negative parts of `c·u(a)`. -/
def tpos (W OU a : ℕ) (q : ℕ × ℕ) : ℕ := if OU ≤ slot W q.2 a then q.1 * (slot W q.2 a - OU) else 0
def tneg (W OU a : ℕ) (q : ℕ × ℕ) : ℕ := if OU ≤ slot W q.2 a then 0 else q.1 * (OU - slot W q.2 a)

theorem growA_eq (W OU a : ℕ) : ∀ (g : List (ℕ × ℕ)) (P N sP sN : ℕ),
    growA W OU a g P N sP sN =
      (P + (g.map fun q => tpos W OU a q * q.2).sum, N + (g.map fun q => tneg W OU a q * q.2).sum,
        sP + (g.map (tpos W OU a)).sum, sN + (g.map (tneg W OU a)).sum)
  | [], P, N, sP, sN => by simp [growA]
  | q :: g, P, N, sP, sN => by
    rw [growA]
    by_cases h : OU ≤ slot W q.2 a
    · have hb : Nat.ble OU (slot W q.2 a) = true := Nat.ble_eq_true_of_le h
      rw [hb, cond_true, force_eq, force_eq, force_eq, growA_eq W OU a g]
      simp only [List.map_cons, List.sum_cons, tpos, tneg, if_pos h, Nat.add_eq, Nat.mul_eq,
        Nat.sub_eq, zero_mul, zero_add, Prod.mk.injEq]
      (repeat' constructor) <;> ring
    · have hb : Nat.ble OU (slot W q.2 a) = false := by
        cases hc : Nat.ble OU (slot W q.2 a)
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hc) h
      rw [hb, cond_false, force_eq, force_eq, force_eq, growA_eq W OU a g]
      simp only [List.map_cons, List.sum_cons, tpos, tneg, if_neg h, Nat.add_eq, Nat.mul_eq,
        Nat.sub_eq, zero_mul, zero_add, Prod.mk.injEq]
      (repeat' constructor) <;> ring

/-- `u(a) = slot U a − OU`. -/
def uZ (C : Cert8) (U a : ℕ) : ℤ := (slot C.WG U a : ℤ) - C.OU

theorem tpos_le (W OU a : ℕ) (q : ℕ × ℕ) (WY : ℕ) (hOU : OU ≤ 2 ^ WY) (hy : slot W q.2 a < 2 ^ WY) :
    tpos W OU a q + tneg W OU a q ≤ q.1 * 2 ^ WY := by
  unfold tpos tneg
  split_ifs with h
  · rw [add_zero]; exact Nat.mul_le_mul_left _ (by omega)
  · rw [zero_add]; exact Nat.mul_le_mul_left _ (by omega)

theorem gq_core (C : Cert8) (a b : ℕ) (g : List (ℕ × ℕ)) :
    ((((g.map fun q => tpos C.WG C.OU a q * slot C.WG q.2 b).sum +
        C.OU * (g.map (tneg C.WG C.OU a)).sum : ℕ) : ℤ) -
      (((g.map fun q => tneg C.WG C.OU a q * slot C.WG q.2 b).sum +
        C.OU * (g.map (tpos C.WG C.OU a)).sum : ℕ) : ℤ)) =
      (g.map fun q => (q.1 : ℤ) * uZ C q.2 a * uZ C q.2 b).sum := by
  induction g with
  | nil => simp
  | cons q g ih =>
    have key : ((tpos C.WG C.OU a q * slot C.WG q.2 b : ℕ) : ℤ) + C.OU * tneg C.WG C.OU a q -
        ((tneg C.WG C.OU a q * slot C.WG q.2 b : ℕ) + C.OU * tpos C.WG C.OU a q) =
        (q.1 : ℤ) * uZ C q.2 a * uZ C q.2 b := by
      unfold tpos tneg uZ
      split_ifs with h
      · push_cast [h]; ring
      · push_cast [show slot C.WG q.2 a ≤ C.OU by omega]; ring
    simp only [List.map_cons, List.sum_cons]
    push_cast at ih key ⊢
    linear_combination ih + key

/-- **The packed Gram row is exact.** -/
theorem gq_eq {C : Cert8} {g : List (ℕ × ℕ)} (hOU : C.OU ≤ 2 ^ C.WY) (hg : grpOK C g = true)
    (a b : ℕ) :
    ((gq C g a b).1 : ℤ) - (gq C g a b).2 = (g.map fun q => (q.1 : ℤ) * uZ C q.2 a * uZ C q.2 b).sum := by
  simp only [grpOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hg
  obtain ⟨hsum, hU⟩ := hg
  have hy : ∀ q ∈ g, ∀ x, slot C.WG q.2 x < 2 ^ C.WY := by
    intro q hq x
    rcases Nat.lt_or_ge x 512 with hx | hx
    · exact (hU q hq).2 x hx
    · rw [slot_zero_of_lt (hU q hq).1 hx]; positivity
  -- the bound needed for `slot_comb`
  have hz : ∀ t : ℕ × ℕ → ℕ, (∀ q ∈ g, t q ≤ q.1 * 2 ^ C.WY) → ∀ x,
      (g.map fun q => t q * slot C.WG q.2 x).sum < 2 ^ C.WG := by
    intro t ht x
    have h1 : (g.map fun q => t q * slot C.WG q.2 x).sum ≤
        (g.map fun q => q.1 * 2 ^ C.WY * (2 ^ C.WY - 1)).sum := by
      apply List.sum_le_sum
      intro q hq
      exact Nat.mul_le_mul (ht q hq) (by have := hy q hq x; omega)
    have h2 : (g.map fun q => q.1 * 2 ^ C.WY * (2 ^ C.WY - 1)).sum =
        (g.map Prod.fst).sum * (2 ^ C.WY * (2 ^ C.WY - 1)) := by
      clear h1 ht hU hy hsum
      induction g with
      | nil => simp
      | cons q g ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h3 : 2 ^ C.WY * (2 ^ C.WY - 1) < 2 ^ (2 * C.WY) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by have : 0 < 2 ^ C.WY := (by positivity); omega)
        (by positivity)
    rcases Nat.eq_zero_or_pos (g.map Prod.fst).sum with h0 | h0
    · have h5 : (g.map Prod.fst).sum * (2 ^ C.WY * (2 ^ C.WY - 1)) = 0 := by rw [h0, zero_mul]
      have : 0 < 2 ^ C.WG := by positivity
      omega
    · calc (g.map fun q => t q * slot C.WG q.2 x).sum
          ≤ (g.map Prod.fst).sum * (2 ^ C.WY * (2 ^ C.WY - 1)) := h2 ▸ h1
        _ < (g.map Prod.fst).sum * 2 ^ (2 * C.WY) := Nat.mul_lt_mul_of_pos_left h3 h0
        _ ≤ 2 ^ C.WG := hsum
  have hpos : ∀ q ∈ g, tpos C.WG C.OU a q ≤ q.1 * 2 ^ C.WY := fun q hq =>
    le_trans (Nat.le_add_right _ _) (tpos_le C.WG C.OU a q C.WY hOU (hy q hq a))
  have hneg : ∀ q ∈ g, tneg C.WG C.OU a q ≤ q.1 * 2 ^ C.WY := fun q hq =>
    le_trans (Nat.le_add_left _ _) (tpos_le C.WG C.OU a q C.WY hOU (hy q hq a))
  have hP := slot_comb C.WG 512 g (tpos C.WG C.OU a) (fun q hq => (hU q hq).1) (hz _ hpos) b
  have hN := slot_comb C.WG 512 g (tneg C.WG C.OU a) (fun q hq => (hU q hq).1) (hz _ hneg) b
  unfold gq
  simp only [growA_eq, zero_add, slot2_eq, Nat.add_eq, Nat.mul_eq]
  rw [hP, hN]
  exact gq_core C a b g


/-! ## Semantics of the keys -/

theorem b4_eq (S6 S7 : ℕ) : b4 S6 S7 = S6 % 16 + 16 * (S7 % 16) + 256 * (S7 / 64) := rfl
theorem b2_eq (m6 S6 S7 : ℕ) : b2 m6 S6 S7 =
    m6 / 1024 % 4 + 4 * (S6 % 4) + 16 * (S6 / 32) + 32 * (S7 % 4) + 128 * (S7 / 32) := rfl
theorem b0_eq (m6 S6 S7 : ℕ) : b0 m6 S6 S7 = m6 / 16384 % 2 + 2 * (S6 / 16) + 8 * (S7 / 16) := rfl

theorem bit_val (M p : ℕ) : (if M.testBit p then 1 else 0) = M / 2 ^ p % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (M / 2 ^ p) with h | h <;> simp [h]

section Keys

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tbT8 (x : Fin 8 → V) (i j : Fin 8) (hij : i < j) (k : ℕ) (hk : cC j.val + i.val = k) :
    (TmC G 8 x).testBit k = decide (G.Adj (x i) (x j)) := by
  subst hk; exact testBit_maskC pairsCOK8 _ hij

/-- Root key of six vertices. -/
def rk6S (a0 a1 a2 a3 a4 a5 : V) : ℕ := bnum [decide (G.Adj a0 a1), decide (G.Adj a0 a2), decide (G.Adj a1 a2),
  decide (G.Adj a0 a3), decide (G.Adj a1 a3), decide (G.Adj a2 a3),
  decide (G.Adj a0 a4), decide (G.Adj a1 a4), decide (G.Adj a2 a4),
  decide (G.Adj a3 a4), decide (G.Adj a0 a5), decide (G.Adj a1 a5),
  decide (G.Adj a2 a5), decide (G.Adj a3 a5), decide (G.Adj a4 a5)]

/-- The cell of `v` relative to six roots. -/
def cell6S (a0 a1 a2 a3 a4 a5 v : V) : ℕ := bnum [decide (G.Adj a0 v), decide (G.Adj a1 v), decide (G.Adj a2 v), decide (G.Adj a3 v), decide (G.Adj a4 v), decide (G.Adj a5 v)]

/-- Key of four vertices (no roots). -/
def g0S (a b c d : V) : ℕ := bnum [decide (G.Adj a b), decide (G.Adj a c), decide (G.Adj b c),
  decide (G.Adj a d), decide (G.Adj b d), decide (G.Adj c d)]

/-- Key of a three-vertex block over two roots. -/
def g2S (r0 r1 u v t : V) : ℕ := bnum [decide (G.Adj r0 u), decide (G.Adj r1 u),
  decide (G.Adj r0 v), decide (G.Adj r1 v), decide (G.Adj u v), decide (G.Adj r0 t),
  decide (G.Adj r1 t), decide (G.Adj u t), decide (G.Adj v t)]

/-- Key of a two-vertex block over four roots. -/
def g4S (r0 r1 r2 r3 u v : V) : ℕ := bnum [decide (G.Adj r0 u), decide (G.Adj r1 u),
  decide (G.Adj r2 u), decide (G.Adj r3 u), decide (G.Adj r0 v), decide (G.Adj r1 v),
  decide (G.Adj r2 v), decide (G.Adj r3 v), decide (G.Adj u v)]

def e01S (a b : V) : ℕ := bnum [decide (G.Adj a b)]

variable (a0 a1 a2 a3 a4 a5 a6 a7 : V)

local notation "X" => (![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → V)

theorem tb0 : (TmC G 8 X).testBit 0 = decide (G.Adj a0 a1) :=
  tbT8 G X 0 1 (by decide) 0 rfl
theorem tb1 : (TmC G 8 X).testBit 1 = decide (G.Adj a0 a2) :=
  tbT8 G X 0 2 (by decide) 1 rfl
theorem tb2 : (TmC G 8 X).testBit 2 = decide (G.Adj a1 a2) :=
  tbT8 G X 1 2 (by decide) 2 rfl
theorem tb3 : (TmC G 8 X).testBit 3 = decide (G.Adj a0 a3) :=
  tbT8 G X 0 3 (by decide) 3 rfl
theorem tb4 : (TmC G 8 X).testBit 4 = decide (G.Adj a1 a3) :=
  tbT8 G X 1 3 (by decide) 4 rfl
theorem tb5 : (TmC G 8 X).testBit 5 = decide (G.Adj a2 a3) :=
  tbT8 G X 2 3 (by decide) 5 rfl
theorem tb6 : (TmC G 8 X).testBit 6 = decide (G.Adj a0 a4) :=
  tbT8 G X 0 4 (by decide) 6 rfl
theorem tb7 : (TmC G 8 X).testBit 7 = decide (G.Adj a1 a4) :=
  tbT8 G X 1 4 (by decide) 7 rfl
theorem tb8 : (TmC G 8 X).testBit 8 = decide (G.Adj a2 a4) :=
  tbT8 G X 2 4 (by decide) 8 rfl
theorem tb9 : (TmC G 8 X).testBit 9 = decide (G.Adj a3 a4) :=
  tbT8 G X 3 4 (by decide) 9 rfl
theorem tb10 : (TmC G 8 X).testBit 10 = decide (G.Adj a0 a5) :=
  tbT8 G X 0 5 (by decide) 10 rfl
theorem tb11 : (TmC G 8 X).testBit 11 = decide (G.Adj a1 a5) :=
  tbT8 G X 1 5 (by decide) 11 rfl
theorem tb12 : (TmC G 8 X).testBit 12 = decide (G.Adj a2 a5) :=
  tbT8 G X 2 5 (by decide) 12 rfl
theorem tb13 : (TmC G 8 X).testBit 13 = decide (G.Adj a3 a5) :=
  tbT8 G X 3 5 (by decide) 13 rfl
theorem tb14 : (TmC G 8 X).testBit 14 = decide (G.Adj a4 a5) :=
  tbT8 G X 4 5 (by decide) 14 rfl
theorem tb15 : (TmC G 8 X).testBit 15 = decide (G.Adj a0 a6) :=
  tbT8 G X 0 6 (by decide) 15 rfl
theorem tb16 : (TmC G 8 X).testBit 16 = decide (G.Adj a1 a6) :=
  tbT8 G X 1 6 (by decide) 16 rfl
theorem tb17 : (TmC G 8 X).testBit 17 = decide (G.Adj a2 a6) :=
  tbT8 G X 2 6 (by decide) 17 rfl
theorem tb18 : (TmC G 8 X).testBit 18 = decide (G.Adj a3 a6) :=
  tbT8 G X 3 6 (by decide) 18 rfl
theorem tb19 : (TmC G 8 X).testBit 19 = decide (G.Adj a4 a6) :=
  tbT8 G X 4 6 (by decide) 19 rfl
theorem tb20 : (TmC G 8 X).testBit 20 = decide (G.Adj a5 a6) :=
  tbT8 G X 5 6 (by decide) 20 rfl
theorem tb21 : (TmC G 8 X).testBit 21 = decide (G.Adj a0 a7) :=
  tbT8 G X 0 7 (by decide) 21 rfl
theorem tb22 : (TmC G 8 X).testBit 22 = decide (G.Adj a1 a7) :=
  tbT8 G X 1 7 (by decide) 22 rfl
theorem tb23 : (TmC G 8 X).testBit 23 = decide (G.Adj a2 a7) :=
  tbT8 G X 2 7 (by decide) 23 rfl
theorem tb24 : (TmC G 8 X).testBit 24 = decide (G.Adj a3 a7) :=
  tbT8 G X 3 7 (by decide) 24 rfl
theorem tb25 : (TmC G 8 X).testBit 25 = decide (G.Adj a4 a7) :=
  tbT8 G X 4 7 (by decide) 25 rfl
theorem tb26 : (TmC G 8 X).testBit 26 = decide (G.Adj a5 a7) :=
  tbT8 G X 5 7 (by decide) 26 rfl
theorem tb27 : (TmC G 8 X).testBit 27 = decide (G.Adj a6 a7) :=
  tbT8 G X 6 7 (by decide) 27 rfl

theorem K1 : TmC G 8 X % 2 ^ 15 = rk6S G a0 a1 a2 a3 a4 a5 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m % 2 ^ 15 = fld 0 15 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 0, (TmC G 8 X).testBit 1, (TmC G 8 X).testBit 2,
    (TmC G 8 X).testBit 3, (TmC G 8 X).testBit 4, (TmC G 8 X).testBit 5, (TmC G 8 X).testBit 6,
    (TmC G 8 X).testBit 7, (TmC G 8 X).testBit 8, (TmC G 8 X).testBit 9, (TmC G 8 X).testBit 10,
    (TmC G 8 X).testBit 11, (TmC G 8 X).testBit 12, (TmC G 8 X).testBit 13,
    (TmC G 8 X).testBit 14] = _
  rw [tb0, tb1, tb2, tb3, tb4, tb5, tb6, tb7, tb8, tb9, tb10, tb11, tb12, tb13, tb14]
  all_goals simp only [rk6S, bnum, bitsToNat]
  all_goals ring

theorem K2 : TmC G 8 X % 2 ^ 15 % 64 = g0S G a0 a1 a2 a3 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m % 2 ^ 15 % 64 = fld 0 6 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 0, (TmC G 8 X).testBit 1, (TmC G 8 X).testBit 2,
    (TmC G 8 X).testBit 3, (TmC G 8 X).testBit 4, (TmC G 8 X).testBit 5] = _
  rw [tb0, tb1, tb2, tb3, tb4, tb5]
  all_goals simp only [g0S, bnum, bitsToNat]
  all_goals ring

theorem K3 : TmC G 8 X % 2 ^ 15 / 64 = g4S G a0 a1 a2 a3 a4 a5 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m % 2 ^ 15 / 64 = fld 6 9 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 6, (TmC G 8 X).testBit 7, (TmC G 8 X).testBit 8,
    (TmC G 8 X).testBit 9, (TmC G 8 X).testBit 10, (TmC G 8 X).testBit 11,
    (TmC G 8 X).testBit 12, (TmC G 8 X).testBit 13, (TmC G 8 X).testBit 14] = _
  rw [tb6, tb7, tb8, tb9, tb10, tb11, tb12, tb13, tb14]
  all_goals simp only [g4S, bnum, bitsToNat]
  all_goals ring

theorem K4 : TmC G 8 X % 2 ^ 15 % 2 = e01S G a0 a1 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m % 2 ^ 15 % 2 = fld 0 1 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 0] = _
  rw [tb0]
  all_goals simp only [e01S, bnum, bitsToNat]
  all_goals ring

theorem K5 : TmC G 8 X % 2 ^ 15 / 2 % 512 = g2S G a0 a1 a2 a3 a4 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m % 2 ^ 15 / 2 % 512 = fld 1 9 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 1, (TmC G 8 X).testBit 2, (TmC G 8 X).testBit 3,
    (TmC G 8 X).testBit 4, (TmC G 8 X).testBit 5, (TmC G 8 X).testBit 6, (TmC G 8 X).testBit 7,
    (TmC G 8 X).testBit 8, (TmC G 8 X).testBit 9] = _
  rw [tb1, tb2, tb3, tb4, tb5, tb6, tb7, tb8, tb9]
  all_goals simp only [g2S, bnum, bitsToNat]
  all_goals ring

theorem K6 : TmC G 8 X / 2 ^ 15 % 64 = cell6S G a0 a1 a2 a3 a4 a5 a6 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m / 2 ^ 15 % 64 = fld 15 6 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 15, (TmC G 8 X).testBit 16, (TmC G 8 X).testBit 17,
    (TmC G 8 X).testBit 18, (TmC G 8 X).testBit 19, (TmC G 8 X).testBit 20] = _
  rw [tb15, tb16, tb17, tb18, tb19, tb20]
  all_goals simp only [cell6S, bnum, bitsToNat]
  all_goals ring

theorem K7 : TmC G 8 X / 2 ^ 21 % 64 = cell6S G a0 a1 a2 a3 a4 a5 a7 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → m / 2 ^ 21 % 64 = fld 21 6 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 21, (TmC G 8 X).testBit 22, (TmC G 8 X).testBit 23,
    (TmC G 8 X).testBit 24, (TmC G 8 X).testBit 25, (TmC G 8 X).testBit 26] = _
  rw [tb21, tb22, tb23, tb24, tb25, tb26]
  all_goals simp only [cell6S, bnum, bitsToNat]
  all_goals ring

theorem K9 : b4 (TmC G 8 X / 2 ^ 15 % 64) (TmC G 8 X / 2 ^ 21) = g4S G a0 a1 a2 a3 a6 a7 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → b4 (m / 2 ^ 15 % 64) (m / 2 ^ 21) = fld 15 4 m + 16 * fld 21 4 m + 256 * fld 27 1 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits, fld_bits, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 15, (TmC G 8 X).testBit 16, (TmC G 8 X).testBit 17,
    (TmC G 8 X).testBit 18] + 16 * bitsToNat [(TmC G 8 X).testBit 21, (TmC G 8 X).testBit 22,
    (TmC G 8 X).testBit 23,
    (TmC G 8 X).testBit 24] + 256 * bitsToNat [(TmC G 8 X).testBit 27] = _
  rw [tb15, tb16, tb17, tb18, tb21, tb22, tb23, tb24, tb27]
  all_goals simp only [g4S, bnum, bitsToNat]
  all_goals ring

theorem K10 : b2 (TmC G 8 X % 2 ^ 15) (TmC G 8 X / 2 ^ 15 % 64) (TmC G 8 X / 2 ^ 21) = g2S G a0 a1 a5 a6 a7 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → b2 (m % 2 ^ 15) (m / 2 ^ 15 % 64) (m / 2 ^ 21) = fld 10 2 m + 4 * fld 15 2 m + 16 * fld 20 1 m + 32 * fld 21 2 m + 128 * fld 26 2 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits, fld_bits, fld_bits, fld_bits, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 10,
    (TmC G 8 X).testBit 11] + 4 * bitsToNat [(TmC G 8 X).testBit 15,
    (TmC G 8 X).testBit 16] + 16 * bitsToNat [(TmC G 8 X).testBit 20] + 32 * bitsToNat [(TmC G 8 X).testBit 21,
    (TmC G 8 X).testBit 22] + 128 * bitsToNat [(TmC G 8 X).testBit 26,
    (TmC G 8 X).testBit 27] = _
  rw [tb10, tb11, tb15, tb16, tb20, tb21, tb22, tb26, tb27]
  all_goals simp only [g2S, bnum, bitsToNat]
  all_goals ring

theorem K11 : b0 (TmC G 8 X % 2 ^ 15) (TmC G 8 X / 2 ^ 15 % 64) (TmC G 8 X / 2 ^ 21) = g0S G a4 a5 a6 a7 := by
  have hM : TmC G 8 X < 2 ^ 28 := TmC_lt G 8 X
  have e : ∀ m : ℕ, m < 2 ^ 28 → b0 (m % 2 ^ 15) (m / 2 ^ 15 % 64) (m / 2 ^ 21) = fld 14 1 m + 2 * fld 19 2 m + 8 * fld 25 3 m := by
    intro m hm
    simp only [b4_eq, b2_eq, b0_eq, fld]
    all_goals norm_num at hm ⊢
    all_goals omega
  rw [e _ hM, fld_bits, fld_bits, fld_bits]
  show bitsToNat [(TmC G 8 X).testBit 14] + 2 * bitsToNat [(TmC G 8 X).testBit 19,
    (TmC G 8 X).testBit 20] + 8 * bitsToNat [(TmC G 8 X).testBit 25, (TmC G 8 X).testBit 26,
    (TmC G 8 X).testBit 27] = _
  rw [tb14, tb19, tb20, tb25, tb26, tb27]
  all_goals simp only [g0S, bnum, bitsToNat]
  all_goals ring

theorem K8 : (TmC G 8 X / 2 ^ 21).testBit 6 = decide (G.Adj a6 a7) := by
  rw [Nat.testBit_div_two_pow, tb27]

end Keys

/-! ## The value of a labelled graph: rows minus squares -/

theorem val_sub (C : Cert8) (m6 S6 S7 : ℕ) :
    ((val C m6 S6 S7).1 : ℝ) - (val C m6 S6 S7).2 =
      (((rowsV C m6 S6 S7).1 : ℝ) - (rowsV C m6 S6 S7).2)
      - (((gsq C C.g6 m6 S6 (S7 % 64)).1 : ℝ) - (gsq C C.g6 m6 S6 (S7 % 64)).2)
      - (((gsq C C.g4 (m6 % 64) (m6 / 64) (b4 S6 S7)).1 : ℝ) -
          (gsq C C.g4 (m6 % 64) (m6 / 64) (b4 S6 S7)).2)
      - (((gsq C C.g2 (m6 % 2) (m6 / 2 % 512) (b2 m6 S6 S7)).1 : ℝ) -
          (gsq C C.g2 (m6 % 2) (m6 / 2 % 512) (b2 m6 S6 S7)).2)
      - (((gq C C.g0 (m6 % 64) (b0 m6 S6 S7)).1 : ℝ) - (gq C C.g0 (m6 % 64) (b0 m6 S6 S7)).2)
      - 1 := by
  show (((rowsV C m6 S6 S7).1 + (gsq C C.g6 m6 S6 (S7 % 64)).2 +
      (gsq C C.g4 (m6 % 64) (m6 / 64) (b4 S6 S7)).2 +
      (gsq C C.g2 (m6 % 2) (m6 / 2 % 512) (b2 m6 S6 S7)).2 +
      (gq C C.g0 (m6 % 64) (b0 m6 S6 S7)).2 : ℕ) : ℝ) -
    (((rowsV C m6 S6 S7).2 + (gsq C C.g6 m6 S6 (S7 % 64)).1 +
      (gsq C C.g4 (m6 % 64) (m6 / 64) (b4 S6 S7)).1 +
      (gsq C C.g2 (m6 % 2) (m6 / 2 % 512) (b2 m6 S6 S7)).1 +
      (gq C C.g0 (m6 % 64) (b0 m6 S6 S7)).1 + 1 : ℕ) : ℝ) = _
  push_cast
  ring

theorem psum_filter {α : Type} (L : List α) (p : α → Bool) (f : α → ℕ × ℕ) :
    ((psum ((L.filter p).map f)).1 : ℝ) - (psum ((L.filter p).map f)).2 =
      (L.map fun a => if p a = true then ((f a).1 : ℝ) - (f a).2 else 0).sum := by
  induction L with
  | nil => simp [psum_eq]
  | cons a L ih =>
    rw [psum_eq] at ih ⊢
    simp only at ih ⊢
    rw [List.filter_cons]
    by_cases h : p a = true
    · simp only [h, if_true, List.map_cons, List.sum_cons]
      push_cast at ih ⊢
      linarith
    · simp only [h, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, zero_add]
      exact ih

/-- A square contribution `c·u(a)·u(b)` (reals). -/
noncomputable def uR (C : Cert8) (U a : ℕ) : ℝ := (uZ C U a : ℝ)

noncomputable def sqS (C : Cert8) (g : List (ℕ × ℕ)) (a b : ℕ) : ℝ :=
  (g.map fun q => (q.1 : ℝ) * uR C q.2 a * uR C q.2 b).sum

theorem gq_real {C : Cert8} (hOU : C.OU ≤ 2 ^ C.WY) {g : List (ℕ × ℕ)} (hg : grpOK C g = true)
    (a b : ℕ) : ((gq C g a b).1 : ℝ) - (gq C g a b).2 = sqS C g a b := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (gq_eq hOU hg a b)
  unfold sqS uR
  push_cast at this
  rw [this, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply]
  push_cast
  rfl

theorem gsq_real {C : Cert8} (hOU : C.OU ≤ 2 ^ C.WY) {G : List Grp8}
    (hG : ∀ g ∈ G, grpOK C g.sqs = true) (k a b : ℕ) :
    ((gsq C G k a b).1 : ℝ) - (gsq C G k a b).2 =
      (G.map fun g => if g.key = k then sqS C g.sqs a b else 0).sum := by
  unfold gsq
  rw [lmap_eq, lfilter_eq, psum_filter]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  simp only [Nat.beq_eq]
  split_ifs
  · exact gq_real hOU (hG g hg) a b
  · rfl

/-- A row, as a function of the mask. -/
noncomputable def rowZ (r : Row8) (M : ℕ) : ℝ :=
  if r.rkey = M % 2 ^ 15 then
    ((r.vals.getD (idx3 (r.cells.testBit (M / 2 ^ 15 % 64)) (r.cells.testBit (M / 2 ^ 21 % 64))
      ((M / 2 ^ 21).testBit 6)) (0, 0)).1 : ℝ) -
    ((r.vals.getD (idx3 (r.cells.testBit (M / 2 ^ 15 % 64)) (r.cells.testBit (M / 2 ^ 21 % 64))
      ((M / 2 ^ 21).testBit 6)) (0, 0)).2 : ℝ)
  else 0

theorem datOK_parts {C : Cert8} (h : datOK C = true) :
    C.OU ≤ 2 ^ C.WY ∧ grpOK C C.g0 = true ∧ (∀ g ∈ C.g2, grpOK C g.sqs = true) ∧
      (∀ g ∈ C.g4, grpOK C g.sqs = true) ∧ (∀ g ∈ C.g6, grpOK C g.sqs = true) := by
  simp only [datOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **The value as rows minus squares.** -/
theorem valM_eq {C : Cert8} (hdat : datOK C = true) (M : ℕ) :
    (valM C M : ℝ) = (C.rows.map fun r => rowZ r M).sum
      - (C.g6.map fun g => if g.key = M % 2 ^ 15 then
          sqS C g.sqs (M / 2 ^ 15 % 64) (M / 2 ^ 21 % 64) else 0).sum
      - (C.g4.map fun g => if g.key = M % 2 ^ 15 % 64 then
          sqS C g.sqs (M % 2 ^ 15 / 64) (b4 (M / 2 ^ 15 % 64) (M / 2 ^ 21)) else 0).sum
      - (C.g2.map fun g => if g.key = M % 2 ^ 15 % 2 then
          sqS C g.sqs (M % 2 ^ 15 / 2 % 512) (b2 (M % 2 ^ 15) (M / 2 ^ 15 % 64) (M / 2 ^ 21))
          else 0).sum
      - sqS C C.g0 (M % 2 ^ 15 % 64) (b0 (M % 2 ^ 15) (M / 2 ^ 15 % 64) (M / 2 ^ 21)) - 1 := by
  obtain ⟨hOU, h0, h2, h4, h6⟩ := datOK_parts hdat
  have e : (valM C M : ℝ) = ((val C (M % 2 ^ 15) (M / 2 ^ 15 % 64) (M / 2 ^ 21)).1 : ℝ) -
      (val C (M % 2 ^ 15) (M / 2 ^ 15 % 64) (M / 2 ^ 21)).2 := by
    unfold valM; push_cast; ring
  rw [e, val_sub, gsq_real hOU h6, gsq_real hOU h4, gsq_real hOU h2, gq_real hOU h0]
  congr 4
  unfold rowsV
  rw [lmap_eq, lfilter_eq, psum_filter]
  congr 1
  congr 1
  refine List.map_congr_left fun r _ => ?_
  unfold rowZ
  by_cases h : r.rkey = M % 2 ^ 15
  · rw [if_pos (by rw [h]; exact Nat.beq_refl _), if_pos h]; rfl
  · rw [if_neg (fun h' => h (Nat.eq_of_beq_eq_true h')), if_neg h]

/-! ## Expectations -/

section Exp

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum8 (w : V → ℝ) (F : (Fin 8 → V) → ℝ) :
    ∑ x : Fin 8 → V, mu8 w x * F x = ∑ a0, w a0 * ∑ a1, w a1 * ∑ a2, w a2 * ∑ a3, w a3 *
      ∑ a4, w a4 * ∑ a5, w a5 * ∑ a6, w a6 * ∑ a7, w a7 * F ![a0, a1, a2, a3, a4, a5, a6, a7] := by
  unfold mu8
  simp only [sum_cons_split, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  refine sum_congr rfl fun a0 _ => congrArg _ <| sum_congr rfl fun a1 _ => congrArg _ <|
    sum_congr rfl fun a2 _ => congrArg _ <| sum_congr rfl fun a3 _ => congrArg _ <|
    sum_congr rfl fun a4 _ => congrArg _ <| sum_congr rfl fun a5 _ => congrArg _ <|
    sum_congr rfl fun a6 _ => congrArg _ <| sum_congr rfl fun a7 _ => congrArg _ <|
    congrArg _ ?_
  funext i; fin_cases i <;> rfl

theorem sq_eight {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ι → ι → ι → ℝ) :
    ∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * ∑ e, W e * ∑ f, W f * ∑ h, W h * ∑ k, W k *
      (g a b c d * g e f h k) = (∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * g a b c d) ^ 2 := by
  rw [sq]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem exp_list8 {α : Type*} (w : V → ℝ) (L : List α) (F : α → (Fin 8 → V) → ℝ) :
    ∑ x : Fin 8 → V, mu8 w x * (L.map fun a => F a x).sum =
      (L.map fun a => ∑ x : Fin 8 → V, mu8 w x * F a x).sum := by
  calc ∑ x : Fin 8 → V, mu8 w x * (L.map fun a => F a x).sum
      = ∑ x : Fin 8 → V, (L.map fun a => mu8 w x * F a x).sum :=
        sum_congr rfl fun x _ => (List.sum_map_mul_left ..).symm
    _ = (L.map fun a => ∑ x : Fin 8 → V, mu8 w x * F a x).sum := sum_list_swap _ _ _

theorem ite_list_sum {α : Type*} (p : Prop) [Decidable p] (L : List α) (f : α → ℝ) :
    (if p then (L.map f).sum else 0) = (L.map fun a => if p then f a else 0).sum := by
  split_ifs <;> simp

/-- The union of cells of a row, relative to six roots. -/
def Acell6 (cells : ℕ) (r0 r1 r2 r3 r4 r5 : V) : Finset V :=
  univ.filter fun v => cells.testBit (cell6S G r0 r1 r2 r3 r4 r5 v) = true

theorem row_bound {C : Cert8} (hconv : convOK8 C = true) {r : Row8} (hr : r ∈ C.rows)
    (b1 b2 b3 : Bool) :
    (((r.vals.getD (idx3 b1 b2 b3) (0, 0)).1 : ℝ) - ((r.vals.getD (idx3 b1 b2 b3) (0, 0)).2 : ℝ)) ≤
      (C.Q : ℝ) * (r.lam : ℝ) *
        lowR C.d0 r.z r.pos (if b1 then 1 else 0) (if b2 then 1 else 0) (if b3 then 1 else 0) := by
  simp only [convOK8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hconv
  obtain ⟨⟨_, _⟩, hrows⟩ := hconv
  obtain ⟨⟨_, _⟩, hv⟩ := hrows r hr
  have h := hv b1 (by cases b1 <;> simp) b2 (by cases b2 <;> simp) b3 (by cases b3 <;> simp)
  have h' : ((((r.vals.getD (idx3 b1 b2 b3) (0, 0)).1 : ℚ) -
      ((r.vals.getD (idx3 b1 b2 b3) (0, 0)).2 : ℚ) : ℚ) : ℝ) ≤
      ((C.Q * r.lam * lowQ C.d0 r.z r.pos (b2q b1) (b2q b2) (b2q b3) : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [lowQ_cast, b2q_cast, b2q_cast, b2q_cast] at h'
  exact h'

/-- **Cut rows.** -/
theorem row_exp8_nonpos {C : Cert8} (hconv : convOK8 C = true) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2)) (hD : avgDeg G w ≤ C.d0)
    {r : Row8} (hr : r ∈ C.rows) :
    ∑ x : Fin 8 → V, mu8 w x * rowZ r (TmC G 8 x) ≤ 0 := by
  have hconv' := hconv
  simp only [convOK8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hconv'
  obtain ⟨⟨hτ, hQ⟩, hrows⟩ := hconv'
  obtain ⟨⟨hl, hz⟩, _⟩ := hrows r hr
  have hτ' : (4 / 25 : ℝ) ≤ C.d0 := by
    have : ((4 / 25 : ℚ) : ℝ) ≤ C.d0 := by exact_mod_cast hτ
    simpa using this
  have hQl : (0 : ℝ) ≤ (C.Q : ℝ) * (r.lam : ℝ) :=
    mul_nonneg (by exact_mod_cast hQ.le) (by exact_mod_cast hl)
  rw [sum8]
  refine sum_nonpos fun a0 _ => mul_nonpos_of_nonneg_of_nonpos (hw a0) ?_
  refine sum_nonpos fun a1 _ => mul_nonpos_of_nonneg_of_nonpos (hw a1) ?_
  refine sum_nonpos fun a2 _ => mul_nonpos_of_nonneg_of_nonpos (hw a2) ?_
  refine sum_nonpos fun a3 _ => mul_nonpos_of_nonneg_of_nonpos (hw a3) ?_
  refine sum_nonpos fun a4 _ => mul_nonpos_of_nonneg_of_nonpos (hw a4) ?_
  refine sum_nonpos fun a5 _ => mul_nonpos_of_nonneg_of_nonpos (hw a5) ?_
  by_cases hh : r.rkey = rk6S G a0 a1 a2 a3 a4 a5
  · set A := Acell6 G r.cells a0 a1 a2 a3 a4 a5
    have hfv : ∀ a6 a7, rowZ r (TmC G 8 ![a0, a1, a2, a3, a4, a5, a6, a7]) ≤
        (C.Q : ℝ) * (r.lam : ℝ) * lowR C.d0 r.z r.pos (if a6 ∈ A then 1 else 0)
          (if a7 ∈ A then 1 else 0) (adj G a6 a7) := by
      intro a6 a7
      unfold rowZ
      rw [K1, K6, K7, K8, if_pos hh]
      have hb := row_bound hconv hr (r.cells.testBit (cell6S G a0 a1 a2 a3 a4 a5 a6))
        (r.cells.testBit (cell6S G a0 a1 a2 a3 a4 a5 a7)) (decide (G.Adj a6 a7))
      have he : (if decide (G.Adj a6 a7) = true then (1 : ℝ) else 0) = adj G a6 a7 := by
        simp [adj]
      simp only [A, Acell6, mem_filter, mem_univ, true_and, he] at hb ⊢
      exact hb
    have hle : ∑ a6, w a6 * ∑ a7, w a7 * rowZ r (TmC G 8 ![a0, a1, a2, a3, a4, a5, a6, a7]) ≤
        ∑ a6, w a6 * ∑ a7, w a7 * ((C.Q : ℝ) * (r.lam : ℝ) * lowR C.d0 r.z r.pos
          (if a6 ∈ A then 1 else 0) (if a7 ∈ A then 1 else 0) (adj G a6 a7)) :=
      sum_le_sum fun a6 _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a7 _ =>
        mul_le_mul_of_nonneg_left (hfv a6 a7) (hw a7)) (hw a6)
    have hinner := inner_flag G hw1 A (C.d0 : ℝ) (r.z : ℝ) r.pos
    have hneg := Lval_neg G hw hw1 hβ A r.pos hτ' hD (show (0 : ℝ) < r.z by exact_mod_cast hz)
    have e : ∑ a6, w a6 * ∑ a7, w a7 * ((C.Q : ℝ) * (r.lam : ℝ) * lowR C.d0 r.z r.pos
        (if a6 ∈ A then 1 else 0) (if a7 ∈ A then 1 else 0) (adj G a6 a7)) =
        (C.Q : ℝ) * (r.lam : ℝ) * ∑ a6, w a6 * ∑ a7, w a7 * lowR C.d0 r.z r.pos
          (if a6 ∈ A then 1 else 0) (if a7 ∈ A then 1 else 0) (adj G a6 a7) := by
      rw [mul_sum]; refine sum_congr rfl fun a6 _ => ?_
      rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun a7 _ => ?_; ring
    rw [e, hinner] at hle
    exact hle.trans (mul_nonpos_of_nonneg_of_nonpos hQl hneg.le)
  · have hfv : ∀ a6 a7, rowZ r (TmC G 8 ![a0, a1, a2, a3, a4, a5, a6, a7]) = 0 := by
      intro a6 a7; unfold rowZ; rw [K1, if_neg hh]
    simp [hfv]

end Exp

section Exp2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sq2c {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ℝ) (k : ℝ) :
    ∑ a, W a * ∑ b, W b * (k * g a * g b) = k * (∑ a, W a * g a) ^ 2 := by
  rw [← sq_two]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sq4c {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ι → ℝ) (k : ℝ) :
    ∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * (k * g a b * g c d) =
      k * (∑ a, W a * ∑ b, W b * g a b) ^ 2 := by
  rw [← sq_four]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem sq6c {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ι → ι → ℝ) (k : ℝ) :
    ∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * ∑ e, W e * ∑ f, W f * (k * g a b c * g d e f) =
      k * (∑ a, W a * ∑ b, W b * ∑ c, W c * g a b c) ^ 2 := by
  rw [← sq_six]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sq8c {ι : Type*} [Fintype ι] (W : ι → ℝ) (g : ι → ι → ι → ι → ℝ) (k : ℝ) :
    ∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * ∑ e, W e * ∑ f, W f * ∑ h, W h * ∑ i, W i *
      (k * g a b c d * g e f h i) = k * (∑ a, W a * ∑ b, W b * ∑ c, W c * ∑ d, W d * g a b c d) ^ 2 := by
  rw [← sq_eight]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {w : V → ℝ}

theorem t6_nonneg (hw : ∀ v, 0 ≤ w v) (k : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ) :
    0 ≤ ∑ x : Fin 8 → V, mu8 w x * (if k = TmC G 8 x % 2 ^ 15 then
      c * f (TmC G 8 x / 2 ^ 15 % 64) * f (TmC G 8 x / 2 ^ 21 % 64) else 0) := by
  rw [sum8]
  simp only [K1, K6, K7]
  refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
  refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
  refine sum_nonneg fun a2 _ => mul_nonneg (hw a2) ?_
  refine sum_nonneg fun a3 _ => mul_nonneg (hw a3) ?_
  refine sum_nonneg fun a4 _ => mul_nonneg (hw a4) ?_
  refine sum_nonneg fun a5 _ => mul_nonneg (hw a5) ?_
  by_cases hk : k = rk6S G a0 a1 a2 a3 a4 a5
  · simp only [if_pos hk]
    rw [sq2c w (fun u => f (cell6S G a0 a1 a2 a3 a4 a5 u)) c]
    exact mul_nonneg hc (sq_nonneg _)
  · simp [if_neg hk]

theorem t4_nonneg (hw : ∀ v, 0 ≤ w v) (k : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ) :
    0 ≤ ∑ x : Fin 8 → V, mu8 w x * (if k = TmC G 8 x % 2 ^ 15 % 64 then
      c * f (TmC G 8 x % 2 ^ 15 / 64) * f (b4 (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21))
      else 0) := by
  rw [sum8]
  simp only [K9]
  simp only [K2, K3]
  refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
  refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
  refine sum_nonneg fun a2 _ => mul_nonneg (hw a2) ?_
  refine sum_nonneg fun a3 _ => mul_nonneg (hw a3) ?_
  by_cases hk : k = g0S G a0 a1 a2 a3
  · simp only [if_pos hk]
    rw [sq4c w (fun u v => f (g4S G a0 a1 a2 a3 u v)) c]
    exact mul_nonneg hc (sq_nonneg _)
  · simp [if_neg hk]

theorem t2_nonneg (hw : ∀ v, 0 ≤ w v) (k : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ) :
    0 ≤ ∑ x : Fin 8 → V, mu8 w x * (if k = TmC G 8 x % 2 ^ 15 % 2 then
      c * f (TmC G 8 x % 2 ^ 15 / 2 % 512) *
        f (b2 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) else 0) := by
  rw [sum8]
  simp only [K10]
  simp only [K4, K5]
  refine sum_nonneg fun a0 _ => mul_nonneg (hw a0) ?_
  refine sum_nonneg fun a1 _ => mul_nonneg (hw a1) ?_
  by_cases hk : k = e01S G a0 a1
  · simp only [if_pos hk]
    rw [sq6c w (fun u v t => f (g2S G a0 a1 u v t)) c]
    exact mul_nonneg hc (sq_nonneg _)
  · simp [if_neg hk]

theorem t0_nonneg (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ) :
    0 ≤ ∑ x : Fin 8 → V, mu8 w x * (c * f (TmC G 8 x % 2 ^ 15 % 64) *
        f (b0 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21))) := by
  rw [sum8]
  simp only [K11]
  simp only [K2]
  rw [sq8c w (fun a b c d => f (g0S G a b c d)) c]
  exact mul_nonneg hc (sq_nonneg _)

theorem list_nonneg {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum :=
  List.sum_nonneg fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact h a ha

theorem list_nonpos {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ a ∈ L, f a ≤ 0) :
    (L.map f).sum ≤ 0 := by
  have := list_nonneg L (fun a => -f a) (fun a ha => by linarith [h a ha])
  rw [← neg_nonneg]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons] at this ⊢
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (list_nonneg L (fun a => -f a) (fun b hb => by linarith [h b (List.mem_cons_of_mem _ hb)]))
    linarith

theorem sqS_ite (C : Cert8) (p : Prop) [Decidable p] (g : List (ℕ × ℕ)) (a b : ℕ) :
    (if p then sqS C g a b else 0) =
      (g.map fun q => if p then (q.1 : ℝ) * uR C q.2 a * uR C q.2 b else 0).sum := by
  unfold sqS; exact ite_list_sum p g _

/-- **The expectation of the certificate polynomial is at most `-1`.** -/
theorem exp_valM_le {C : Cert8} (hconv : convOK8 C = true) (hdat : datOK C = true)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hβ : 1 / 50 < beta G w (1 / 2))
    (hD : avgDeg G w ≤ C.d0) :
    ∑ x : Fin 8 → V, mu8 w x * (valM C (TmC G 8 x) : ℝ) ≤ -1 := by
  simp only [valM_eq hdat, mul_sub, sum_sub_distrib, mul_one, sum_mu8 hw1]
  have hR : ∑ x : Fin 8 → V, mu8 w x * (C.rows.map fun r => rowZ r (TmC G 8 x)).sum ≤ 0 := by
    rw [exp_list8 w C.rows (fun r x => rowZ r (TmC G 8 x))]
    exact list_nonpos _ _ fun r hr => row_exp8_nonpos G hconv hw hw1 hβ hD hr
  have h6 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * (C.g6.map fun g => if g.key = TmC G 8 x % 2 ^ 15 then
      sqS C g.sqs (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21 % 64) else 0).sum := by
    rw [exp_list8 w C.g6 (fun g x => if g.key = TmC G 8 x % 2 ^ 15 then
      sqS C g.sqs (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21 % 64) else 0)]
    refine list_nonneg _ _ fun g _ => ?_
    simp only [sqS_ite]
    rw [exp_list8 w g.sqs]
    exact list_nonneg _ _ fun q _ => t6_nonneg G hw _ _ (Nat.cast_nonneg _) _
  have h4 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * (C.g4.map fun g => if g.key = TmC G 8 x % 2 ^ 15 % 64
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 64) (b4 (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21))
      else 0).sum := by
    rw [exp_list8 w C.g4 (fun g x => if g.key = TmC G 8 x % 2 ^ 15 % 64
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 64) (b4 (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21))
      else 0)]
    refine list_nonneg _ _ fun g _ => ?_
    simp only [sqS_ite]
    rw [exp_list8 w g.sqs]
    exact list_nonneg _ _ fun q _ => t4_nonneg G hw _ _ (Nat.cast_nonneg _) _
  have h2 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * (C.g2.map fun g => if g.key = TmC G 8 x % 2 ^ 15 % 2
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 2 % 512)
        (b2 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) else 0).sum := by
    rw [exp_list8 w C.g2 (fun g x => if g.key = TmC G 8 x % 2 ^ 15 % 2
      then sqS C g.sqs (TmC G 8 x % 2 ^ 15 / 2 % 512)
        (b2 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) else 0)]
    refine list_nonneg _ _ fun g _ => ?_
    simp only [sqS_ite]
    rw [exp_list8 w g.sqs]
    exact list_nonneg _ _ fun q _ => t2_nonneg G hw _ _ (Nat.cast_nonneg _) _
  have h0 : 0 ≤ ∑ x : Fin 8 → V, mu8 w x * sqS C C.g0 (TmC G 8 x % 2 ^ 15 % 64)
      (b0 (TmC G 8 x % 2 ^ 15) (TmC G 8 x / 2 ^ 15 % 64) (TmC G 8 x / 2 ^ 21)) := by
    unfold sqS
    rw [exp_list8 w C.g0]
    exact list_nonneg _ _ fun q _ => t0_nonneg G _ (Nat.cast_nonneg _) _
  linarith

end Exp2

/-- **Certificate ⟹ theorem (eight labels, six roots, propagated orbit codes).** For any
certificate and orbit tables passing the finite checks, every finite triangle-free graph with a
probability weighting and `D ≤ d₀` has `β(G, w, 1/2) ≤ 1/50`. -/
theorem cert8_sound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Cert8} {T : Tab8} {PL : List (List (ℕ × ℕ × ℕ))}
    {AL : List (ℕ × ℕ)} (hconv : convOK8 C = true) (hdat : datOK C = true)
    (hgen : PL.flatten.map Prod.fst = genD 6) (hr6 : repsOK 6 T.R6 = true)
    (hr7 : repsOK 7 T.R7 = true) (hr8 : repsOK 8 T.R8 = true)
    (he6 : ∀ k6 < T.R6.length, e6OK T k6 = true) (he7 : ∀ k7 < T.R7.length, e7OK T k7 = true)
    (hruns : List.Forall₂ (fun p a => run C T p = some a) PL AL)
    (hfin : finOK8 T (AL.map Prod.fst).sum (AL.map Prod.snd).sum = true)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw1 : ∑ v, w v = 1) (hD : avgDeg G w ≤ C.d0) : beta G w (1 / 2) ≤ 1 / 50 := by
  by_contra hβ
  push Not at hβ
  have h1 := avg8_ge G hgen hr6 hr7 hr8 he6 he7 hruns hfin htf hw
  have h2 := exp_valM_le G hconv hdat hw hw1 hβ hD
  linarith

end E128.Eight
