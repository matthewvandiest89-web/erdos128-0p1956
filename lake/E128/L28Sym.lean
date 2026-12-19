import E128.L28Prob

/-!
# Phase 28: symmetrisation and covering (interface L4)

* `sym_sum` (general): for a relabelling-invariant weight on sample tuples `x : α → V` and any
  statistic `T` of the tuple that is equivariant (`T (x ∘ σ) = act σ (T x)`),
  `Σ_x μ(x) Φ(T x) = Σ_x μ(x) · (1/|S_α|) Σ_σ Φ(σ·T x)`.
* `sym_sum_finset` (abstract model): for a weight `p` on a finite set `S` of labelled graphs that is
  invariant under relabelling, `Σ_{g ∈ S} p(g) Φ(g) = Σ_{g ∈ S} p(g) Φ̄(g)`.
* `symF n F m = Σ_{σ ∈ S_n} F(σ·m)` (the un-normalised orbit sum) with `symF_perm`: it is the
  same on every relabelling of `m` — the representatives need not be distinct or normalised.
* `exp_sym`: `E[F(TmC)] = Σ_x μ(x) · symF F (TmC x) / n!` and `exp_sym_mask`:
  `= Σ_{m < 2^cC n} P(m) · symF F m / n!` (the form `E[Φ] = Σ_M P(M) Φ̄(M)`).
* **Covering only:** `orbit_nonneg`, `orbit_ge` — if every triangle-free mask (`genD n`) is a
  relabelling of some `r ∈ reps` and `symF F r ≥ c·n!` for all `r ∈ reps`, then `E[F] ≥ c`.
  `exp_sym_cover` gives the weighted identity `E[F] = Σ_r W_r · symF F r / n!` for any choice
  function into a covering list, with `W_r ≥ 0`, `Σ W_r = 1`.
* **Covering from a table (as phase 6, class by class):** `cover_succ` — covering of `genD n`
  by `R` and, for every `r ∈ R` and every independent extension set `S`, a relabelling of
  `ext n r S` from `R'`, give covering of `genD (n+1)` by `R'`; `coverTabOK`/`coverTab_sound`
  is the Boolean (kernel-checkable) form with explicit permutation codes, and `cover_zero`
  starts the chain.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L28

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt)
open E128.Seven (pairsC cC maskC adjC TmC bitsToNat_ofFn_testBit)
open E128.Eight (permN genD ext indepB genD_succ genD_lt ext_perm hat hat_inj decodeP permOKN
  permOKN_inj TmC_mem_genD)
open E128.L27 (muR muR_nonneg)

/-! ## General symmetrisation -/

section General

variable {α V Γ : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]

/-- Relabelling the coordinates of a sample tuple is a bijection. -/
def compPerm (σ : Equiv.Perm α) : (α → V) ≃ (α → V) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- **Symmetrisation.** -/
theorem sym_sum (mu : (α → V) → ℝ) (hmu : ∀ (σ : Equiv.Perm α) x, mu (x ∘ σ) = mu x)
    (T : (α → V) → Γ) (act : Equiv.Perm α → Γ → Γ)
    (hT : ∀ (σ : Equiv.Perm α) x, T (x ∘ σ) = act σ (T x))
    (Φ : Γ → ℝ) :
    ∑ x, mu x * Φ (T x) =
      ∑ x, mu x * ((Fintype.card (Equiv.Perm α) : ℝ)⁻¹ * ∑ σ, Φ (act σ (T x))) := by
  have hone : ∀ σ : Equiv.Perm α, ∑ x, mu x * Φ (act σ (T x)) = ∑ x, mu x * Φ (T x) := by
    intro σ
    calc ∑ x, mu x * Φ (act σ (T x))
        = ∑ x, mu (compPerm σ x) * Φ (T (compPerm σ x)) :=
          sum_congr rfl fun x _ => by simp only [compPerm, Equiv.coe_fn_mk, hmu, hT]
      _ = ∑ x, mu x * Φ (T x) := (compPerm σ).sum_comp (fun y => mu y * Φ (T y))
  have hc : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := Equiv.Perm α); positivity
  calc ∑ x, mu x * Φ (T x)
      = (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ * ∑ _σ : Equiv.Perm α, ∑ x, mu x * Φ (T x) := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ * ∑ σ : Equiv.Perm α, ∑ x, mu x * Φ (act σ (T x)) := by
        simp only [hone]
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [mul_sum]
        exact sum_congr rfl fun σ _ => by ring

end General

/-- **Symmetrisation, abstract model.** A weight `p` on a finite set `S` of labelled graphs,
invariant under a relabelling action that maps `S` to itself (with inverses). -/
theorem sym_sum_finset {Gp Γ : Type*} [Group Gp] [Fintype Gp] (S : Finset Γ)
    (act : Gp → Γ → Γ) (hS : ∀ σ g, g ∈ S → act σ g ∈ S)
    (hinv : ∀ σ g, g ∈ S → act σ⁻¹ (act σ g) = g) (p Φ : Γ → ℝ) (hp : ∀ σ g, p (act σ g) = p g) :
    ∑ g ∈ S, p g * Φ g = ∑ g ∈ S, p g * ((Fintype.card Gp : ℝ)⁻¹ * ∑ σ, Φ (act σ g)) := by
  have hone : ∀ σ : Gp, ∑ g ∈ S, p g * Φ (act σ g) = ∑ g ∈ S, p g * Φ g := by
    intro σ
    refine sum_nbij' (act σ) (act σ⁻¹) (fun g hg => hS σ g hg) (fun g hg => hS σ⁻¹ g hg)
      (fun g hg => hinv σ g hg) (fun g hg => ?_) (fun g _ => by rw [hp])
    have := hinv σ⁻¹ g hg; rwa [inv_inv] at this
  have hc : (Fintype.card Gp : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := Gp); positivity
  calc ∑ g ∈ S, p g * Φ g
      = (Fintype.card Gp : ℝ)⁻¹ * ∑ _σ : Gp, ∑ g ∈ S, p g * Φ g := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = (Fintype.card Gp : ℝ)⁻¹ * ∑ σ : Gp, ∑ g ∈ S, p g * Φ (act σ g) := by simp only [hone]
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [mul_sum]
        exact sum_congr rfl fun σ _ => by ring

/-! ## Masks -/

/-- The orbit sum `Σ_{σ ∈ S_n} F(σ·m)` (not divided by `n!`). -/
noncomputable def symF (n : ℕ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), F (permN n m σ)

/-- The orbit sum is the same on every relabelling (no normalisation needed). -/
theorem symF_perm {n : ℕ} (F : ℕ → ℝ) (r : ℕ) {τ : Fin n → Fin n} (hτ : Function.Injective τ) :
    symF n F (permN n r τ) = symF n F r := by
  set e : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  unfold symF
  have h : ∀ σ : Equiv.Perm (Fin n), permN n (permN n r τ) σ = permN n r ⇑(e * σ) := by
    intro σ; rw [permN_permN_all r τ σ σ.injective, Equiv.Perm.coe_mul]; rfl
  simp only [h]
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun σ : Equiv.Perm (Fin n) => F (permN n r ⇑σ))

section Sem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Symmetrised expectation on `n` samples.** -/
theorem exp_sym (w : V → ℝ) (n : ℕ) (F : ℕ → ℝ) :
    ∑ x : Fin n → V, muR w x * F (TmC G n x) =
      ∑ x : Fin n → V, muR w x * ((n.factorial : ℝ)⁻¹ * symF n F (TmC G n x)) := by
  have := sym_sum (muR w) (fun σ x => muR_perm w σ x) (TmC G n)
    (fun (σ : Equiv.Perm (Fin n)) m => permN n m ⇑σ)
    (fun (σ : Equiv.Perm (Fin n)) x => (permN_TmC_all G x σ σ.injective).symm) F
  rw [this, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- **`E[Φ] = Σ_M P(M) Φ̄(M)`**, the sum running over all masks `M < 2^cC n`. -/
theorem exp_sym_mask (w : V → ℝ) (n : ℕ) (F : ℕ → ℝ) :
    ∑ x : Fin n → V, muR w x * F (TmC G n x) =
      ∑ m ∈ range (2 ^ cC n), PmN G n w m * ((n.factorial : ℝ)⁻¹ * symF n F m) := by
  rw [exp_sym G w n F, exp_eq_sum_mask G w n (fun m => (n.factorial : ℝ)⁻¹ * symF n F m)]

/-- Every triangle-free mask on `n` labels is a relabelling of some `r ∈ R`. -/
def Covers (n : ℕ) (R : List ℕ) : Prop :=
  ∀ m ∈ genD n, ∃ r ∈ R, ∃ τ : Fin n → Fin n, Function.Injective τ ∧ permN n r τ = m

/-- **Orbit check, lower bound (covering only, representatives need not be distinct).** -/
theorem orbit_ge (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) {n : ℕ} (F : ℕ → ℝ) (R : List ℕ)
    (hcov : Covers n R) (c : ℝ) (hpos : ∀ r ∈ R, c * n.factorial ≤ symF n F r) :
    c ≤ ∑ x : Fin n → V, muR w x * F (TmC G n x) := by
  rw [exp_sym G w n F]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc c = ∑ x : Fin n → V, muR w x * c := by rw [← sum_mul, sum_muR hw1, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (muR_nonneg hw x)
      obtain ⟨r, hr, τ, hτ, hrm⟩ := hcov _ (TmC_mem_genD G htf n x)
      rw [← hrm, symF_perm F r hτ, le_inv_mul_iff₀ hf, mul_comm]
      exact hpos r hr

/-- **Orbit check, non-negativity (covering only).** No normalisation of `w` is needed. -/
theorem orbit_nonneg (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {n : ℕ} (F : ℕ → ℝ) (R : List ℕ) (hcov : Covers n R)
    (hpos : ∀ r ∈ R, 0 ≤ symF n F r) :
    0 ≤ ∑ x : Fin n → V, muR w x * F (TmC G n x) := by
  rw [exp_sym G w n F]
  refine sum_nonneg fun x _ => mul_nonneg (muR_nonneg hw x) ?_
  obtain ⟨r, hr, τ, hτ, hrm⟩ := hcov _ (TmC_mem_genD G htf n x)
  rw [← hrm, symF_perm F r hτ]
  exact mul_nonneg (by positivity) (hpos r hr)

/-- **Weighted form with a choice of representatives.** `ch m` is an index into `R` with `m` a
relabelling of `R[ch m]`; the weights `W k = Σ_x μ(x) [ch (TmC x) = k]` are `≥ 0` and sum to `1`. -/
theorem exp_sym_cover (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (w : V → ℝ) {n : ℕ}
    (F : ℕ → ℝ) (R : List ℕ) (ch : ℕ → ℕ) (hch : ∀ m ∈ genD n, ch m < R.length ∧
      ∃ τ : Fin n → Fin n, Function.Injective τ ∧ permN n (R.getD (ch m) 0) τ = m) :
    ∑ x : Fin n → V, muR w x * F (TmC G n x) =
      ∑ k ∈ range R.length, (∑ x : Fin n → V, muR w x * (if ch (TmC G n x) = k then 1 else 0)) *
        ((n.factorial : ℝ)⁻¹ * symF n F (R.getD k 0)) := by
  rw [exp_sym G w n F]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨hlt, τ, hτ, hrm⟩ := hch _ (TmC_mem_genD G htf n x)
  rw [sum_eq_single_of_mem (ch (TmC G n x)) (mem_range.2 hlt)]
  · have hs := symF_perm F (R.getD (ch (TmC G n x)) 0) hτ
    rw [hrm] at hs
    rw [if_pos rfl, mul_one, hs]
  · intro k _ hk; rw [if_neg (Ne.symm hk)]; simp

end Sem

/-! ## Covering, class by class (an extension table as in phase 6) -/

theorem cover_zero : Covers 0 [0] := by
  intro m hm
  refine ⟨0, List.mem_singleton_self _, fun i => i, fun _ _ h => h, ?_⟩
  simp [genD] at hm
  subst hm
  rfl

/-- **Covering, one label more.** -/
theorem cover_succ {n : ℕ} (R R' : List ℕ) (hR : ∀ r ∈ R, r < 2 ^ cC n) (hcov : Covers n R)
    (htab : ∀ r ∈ R, ∀ S, S < 2 ^ n → indepB n r S = true →
      ∃ r' ∈ R', ∃ τ : Fin (n + 1) → Fin (n + 1), Function.Injective τ ∧
        permN (n + 1) r' τ = ext n r S) :
    Covers (n + 1) R' := by
  intro m hm
  rw [genD_succ] at hm
  obtain ⟨m0, hm0, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hm
  obtain ⟨hTlt, hTind⟩ := List.mem_filter.1 hT
  rw [List.mem_range] at hTlt
  obtain ⟨r, hr, τ, hτ, rfl⟩ := hcov m0 hm0
  set e : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  set S := bitsToNat ((List.finRange n).map fun j => T.testBit (e.symm j))
  have hS : ∀ i : Fin n, S.testBit (τ i) = T.testBit i := by
    intro i
    have h1 : e.symm (τ i) = i := e.symm_apply_apply i
    exact (bitsToNat_ofFn_testBit (fun j => T.testBit (e.symm j)) (τ i)).trans (by simp only [h1])
  have hSlt : S < 2 ^ n := by
    simpa using bitsToNat_lt ((List.finRange n).map fun j => T.testBit (e.symm j))
  have hind : indepB n r S = true := indep_perm_all hτ hS hTind
  obtain ⟨r', hr', τ', hτ', heq⟩ := htab r hr S hSlt hind
  refine ⟨r', hr', τ' ∘ hat τ, hτ'.comp (hat_inj hτ), ?_⟩
  rw [ext_perm (hR r hr) hTlt τ hS, ← heq, permN_permN_all r' τ' (hat τ) (hat_inj hτ)]

/-- The extension table, kernel-checkable: row `i` of `tab` gives, for each `S < 2^n`, an index
into `R'` and a permutation code (as `decodeP (n+1)`). -/
def coverTabOK (n : ℕ) (R R' : List ℕ) (tab : List (List (ℕ × ℕ))) : Bool :=
  (List.range R.length).all fun i =>
    decide (R.getD i 0 < 2 ^ cC n) && (List.range (2 ^ n)).all fun S =>
      !indepB n (R.getD i 0) S ||
        (decide (((tab.getD i []).getD S (0, 0)).1 < R'.length) &&
          permOKN (n + 1) ((tab.getD i []).getD S (0, 0)).2 &&
          permN (n + 1) (R'.getD ((tab.getD i []).getD S (0, 0)).1 0)
              (decodeP (n + 1) ((tab.getD i []).getD S (0, 0)).2) == ext n (R.getD i 0) S)

theorem coverTab_sound {n : ℕ} {R R' : List ℕ} {tab : List (List (ℕ × ℕ))}
    (h : coverTabOK n R R' tab = true) (hcov : Covers n R) : Covers (n + 1) R' := by
  simp only [coverTabOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have key : ∀ r ∈ R, ∃ i, i < R.length ∧ R.getD i 0 = r := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨i, hi, by rw [List.getD_eq_getElem]⟩
  refine cover_succ R R' (fun r hr => ?_) hcov (fun r hr S hS hind => ?_)
  · obtain ⟨i, hi, rfl⟩ := key r hr
    exact (h i hi).1
  · obtain ⟨i, hi, rfl⟩ := key r hr
    rcases (h i hi).2 S hS with h0 | ⟨⟨hk, hc⟩, heq⟩
    · rw [hind] at h0; exact absurd h0 (by simp)
    · refine ⟨_, ?_, _, permOKN_inj hc, heq⟩
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk

end E128.L28
