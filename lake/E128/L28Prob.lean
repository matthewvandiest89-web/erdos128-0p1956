import E128.L28Mask
import E128.L27Deg2

/-!
# Phase 28: the distribution of the labelled graph on `n` samples (interface L1, L3)

With the root weight `E128.L27.muR w x = ∏ i, w (x i)` of phase 27:

* `PmN G n w m` — the probability that `n` samples induce the labelled graph (mask) `m`;
  `PmN_eight : PmN G 8 w = Pm8 G w` (bridge to phase 6), `PmN_nonneg`, `sum_PmN` (total mass 1),
  `PmN_perm` (exchangeability, generalises `Pm8_perm`), `PmN_eq_zero` (only triangle-free masks,
  i.e. masks in `genD n`, carry mass);
* `exp_eq_sum_mask`: `Σ_x μ(x) F(TmC x) = Σ_{m < 2^cC n} P(m) F(m)`;
* `marg` (L1): marginalisation `Σ_{x : Fin n → V} μ(x) f(x ∘ ι) = Σ_{y : Fin k → V} μ(y) f(y)` for
  an injective `ι : Fin k → Fin n` and `Σ w = 1`; `muR_perm` (invariance under relabelling).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L28

open E128.Six (bitsToNat testBit_bitsToNat bitsToNat_lt)
open E128.Seven (pairsC cC maskC adjC TmC)
open E128.Eight (permN genD Pm8 mu8 TmC_mem_genD TmC_lt)
open E128.L27 (muR muR_nonneg)

section Prob

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The probability that `n` samples induce the labelled graph `m`. -/
noncomputable def PmN (n : ℕ) (w : V → ℝ) (m : ℕ) : ℝ :=
  ∑ x : Fin n → V, muR w x * (if TmC G n x = m then 1 else 0)

theorem muR_eight (w : V → ℝ) (x : Fin 8 → V) : muR w x = mu8 w x := by
  unfold muR mu8; rfl

/-- **Bridge to phase 6:** at eight labels `PmN` is `Pm8`. -/
theorem PmN_eight (w : V → ℝ) : PmN G 8 w = Pm8 G w := by
  funext m; unfold PmN Pm8; simp only [muR_eight]

theorem PmN_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (n m : ℕ) : 0 ≤ PmN G n w m :=
  sum_nonneg fun x _ => mul_nonneg (muR_nonneg hw x) (by split_ifs <;> norm_num)

theorem sum_muR {w : V → ℝ} (hw1 : ∑ v, w v = 1) (n : ℕ) : ∑ x : Fin n → V, muR w x = 1 := by
  unfold muR
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : V) => w v)]
  simp [hw1]

/-- The weight is invariant under relabelling the samples. -/
theorem muR_perm (w : V → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → V) :
    muR w (x ∘ σ) = muR w x :=
  Equiv.prod_comp σ (fun i => w (x i))

/-- **Expectation as a sum over masks** (interface L3). -/
theorem exp_eq_sum_mask (w : V → ℝ) (n : ℕ) (F : ℕ → ℝ) :
    ∑ x : Fin n → V, muR w x * F (TmC G n x) = ∑ m ∈ range (2 ^ cC n), PmN G n w m * F m := by
  unfold PmN
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hx : TmC G n x ∈ range (2 ^ cC n) := mem_range.2 (TmC_lt G n x)
  rw [sum_eq_single_of_mem _ hx]
  · simp
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]; simp

/-- The masks carry total mass `1`. -/
theorem sum_PmN {w : V → ℝ} (hw1 : ∑ v, w v = 1) (n : ℕ) :
    ∑ m ∈ range (2 ^ cC n), PmN G n w m = 1 := by
  have := exp_eq_sum_mask G w n (fun _ => 1)
  simp only [mul_one] at this
  rw [← this, sum_muR hw1]

/-- Only triangle-free masks (those in `genD n`) carry mass. -/
theorem PmN_eq_zero (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (w : V → ℝ) {n m : ℕ}
    (hm : m ∉ genD n) : PmN G n w m = 0 := by
  unfold PmN
  refine sum_eq_zero fun x _ => ?_
  rw [if_neg]; · simp
  intro h; exact hm (h ▸ TmC_mem_genD G htf n x)

/-- **Exchangeability on `n` labels** (generalises `Pm8_perm`). -/
theorem PmN_perm (w : V → ℝ) {n R : ℕ} (hR : permN n R (fun i => i) = R) {σ : Fin n → Fin n}
    (hσ : Function.Injective σ) : PmN G n w (permN n R σ) = PmN G n w R := by
  set e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have hse : ∀ i, σ (e.symm i) = i := fun i => e.apply_symm_apply i
  have hes : ∀ i, e.symm (σ i) = i := fun i => e.symm_apply_apply i
  let E : (Fin n → V) ≃ (Fin n → V) :=
    { toFun := fun y => y ∘ σ
      invFun := fun y => y ∘ e.symm
      left_inv := fun y => by funext i; simp [hse]
      right_inv := fun y => by funext i; simp [hes] }
  unfold PmN
  rw [← E.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have hmu : muR w (E y) = muR w y := Equiv.prod_comp e (fun i => w (y i))
  have hT : TmC G n (E y) = permN n (TmC G n y) σ := (permN_TmC_all G y σ hσ).symm
  rw [hmu, hT]
  have hiff : permN n (TmC G n y) σ = permN n R σ ↔ TmC G n y = R := by
    constructor
    · intro h
      have h2 : permN n (permN n (TmC G n y) σ) e.symm = permN n (permN n R σ) e.symm := by
        rw [h]
      rw [permN_permN_all _ σ e.symm e.symm.injective,
        permN_permN_all _ σ e.symm e.symm.injective] at h2
      have hid : σ ∘ e.symm = fun i => i := funext hse
      rw [hid, hR, permN_TmC_all G y (fun i => i) (fun a b h => h)] at h2
      exact h2
    · rintro rfl; rfl
  simp only [hiff]

/-! ## Marginalisation (interface L1) -/

/-- A product over `Fin n` whose factors are `1` off the range of an injection `ι`. -/
theorem prod_range_inj {n k : ℕ} (ι : Fin k → Fin n) (hι : Function.Injective ι)
    (d : Fin n → ℝ) (hd : ∀ i, (∀ a, ι a ≠ i) → d i = 1) : ∏ i, d i = ∏ a, d (ι a) := by
  rw [← prod_image (fun a _ b _ h => hι h)]
  symm
  refine prod_subset (subset_univ _) fun i _ hi => hd i fun a ha => hi ?_
  exact mem_image.2 ⟨a, mem_univ _, ha⟩

/-- `Σ_x μ(x) [x ∘ ι = y] = μ(y)`: the law of a sub-tuple. -/
theorem sum_muR_restrict {w : V → ℝ} (hw1 : ∑ v, w v = 1) {n k : ℕ} (ι : Fin k → Fin n)
    (hι : Function.Injective ι) (y : Fin k → V) :
    ∑ x : Fin n → V, muR w x * (if x ∘ ι = y then 1 else 0) = muR w y := by
  classical
  let c : Fin n → V → ℝ := fun i v =>
    if h : ∃ a, ι a = i then (if v = y h.choose then 1 else 0) else 1
  have hc : ∀ a v, c (ι a) v = if v = y a then 1 else 0 := by
    intro a v
    have h : ∃ a', ι a' = ι a := ⟨a, rfl⟩
    have hch : h.choose = a := hι h.choose_spec
    simp only [c, dif_pos h, hch]
  have hind : ∀ x : Fin n → V, (if x ∘ ι = y then (1 : ℝ) else 0) = ∏ i, c i (x i) := by
    intro x
    rw [prod_range_inj ι hι (fun i => c i (x i)) (fun i hi => by
      simp only [c, dif_neg (not_exists.2 hi)])]
    simp only [hc]
    rw [prod_boole]
    by_cases h : x ∘ ι = y
    · rw [if_pos h, if_pos]
      intro a _; exact congrFun h a
    · rw [if_neg h, if_neg]
      intro h'; exact h (funext fun a => h' a (mem_univ _))
  simp only [hind, muR, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => w v * c i v)]
  rw [prod_range_inj ι hι _ (fun i hi => by
    simp only [c, dif_neg (not_exists.2 hi), mul_one, hw1])]
  refine prod_congr rfl fun a _ => ?_
  simp only [hc, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

/-- **Marginalisation (L1).** For an injective `ι : Fin k → Fin n` and `Σ w = 1`. -/
theorem marg {w : V → ℝ} (hw1 : ∑ v, w v = 1) {n k : ℕ} (ι : Fin k → Fin n)
    (hι : Function.Injective ι) (f : (Fin k → V) → ℝ) :
    ∑ x : Fin n → V, muR w x * f (x ∘ ι) = ∑ y : Fin k → V, muR w y * f y := by
  have e1 : ∀ x : Fin n → V, muR w x * f (x ∘ ι) =
      ∑ y : Fin k → V, f y * (muR w x * (if x ∘ ι = y then 1 else 0)) := by
    intro x
    rw [sum_eq_single (x ∘ ι)]
    · rw [if_pos rfl, mul_one, mul_comm]
    · intro y _ hy; rw [if_neg (Ne.symm hy)]; simp
    · simp
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, sum_muR_restrict hw1 ι hι y, mul_comm]

/-- Marginalisation in mask form: a statistic of the sub-tuple `ι` of `n` samples. -/
theorem marg_mask {w : V → ℝ} (hw1 : ∑ v, w v = 1) {n k : ℕ} (ι : Fin k → Fin n)
    (hι : Function.Injective ι) (F : ℕ → ℝ) :
    ∑ x : Fin n → V, muR w x * F (subMask k (fun a => (ι a).val) (TmC G n x)) =
      ∑ y : Fin k → V, muR w y * F (TmC G k y) := by
  simp only [subMask_TmC G _ ι hι]
  exact marg hw1 ι hι (fun y => F (TmC G k y))

end Prob

end E128.L28
