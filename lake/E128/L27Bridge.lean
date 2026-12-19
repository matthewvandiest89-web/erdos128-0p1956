import E128.L24Nat

/-!
# Lean phase 27 (note 214L): the 210L bridge for an arbitrary density bound

`GeneralBound d` is the statement of `E128.Eight.general_bound_01933` with `1933/10000` replaced by `d`
(same `avgDeg`, `beta`, hypotheses `htf`, `hw`, `hw1`). From it, the literal forms of phases 23/24 follow for
the same `d`, by the proofs of `E128.L23.erdos128_sparse` etc. with `d` symbolic. The 0.1933 case is recovered
as an instance (`erdos128_sparse_01933'` has exactly the statement of `E128.L23.erdos128_sparse`), and a
future `general_bound_01956` plugs in as `GeneralBound (1956/10000)`; `GeneralBound.mono` then gives
`general_bound_01933` back from it (consistency check).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

universe u

namespace E128.L27B

/-- The general bound at density `d`: the statement of `general_bound_01933` with `d` for `1933/10000`. -/
def GeneralBound (d : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) → ∀ {w : V → ℝ}, (∀ v, 0 ≤ w v) →
      ∑ v, w v = 1 → avgDeg G w ≤ d → beta G w (1 / 2) ≤ 1 / 50

/-- Monotonicity in `d`. -/
theorem GeneralBound.mono {d d' : ℝ} (hdd : d ≤ d') (h : GeneralBound.{u} d') :
    GeneralBound.{u} d := by
  intro V _ _ G _ htf w hw hw1 hD
  exact h G htf hw hw1 (hD.trans hdd)

/-- Phase 10 as an instance. -/
theorem gb_01933 : GeneralBound.{u} (1933 / 10000) := by
  intro V _ _ G _ htf w hw hw1 hD
  exact Eight.general_bound_01933 G htf hw hw1 hD

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Literal sparse form for any `d`.** -/
theorem erdos128_sparse_of {d : ℝ} (hgb : GeneralBound.{u} d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) (htf : G.CliqueFree 3)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ d * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
  apply L23.half_set_of_beta G hn
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hw : ∀ v : V, 0 ≤ (fun _ => 1 / (Fintype.card V : ℝ)) v := fun _ => by positivity
  have hw1 : ∑ v : V, (fun _ : V => 1 / (Fintype.card V : ℝ)) v = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hD : avgDeg G (fun _ => 1 / (Fintype.card V : ℝ)) ≤ d := by
    rw [L23.avgDeg_uniform]
    calc (1 / (Fintype.card V : ℝ)) ^ 2 * (2 * (G.edgeFinset.card : ℝ))
        ≤ (1 / (Fintype.card V : ℝ)) ^ 2 * (d * (Fintype.card V : ℝ) ^ 2) := by
          gcongr
      _ = d := by field_simp
  exact hgb G (L23.tf_of_cliqueFree G htf) hw hw1 hD

/-- Contrapositive (triangle) for any `d`. -/
theorem erdos128_sparse_triangle_of {d : ℝ} (hgb : GeneralBound.{u} d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ d * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  by_contra hno
  have htf : G.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact hno ⟨a, b, c, hab, hbc, hac⟩
  obtain ⟨S, hS, hle⟩ := erdos128_sparse_of hgb G hn htf hE
  exact absurd (hdense S hS) (not_lt.2 hle)

/-- Contrapositive (Mathlib clique form) for any `d`. -/
theorem erdos128_sparse_not_cliqueFree_of {d : ℝ} (hgb : GeneralBound.{u} d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ d * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ¬ G.CliqueFree 3 := fun htf => by
  obtain ⟨S, hS, hle⟩ := erdos128_sparse_of hgb G hn htf hE
  exact absurd (hdense S hS) (not_lt.2 hle)

/-- Natural-number form for `d = a/b`: `b·(2|E|) ≤ a·n²` ⟹ some `⌊n/2⌋`-set with `50·e(S) ≤ n²`. -/
theorem erdos128_sparse_nat_of {a b : ℕ} (hb : 0 < b) (hgb : GeneralBound.{u} ((a : ℝ) / b))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) (htf : G.CliqueFree 3)
    (hE : b * (2 * G.edgeFinset.card) ≤ a * (Fintype.card V) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card ≤ (Fintype.card V) ^ 2 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hE' : 2 * (G.edgeFinset.card : ℝ) ≤ (a : ℝ) / b * (Fintype.card V : ℝ) ^ 2 := by
    have : ((b * (2 * G.edgeFinset.card) : ℕ) : ℝ) ≤ ((a * (Fintype.card V) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hE
    push_cast at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hbR]
    linarith
  obtain ⟨S, hS, hS2⟩ := erdos128_sparse_of hgb G hn htf hE'
  refine ⟨S, hS, ?_⟩
  have : ((50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℕ) : ℝ) ≤
      (((Fintype.card V) ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- Consistency: the generic bridge at `d = 0.1933` gives exactly `E128.L23.erdos128_sparse`. -/
theorem erdos128_sparse_01933' (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1933 / 10000 * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 :=
  erdos128_sparse_of gb_01933.{u} G hn htf hE

/-- Consistency: the generic natural-number form at `1933/10000` gives `E128.L24.erdos128_sparse_nat`. -/
theorem erdos128_sparse_nat_01933' (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3)
    (hE : 10000 * (2 * G.edgeFinset.card) ≤ 1933 * (Fintype.card V) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card ≤ (Fintype.card V) ^ 2 :=
  erdos128_sparse_nat_of (a := 1933) (b := 10000) (by norm_num)
    (by
      intro V' _ _ G' _ htf' w hw hw1 hD
      exact Eight.general_bound_01933 G' htf' hw hw1 (by simpa using hD)) G hn htf hE

end E128.L27B
