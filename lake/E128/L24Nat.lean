import E128.L23Bridge

/-!
# Lean phase 24 (note 211L): the literal sparse statement of phase 23 stated purely in `ℕ`

`erdos128_sparse_nat` restates `E128.L23.erdos128_sparse` with natural-number hypothesis and conclusion
(no real coercions in the statement): `10000·(2|E|) ≤ 1933·n²`, `G.CliqueFree 3`, `n ≥ 1` ⟹ some
`S` with `|S| = ⌊n/2⌋` and `50·e(S) ≤ n²`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace E128.L24

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem erdos128_sparse_nat (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3)
    (hE : 10000 * (2 * G.edgeFinset.card) ≤ 1933 * (Fintype.card V) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card ≤ (Fintype.card V) ^ 2 := by
  have hE' : 2 * (G.edgeFinset.card : ℝ) ≤ 1933 / 10000 * (Fintype.card V : ℝ) ^ 2 := by
    have : ((10000 * (2 * G.edgeFinset.card) : ℕ) : ℝ) ≤ ((1933 * (Fintype.card V) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hE
    push_cast at this
    linarith
  obtain ⟨S, hS, hS2⟩ := E128.L23.erdos128_sparse G hn htf hE'
  refine ⟨S, hS, ?_⟩
  have : ((50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℕ) : ℝ) ≤
      (((Fintype.card V) ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

end E128.L24
