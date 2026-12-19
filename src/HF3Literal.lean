import HF3End

/-! Literal (unweighted) forms of the bound 0.1956, from `E128.HF3.bound` via the generic bridge of phase 27. -/
namespace E128.HF3
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Every triangle-free graph on `n ≥ 1` vertices with `2|E| ≤ 0.1956 n²` has a set of `⌊n/2⌋` vertices
spanning at most `n²/50` edges. -/
theorem erdos128_sparse_01956 (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1956 / 10000 * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 :=
  E128.L27B.erdos128_sparse_of bound.{u} G hn htf hE

/-- Natural-number form: `10000·(2|E|) ≤ 1956·n²` ⟹ some `⌊n/2⌋`-set `S` with `50·e(S) ≤ n²`. -/
theorem erdos128_sparse_nat_01956 (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3) (hE : 10000 * (2 * G.edgeFinset.card) ≤ 1956 * (Fintype.card V) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card ≤ (Fintype.card V) ^ 2 :=
  E128.L27B.erdos128_sparse_nat_of (a := 1956) (b := 10000) (by norm_num)
    (by
      intro V' _ _ G' _ htf' w hw hw1 hD
      exact bound.{u} G' htf' hw hw1 (by simpa using hD)) G hn htf hE

#print axioms erdos128_sparse_01956
#print axioms erdos128_sparse_nat_01956
end E128.HF3
