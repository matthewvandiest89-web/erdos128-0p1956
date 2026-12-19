import E128.Cert01933
import E128.Sharpness

/-!
# Lean phase 23: from the weighted bound to the literal Erdős #128 statement (sparse range)

`E128.Eight.general_bound_01933` (phase 10) says: for a triangle-free `G`, weights `w ≥ 0` with
`Σw = 1` and `avgDeg G w ≤ 0.1933`, the fractional half cost satisfies `β(G, w, 1/2) ≤ 1/50`.

This file turns that into the literal graph statement with plain Mathlib notions:

* `erdos128_sparse` : `G.CliqueFree 3`, `n = |V| ≥ 1`, `2|E(G)| ≤ 0.1933 n²`
  ⟹ there is `S ⊆ V` with `|S| = ⌊n/2⌋` (natural-number division `n / 2`) spanning at most `n²/50`
  edges (counted as `#{e ∈ E(G) | e ∈ S.sym2}`, i.e. edges with both ends in `S`).
* `erdos128_sparse_triangle`, `erdos128_sparse_not_cliqueFree` : the contrapositive in Erdős's form.

Route: uniform weights `c = 1/n` give `avgDeg = 2|E|/n²` (`avgDeg_uniform`); T2
(`beta_eq_cost_one_fractional`) gives a minimiser `y` with at most one fractional coordinate;
`uniform_one_frac` makes all other coordinates `0` or `c`; dropping the fractional vertex gives
`z = c·1_S ≤ y` with `cost z ≤ cost y` (`cost_mono`, all coefficients `≥ 0`), and
`cost (c·1_S) = c²·e(S)` (`cost_indicator`). The mass equation `c|S| + y_{v₀} = 1/2` with
`0 ≤ y_{v₀} < c` (`y_{v₀} = 0` when there is no fractional vertex) forces `|S| = ⌊n/2⌋`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128.L23

variable {V : Type*} [Fintype V] [DecidableEq V]

section Count

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` restricted to `S`, as a graph on all of `V`. -/
def inGraph (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

instance inGraph_decRel (S : Finset V) : DecidableRel (inGraph G S).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ S ∧ v ∈ S))

theorem inGraph_edgeFinset (S : Finset V) :
    (inGraph G S).edgeFinset = G.edgeFinset.filter (fun e => e ∈ S.sym2) := by
  ext e
  refine Sym2.ind (fun a b => ?_) e
  · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_filter, Finset.mem_sym2_iff,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    simp only [inGraph]

theorem sum_univ_ite (S : Finset V) (f : V → ℝ) :
    ∑ u, (if u ∈ S then f u else 0) = ∑ u ∈ S, f u := by
  rw [sum_ite_mem, univ_inter]

/-- `Σ_{u∈S} Σ_{v∈S} [u ~ v] = 2·#{edges with both ends in S}`. -/
theorem sum_adj_eq (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ S, adj G u v =
      2 * ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) := by
  rw [← inGraph_edgeFinset]
  have h := (inGraph G S).sum_degrees_eq_twice_card_edges
  have h' : ((∑ v, (inGraph G S).degree v : ℕ) : ℝ) = 2 * ((inGraph G S).edgeFinset.card : ℝ) := by
    rw [h]; push_cast; ring
  rw [← h']
  push_cast
  have hdeg : ∀ u, ((inGraph G S).degree u : ℝ) =
      if u ∈ S then ∑ v ∈ S, adj G u v else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
    push_cast
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      rw [← sum_univ_ite S]
      refine sum_congr rfl fun v _ => ?_
      by_cases h1 : G.Adj u v <;> by_cases h3 : v ∈ S <;> simp [inGraph, adj, h1, hu, h3]
    · simp only [hu, ↓reduceIte]
      refine sum_eq_zero fun v _ => ?_
      simp [inGraph, hu]
  simp only [hdeg]
  rw [sum_univ_ite]

/-- The edge cost of `c·1_S` is `c²·e(S)`. -/
theorem cost_indicator (c : ℝ) (S : Finset V) :
    cost G (fun u => if u ∈ S then c else 0) =
      c ^ 2 * ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) := by
  have h := sum_adj_eq G S
  have key : ∑ u, ∑ v, adj G u v * (if u ∈ S then c else 0) * (if v ∈ S then c else 0) =
      c ^ 2 * ∑ u ∈ S, ∑ v ∈ S, adj G u v := by
    rw [mul_sum, ← sum_univ_ite S]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      rw [mul_sum, ← sum_univ_ite S]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]; ring
      · simp [hv]
    · simp [hu]
  change bil G _ _ / 2 = _
  unfold bil
  rw [key, h]; ring

/-- The edge cost is monotone on nonnegative vectors (all coefficients are `≥ 0`). -/
theorem cost_mono {y z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (hzy : ∀ v, z v ≤ y v) :
    cost G z ≤ cost G y := by
  have h : bil G z z ≤ bil G y y :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => by
      have ha := adj_nonneg G u v
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hzy u) ha) (hzy v) (hz v)
        (mul_nonneg ha ((hz u).trans (hzy u)))
  change bil G z z / 2 ≤ bil G y y / 2
  linarith

/-- With uniform weights `c`: `avgDeg = c²·2|E|`. -/
theorem avgDeg_uniform (c : ℝ) :
    avgDeg G (fun _ => c) = c ^ 2 * (2 * (G.edgeFinset.card : ℝ)) := by
  have h := sum_adj_eq G univ
  have hf : G.edgeFinset.filter (fun e => e ∈ (univ : Finset V).sym2) = G.edgeFinset :=
    filter_true_of_mem fun e _ => Finset.mem_sym2_iff.2 fun a _ => mem_univ a
  rw [hf] at h
  unfold avgDeg bil
  rw [← h, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  ring

/-- `G.CliqueFree 3` is the triangle-freeness used by the certificate theorems. -/
theorem tf_of_cliqueFree (h : G.CliqueFree 3) :
    ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
  intro a b c hab hbc hac
  exact h {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

end Count

section Main

/-- **Core rounding step.** If the uniform weighting `1/n` has fractional half cost
`β(G, 1/n, 1/2) ≤ 1/50`, then some `⌊n/2⌋`-set spans at most `n²/50` edges. -/
theorem half_set_of_beta (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hβ : beta G (fun _ => 1 / (Fintype.card V : ℝ)) (1 / 2) ≤ 1 / 50) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
  set n := Fintype.card V with hn_def
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := 1 / (n : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hcn : c * n = 1 := by rw [hc]; field_simp
  have hw : ∀ v : V, 0 ≤ (fun _ => c) v := fun _ => hc0.le
  have hw1 : ∑ v : V, (fun _ : V => c) v = 1 := by
    simp only [sum_const, card_univ, ← hn_def, nsmul_eq_mul]; linarith
  obtain ⟨y, hy, hb, hone⟩ := beta_eq_cost_one_fractional G hw (s := 1 / 2) (by norm_num)
    (by rw [hw1]; norm_num)
  have hcost : cost G y ≤ 1 / 50 := by rw [← hb]; exact hβ
  set S := univ.filter (fun u => y u = c) with hS
  set z : V → ℝ := fun u => if u ∈ S then c else 0 with hz
  have hz0 : ∀ v, 0 ≤ z v := fun v => by
    simp only [hz]; split_ifs <;> linarith
  have hzy : ∀ v, z v ≤ y v := fun v => by
    simp only [hz]; split_ifs with h
    · rw [hS, mem_filter] at h; exact h.2.ge
    · exact hy.nonneg v
  have hzsum : ∑ u, z u = c * (S.card : ℝ) := by
    simp only [hz]; rw [sum_univ_ite, sum_const, nsmul_eq_mul]; ring
  -- the edge bound
  have hedge : ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (n : ℝ) ^ 2 / 50 := by
    have h1 := (cost_mono G hz0 hzy).trans hcost
    rw [hz, cost_indicator] at h1
    have h2 : (n : ℝ) ^ 2 * (c ^ 2 * ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) =
        ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) := by
      rw [← mul_assoc, ← mul_pow, mul_comm (n : ℝ) c, hcn, one_pow, one_mul]
    rw [← h2]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
    linarith
  refine ⟨S, ?_, hedge⟩
  -- the cardinality: mass equation `c|S| + t = 1/2` with `0 ≤ t < c`
  obtain ⟨t, ht0, htc, hmass⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < c ∧ c * (S.card : ℝ) + t = 1 / 2 := by
    rcases uniform_one_frac hy hone with ⟨hall, -⟩ | ⟨v0, ⟨h0, h1⟩, -, hoth⟩
    · refine ⟨0, le_refl 0, hc0, ?_⟩
      have hyz : y = z := funext fun u => by
        simp only [hz, hS, mem_filter, mem_univ, true_and]
        rcases hall u with h | h
        · rw [h]; simp [hc0.ne]
        · rw [h]; simp
      rw [← hzsum, ← hyz, hy.sum_eq]; ring
    · refine ⟨y v0, h0.le, h1, ?_⟩
      have hyz : ∀ u, y u = z u + (if u = v0 then y v0 else 0) := fun u => by
        simp only [hz, hS, mem_filter, mem_univ, true_and]
        by_cases hu : u = v0
        · simp [hu, h1.ne]
        · simp only [hu, ↓reduceIte, add_zero]
          rcases hoth u hu with h | h
          · rw [h]; simp [hc0.ne]
          · rw [h]; simp
      have := hy.sum_eq
      rw [sum_congr rfl fun u _ => hyz u, sum_add_distrib, hzsum] at this
      simpa only [sum_ite_eq', mem_univ, ↓reduceIte] using this
  have hk : (S.card : ℝ) + t * n = n / 2 := by
    linear_combination (n : ℝ) * hmass - (S.card : ℝ) * hcn
  have htn0 : 0 ≤ t * n := mul_nonneg ht0 hnpos.le
  have htn1 : t * n < 1 := by rw [← hcn]; exact mul_lt_mul_of_pos_right htc hnpos
  have hA : 2 * S.card ≤ n := by exact_mod_cast (by linarith : (2 * (S.card : ℝ)) ≤ n)
  have hB : n < 2 * S.card + 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2 * (S.card : ℝ) + 2)
  omega

/-- **Erdős #128 in the sparse range (literal form).** Let `G` be a finite simple graph on `n ≥ 1`
vertices with no triangle and `2|E(G)| ≤ 0.1933·n²`. Then some set of `⌊n/2⌋` vertices spans at most
`n²/50` edges. -/
theorem erdos128_sparse (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (htf : G.CliqueFree 3)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1933 / 10000 * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
  apply half_set_of_beta G hn
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hw : ∀ v : V, 0 ≤ (fun _ => 1 / (Fintype.card V : ℝ)) v := fun _ => by positivity
  have hw1 : ∑ v : V, (fun _ : V => 1 / (Fintype.card V : ℝ)) v = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hD : avgDeg G (fun _ => 1 / (Fintype.card V : ℝ)) ≤ 1933 / 10000 := by
    rw [avgDeg_uniform]
    calc (1 / (Fintype.card V : ℝ)) ^ 2 * (2 * (G.edgeFinset.card : ℝ))
        ≤ (1 / (Fintype.card V : ℝ)) ^ 2 * (1933 / 10000 * (Fintype.card V : ℝ) ^ 2) := by
          gcongr
      _ = 1933 / 10000 := by field_simp
  exact Eight.general_bound_01933 G (tf_of_cliqueFree G htf) hw hw1 hD

/-- **Contrapositive in Erdős's form.** If `n ≥ 1`, `2|E(G)| ≤ 0.1933·n²`, and every set of `⌊n/2⌋`
vertices spans more than `n²/50` edges, then `G` contains a triangle. -/
theorem erdos128_sparse_triangle (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1933 / 10000 * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  by_contra hno
  have htf : G.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact hno ⟨a, b, c, hab, hbc, hac⟩
  obtain ⟨S, hS, hle⟩ := erdos128_sparse G hn htf hE
  exact absurd (hdense S hS) (not_lt.2 hle)

/-- The same contrapositive with the Mathlib notion: `G` is not `3`-clique-free. -/
theorem erdos128_sparse_not_cliqueFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1933 / 10000 * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ¬ G.CliqueFree 3 := fun htf => by
  obtain ⟨S, hS, hle⟩ := erdos128_sparse G hn htf hE
  exact absurd (hdense S hS) (not_lt.2 hle)

/-- **The same, with the size condition `2|V'| + 1 ≥ n`** (the form recorded in note 00 for the
formal-conjectures statement): every vertex set `V'` with `n ≤ 2|V'| + 1` spans more than
`n²/50` edges. This hypothesis is stronger than the `⌊n/2⌋`-set hypothesis, so the conclusion
follows directly. -/
theorem erdos128_sparse_triangle' (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1933 / 10000 * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, Fintype.card V ≤ 2 * S.card + 1 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c :=
  erdos128_sparse_triangle G hn hE fun S hS => hdense S (by omega)

end Main

end E128.L23
