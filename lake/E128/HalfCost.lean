import Mathlib

/-!
# Weighted halves and their edge cost (Erdős #128, Lean phase 1)

Setting: a finite simple graph `G` on a vertex type `V`, real vertex weights `w`, and a mass `s`.

* `adj G u v`     : the 0/1 adjacency indicator `[u ~ v]` (as a real number);
* `bil G x y`     : the bilinear form `Σ_u Σ_v [u ~ v] x_u y_v`;
* `cost G y`      : the edge cost `e(y) = Σ_{uv ∈ E} y_u y_v = (1/2) Σ_u Σ_v [u ~ v] y_u y_v`
                    (see `cost_eq_half_sum`);
* `Feasible w s y`: `0 ≤ y ≤ w` coordinatewise and `Σ_v y_v = s` (a feasible half when `s = Σw/2`);
* `beta G w s`    : `β(G,w,s) = inf { e(y) : y feasible }`.

The file also proves the general algebra used later (bilinearity, symmetry,
`e(x + t d) = e(x) + t B(x,d) + t² e(d)`), and that a minimiser exists when `0 ≤ s ≤ Σw`
(the feasible set is a nonempty compact set and `e` is continuous).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

variable {V : Type*} [Fintype V] [DecidableEq V]

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency indicator `[u ~ v] ∈ {0,1}`. -/
noncomputable def adj (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The bilinear form `B(x,y) = Σ_u Σ_v [u ~ v] x_u y_v`. -/
noncomputable def bil (x y : V → ℝ) : ℝ := ∑ u, ∑ v, adj G u v * x u * y v

/-- The edge cost `e(y) = Σ_{uv ∈ E} y_u y_v = B(y,y)/2`. -/
noncomputable def cost (y : V → ℝ) : ℝ := bil G y y / 2

end Defs

/-- `y` is a feasible half of mass `s` for the weights `w`: `0 ≤ y ≤ w` and `Σ y = s`. -/
structure Feasible (w : V → ℝ) (s : ℝ) (y : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ y v
  le_w : ∀ v, y v ≤ w v
  sum_eq : ∑ v, y v = s

/-- The set of feasible halves. -/
def feasSet (w : V → ℝ) (s : ℝ) : Set (V → ℝ) := {y | Feasible w s y}

/-- `β(G,w,s)`: the infimum of the edge cost over feasible halves. -/
noncomputable def beta (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (s : ℝ) : ℝ :=
  sInf (cost G '' feasSet w s)

/-- `w|_T`: the weights restricted to `T` (zero outside `T`). -/
noncomputable def restrictW (w : V → ℝ) (T : Finset V) : V → ℝ := fun v => if v ∈ T then w v else 0

/-- The direction `e_a - e_b`. -/
noncomputable def dvec (a b : V) : V → ℝ := fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)

/-- The fractional coordinates of `y`: those `v` with `0 < y_v < w_v`. -/
noncomputable def fracSet (w y : V → ℝ) : Finset V := univ.filter fun v => 0 < y v ∧ y v < w v

section Algebra

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem adj_comm (u v : V) : adj G u v = adj G v u := by
  simp only [adj, G.adj_comm]

@[simp] theorem adj_self (u : V) : adj G u u = 0 := by simp [adj]

theorem adj_nonneg (u v : V) : 0 ≤ adj G u v := by
  unfold adj; split_ifs <;> norm_num

/-- The cost in the "convenient form" `(1/2) Σ_u Σ_v [G.Adj u v] y_u y_v`. -/
theorem cost_eq_half_sum (y : V → ℝ) :
    cost G y = (1 / 2) * ∑ u, ∑ v, if G.Adj u v then y u * y v else 0 := by
  simp only [cost, bil, adj, ite_mul, one_mul, zero_mul]; ring

theorem bil_comm (x y : V → ℝ) : bil G x y = bil G y x := by
  unfold bil
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [adj_comm G u v]; ring

theorem bil_add_left (x x' y : V → ℝ) : bil G (x + x') y = bil G x y + bil G x' y := by
  simp only [bil, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem bil_add_right (x y y' : V → ℝ) : bil G x (y + y') = bil G x y + bil G x y' := by
  simp only [bil, Pi.add_apply, mul_add, sum_add_distrib]

theorem bil_smul_left (c : ℝ) (x y : V → ℝ) : bil G (c • x) y = c * bil G x y := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

theorem bil_smul_right (c : ℝ) (x y : V → ℝ) : bil G x (c • y) = c * bil G x y := by
  rw [bil_comm, bil_smul_left, bil_comm]

theorem cost_add (x y : V → ℝ) : cost G (x + y) = cost G x + bil G x y + cost G y := by
  simp only [cost, bil_add_left, bil_add_right, bil_comm G y x]; ring

theorem cost_smul (c : ℝ) (x : V → ℝ) : cost G (c • x) = c ^ 2 * cost G x := by
  simp only [cost, bil_smul_left, bil_smul_right]; ring

/-- `e(x + t d) = e(x) + t B(x,d) + t² e(d)`. -/
theorem cost_add_smul (x d : V → ℝ) (t : ℝ) :
    cost G (x + t • d) = cost G x + t * bil G x d + t ^ 2 * cost G d := by
  rw [cost_add, cost_smul, bil_smul_right]

theorem bil_nonneg {x y : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) : 0 ≤ bil G x y :=
  sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (adj_nonneg G u v) (hx u)) (hy v)

theorem cost_nonneg {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) : 0 ≤ cost G y :=
  div_nonneg (bil_nonneg G hy hy) zero_le_two

/-- `B(x,y) = Σ_u x_u · y(N(u))`. -/
theorem bil_eq_sum_nbr (x y : V → ℝ) :
    bil G x y = ∑ u, x u * ∑ v ∈ G.neighborFinset u, y v := by
  unfold bil
  refine sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.neighborFinset_eq_filter, sum_filter, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold adj; split_ifs <;> ring

/-- Vectors supported on an independent set have `B(x,y) = 0`. -/
theorem bil_eq_zero_of_indep (T : Finset V) (hT : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) {x y : V → ℝ}
    (hx : ∀ v, v ∉ T → x v = 0) (hy : ∀ v, v ∉ T → y v = 0) : bil G x y = 0 := by
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  by_cases hu : u ∈ T
  · by_cases hv : v ∈ T
    · simp [adj, hT u hu v hv]
    · simp [hy v hv]
  · simp [hx u hu]

theorem sum_restrictW (w : V → ℝ) (T s : Finset V) :
    ∑ v ∈ s, restrictW w T v = ∑ v ∈ s ∩ T, w v := by
  simp only [restrictW]; rw [sum_ite_mem]

theorem sum_restrictW_mul (w f : V → ℝ) (T : Finset V) :
    ∑ u, restrictW w T u * f u = ∑ u ∈ T, w u * f u := by
  simp only [restrictW, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

theorem dvec_left {a b : V} (h : a ≠ b) : dvec a b a = 1 := by simp [dvec, h]

theorem dvec_right {a b : V} (h : a ≠ b) : dvec a b b = -1 := by simp [dvec, h.symm]

theorem dvec_other {a b x : V} (ha : x ≠ a) (hb : x ≠ b) : dvec a b x = 0 := by
  simp [dvec, ha, hb]

theorem sum_dvec (a b : V) : ∑ x, dvec a b x = 0 := by simp [dvec, sum_sub_distrib]

theorem abs_dvec_le (a b x : V) : |dvec a b x| ≤ 1 := by
  unfold dvec; split_ifs <;> norm_num

theorem bil_dvec_right (x : V → ℝ) (a b : V) :
    bil G x (dvec a b) = ∑ u, adj G u a * x u - ∑ u, adj G u b * x u := by
  simp [bil, dvec, mul_sub, sum_sub_distrib]

/-- `e(e_a - e_b) = -[a ~ b]`. -/
theorem cost_dvec (a b : V) : cost G (dvec a b) = -adj G a b := by
  have h1 : ∑ u, adj G u a * dvec a b u = -adj G b a := by
    simp [dvec, mul_sub, sum_sub_distrib]
  have h2 : ∑ u, adj G u b * dvec a b u = adj G a b := by
    simp [dvec, mul_sub, sum_sub_distrib]
  rw [cost, bil_dvec_right, h1, h2, adj_comm G b a]; ring

/-- Moving mass `t` from `b` to `a`: `e(y + t(e_a - e_b)) = e(y) + t L - t² [a ~ b]`. -/
theorem cost_move (y : V → ℝ) (a b : V) (t : ℝ) :
    cost G (y + t • dvec a b) = cost G y + t * bil G y (dvec a b) - t ^ 2 * adj G a b := by
  rw [cost_add_smul, cost_dvec]; ring

theorem continuous_cost : Continuous (cost G) := by
  show Continuous fun y : V → ℝ => (∑ u, ∑ v, adj G u v * y u * y v) / 2
  exact (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    (continuous_const.mul (continuous_apply u)).mul (continuous_apply v)).div_const 2

end Algebra

section Feasibility

theorem feasible_move {w : V → ℝ} {s : ℝ} {y : V → ℝ} (hy : Feasible w s y) {a b : V}
    (hab : a ≠ b) {t : ℝ} (ha0 : 0 ≤ y a + t) (haw : y a + t ≤ w a) (hb0 : 0 ≤ y b - t)
    (hbw : y b - t ≤ w b) : Feasible w s (y + t • dvec a b) where
  nonneg x := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxa : x = a
    · subst hxa; rw [dvec_left hab]; linarith
    by_cases hxb : x = b
    · subst hxb; rw [dvec_right hab]; linarith
    rw [dvec_other hxa hxb]; linarith [hy.nonneg x]
  le_w x := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxa : x = a
    · subst hxa; rw [dvec_left hab]; linarith
    by_cases hxb : x = b
    · subst hxb; rw [dvec_right hab]; linarith
    rw [dvec_other hxa hxb]; linarith [hy.le_w x]
  sum_eq := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_dvec,
      mul_zero, add_zero, hy.sum_eq]

theorem feasSet_eq (w : V → ℝ) (s : ℝ) :
    feasSet w s = (Set.univ.pi fun v => Set.Icc 0 (w v)) ∩ {y | ∑ v, y v = s} := by
  ext y
  constructor
  · intro h
    exact ⟨fun v _ => ⟨h.nonneg v, h.le_w v⟩, h.sum_eq⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun v => (h1 v (Set.mem_univ v)).1, fun v => (h1 v (Set.mem_univ v)).2, h2⟩

theorem isCompact_feasSet (w : V → ℝ) (s : ℝ) : IsCompact (feasSet w s) := by
  rw [feasSet_eq]
  exact (isCompact_univ_pi fun v => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const)

/-- A feasible half exists when `w ≥ 0` and `0 ≤ s ≤ Σw`. -/
theorem feasSet_nonempty {w : V → ℝ} {s : ℝ} (hw : ∀ v, 0 ≤ w v) (hs0 : 0 ≤ s)
    (hsw : s ≤ ∑ v, w v) : (feasSet w s).Nonempty := by
  have hW : (0 : ℝ) ≤ ∑ v, w v := sum_nonneg fun v _ => hw v
  rcases hW.eq_or_lt with h | h
  · refine ⟨0, fun v => le_refl 0, fun v => hw v, ?_⟩
    simp only [Pi.zero_apply, sum_const_zero]; linarith
  · refine ⟨fun v => s / (∑ u, w u) * w v, fun v => mul_nonneg (div_nonneg hs0 h.le) (hw v),
      fun v => mul_le_of_le_one_left (hw v) ((div_le_one h).2 hsw), ?_⟩
    rw [← mul_sum]; field_simp

end Feasibility

section Beta

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bddBelow_cost (w : V → ℝ) (s : ℝ) : BddBelow (cost G '' feasSet w s) :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact cost_nonneg G hy.nonneg⟩

theorem beta_le_cost {w : V → ℝ} {s : ℝ} {y : V → ℝ} (hy : Feasible w s y) :
    beta G w s ≤ cost G y :=
  csInf_le (bddBelow_cost G w s) ⟨y, hy, rfl⟩

theorem beta_eq_of_isMinOn {w : V → ℝ} {s : ℝ} {y : V → ℝ} (hy : y ∈ feasSet w s)
    (hmin : IsMinOn (cost G) (feasSet w s) y) : beta G w s = cost G y :=
  le_antisymm (beta_le_cost G hy)
    (le_csInf ⟨_, y, hy, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact isMinOn_iff.1 hmin x hx))

/-- Existence of a global minimiser of the edge cost over feasible halves. -/
theorem exists_isMinOn {w : V → ℝ} {s : ℝ} (hw : ∀ v, 0 ≤ w v) (hs0 : 0 ≤ s)
    (hsw : s ≤ ∑ v, w v) : ∃ y ∈ feasSet w s, IsMinOn (cost G) (feasSet w s) y :=
  (isCompact_feasSet w s).exists_isMinOn (feasSet_nonempty hw hs0 hsw)
    (continuous_cost G).continuousOn

end Beta

end E128

#print axioms E128.cost_eq_half_sum
#print axioms E128.cost_move
#print axioms E128.exists_isMinOn
#print axioms E128.beta_eq_of_isMinOn
