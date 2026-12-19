import E128.L29Fam
import E128.L29Chk
import E128.L29Cov9
import E128.L27Bridge

/-!
# Phase 29 (note 216L): `D ≤ 0.1956` reduced to a finite orbit check

`Fq` is the certificate polynomial of note 220b on nine-label masks (`L29Fam.FqOf` with the squares
and the density multiplier of `L29SqData`). This file proves

* `exp_Fq_nonpos`: in a counterexample (`β > 1/50`, `D ≤ 0.1956`) its expectation is `≤ 0`;
* `exp_Fq_pos`: if its orbit sum `symF 9 Fq r` is positive on each of the 1897 representatives `R9`
  (which cover all labelled triangle-free graphs on nine labels, `cov9`), its expectation is `> 0`;
* `gb_01956_of_orbits`: hence the orbit check implies `GeneralBound (1956/10000)`, the statement of
  `general_bound_01933` with `1956/10000` (bridge `L27Bridge`).

The orbit check itself (`OrbitCheck`) is a closed statement about 1897 explicit masks; its kernel
evaluation is the remaining part (note 216L §5).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000

universe u

namespace E128.L29

noncomputable section

open E128.Seven (TmC)
open E128.Eight (permN genD TmC_mem_genD)
open E128.L27 (muR muR_nonneg)
open E128.L28 (symF symF_perm exp_sym sum_muR)

-- large data: never unfold during elaboration
attribute [local irreducible] R9 E128.Eight.genD sq220b E128.L27.rows220b E128.L27.blk220b E128.L27.prods
  E128.L28.symF

/-- The certificate polynomial of note 220b on nine-label masks. -/
@[irreducible] def Fq (m : ℕ) : ℚ := FqOf sq220b tt220b m

/-- Its real version (the statistic whose expectation is bounded). -/
@[irreducible] noncomputable def Fr (m : ℕ) : ℝ := (Fq m : ℝ)

/-- **The orbit check**: the orbit sum of the certificate polynomial is positive on every
nine-label representative. -/
def OrbitCheck : Prop := ∀ r ∈ R9, 0 < symF 9 Fr r

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
  (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)

include hw hw1 htf in
/-- Upper side: in a counterexample the expectation of `Fq` is `≤ 0`. -/
theorem exp_Fq_nonpos (hβ : 1 / 50 < beta G w (1 / 2)) (hD : avgDeg G w ≤ 1956 / 10000) :
    ∑ x : Fin 9 → V, muR w x * Fr (TmC G 9 x) ≤ 0 := by
  have h := exp_FqOf_nonpos G hw hw1 hβ htf hD blkOK_true prodOK_true sq220b_ok' tt220b_nonneg
  unfold Fr Fq
  exact h

include hw hw1 htf in
/-- Lower side: the orbit check makes the expectation of `Fq` positive. -/
theorem exp_Fq_pos (hO : OrbitCheck) : 0 < ∑ x : Fin 9 → V, muR w x * Fr (TmC G 9 x) := by
  rw [exp_sym G w 9 Fr]
  have hpos : ∀ x : Fin 9 → V, 0 < (Nat.factorial 9 : ℝ)⁻¹ * symF 9 Fr (TmC G 9 x) := by
    intro x
    obtain ⟨r, hr, τ, hτ, he⟩ := cov9 _ (TmC_mem_genD G htf 9 x)
    rw [← he, symF_perm Fr r hτ]
    exact mul_pos (inv_pos.2 (by exact_mod_cast Nat.factorial_pos 9)) (hO r hr)
  have hex : ∃ x : Fin 9 → V, 0 < muR w x := by
    by_contra hne
    push_neg at hne
    have h0 : ∑ x : Fin 9 → V, muR w x = 0 :=
      sum_eq_zero fun x _ => le_antisymm (hne x) (muR_nonneg hw x)
    rw [sum_muR hw1] at h0
    exact one_ne_zero h0
  obtain ⟨x0, hx0⟩ := hex
  exact sum_pos' (fun x _ => mul_nonneg (muR_nonneg hw x) (hpos x).le)
    ⟨x0, mem_univ _, mul_pos hx0 (hpos x0)⟩

end Main

/-- **`D ≤ 0.1956` from the orbit check.** The orbit check implies the general bound at
`d = 1956/10000` (same statement as `general_bound_01933`). -/
theorem gb_01956_of_orbits (hO : OrbitCheck) : E128.L27B.GeneralBound.{u} (1956 / 10000) := by
  intro V _ _ G _ htf w hw hw1 hD
  by_contra hβ
  push_neg at hβ
  have h1 := exp_Fq_nonpos G hw hw1 htf hβ hD
  have h2 := exp_Fq_pos G hw hw1 htf hO
  linarith

/-- The orbit sum of the certificate polynomial in exact arithmetic. -/
def orbitQ (r : ℕ) : ℚ := ∑ σ : Equiv.Perm (Fin 9), Fq (permN 9 r σ)

theorem symF_Fr (r : ℕ) : symF 9 Fr r = (orbitQ r : ℝ) := by
  unfold symF orbitQ Fr
  push_cast
  rfl

/-- The orbit check is the rational statement `0 < orbitQ r` on the 1897 representatives. -/
theorem orbitCheck_iff : OrbitCheck ↔ ∀ r ∈ R9, 0 < orbitQ r := by
  unfold OrbitCheck
  simp only [symF_Fr, Rat.cast_pos]

/-! ## The four literal forms at `d = 0.1956`, conditional on the orbit check -/

section Forms

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem erdos128_sparse_01956_of_orbits (hO : OrbitCheck) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) (htf : G.CliqueFree 3)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1956 / 10000 * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 :=
  E128.L27B.erdos128_sparse_of (gb_01956_of_orbits.{u} hO) G hn htf hE

theorem erdos128_sparse_triangle_01956_of_orbits (hO : OrbitCheck) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1956 / 10000 * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c :=
  E128.L27B.erdos128_sparse_triangle_of (gb_01956_of_orbits.{u} hO) G hn hE hdense

theorem erdos128_sparse_not_cliqueFree_01956_of_orbits (hO : OrbitCheck) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hE : 2 * (G.edgeFinset.card : ℝ) ≤ 1956 / 10000 * (Fintype.card V : ℝ) ^ 2)
    (hdense : ∀ S : Finset V, S.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 50 < ((G.edgeFinset.filter (fun e => e ∈ S.sym2)).card : ℝ)) :
    ¬ G.CliqueFree 3 :=
  E128.L27B.erdos128_sparse_not_cliqueFree_of (gb_01956_of_orbits.{u} hO) G hn hE hdense

theorem erdos128_sparse_nat_01956_of_orbits (hO : OrbitCheck) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) (htf : G.CliqueFree 3)
    (hE : 10000 * (2 * G.edgeFinset.card) ≤ 1956 * (Fintype.card V) ^ 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card ≤ (Fintype.card V) ^ 2 :=
  E128.L27B.erdos128_sparse_nat_of (a := 1956) (b := 10000) (by norm_num)
    (by
      intro V' _ _ G' _ htf' w hw hw1 hD
      exact gb_01956_of_orbits hO G' htf' hw hw1 (by simpa using hD)) G hn htf hE

/-- `0.1933` from the orbit check (monotonicity; `gb_01933` itself is unconditional). -/
theorem gb_01933_of_orbits (hO : OrbitCheck) : E128.L27B.GeneralBound.{u} (1933 / 10000) :=
  E128.L27B.GeneralBound.mono (by norm_num) (gb_01956_of_orbits hO)

end Forms

end

end E128.L29
