import E128.Homomorphism
import E128.C5
import E128.Petersen

/-!
# Phase 3, P4: graphs that map to C5 or to the Petersen graph are safe

Combining P1 (`beta_le_beta_of_hom`) with P2 (`c5_lemma`) and P3 (`petersen_lemma`):
if `w ≥ 0`, `Σw = 1`, and `f` maps every edge of `G` between two vertices of positive weight to an
edge of `C5` (resp. of the Petersen graph), i.e. `G[supp w]` has a homomorphism to `C5`
(resp. Petersen), then `β(G, w, 1/2) ≤ 1/50` (note 60, Lemma 9 + Theorems C5/P, "Consequences").

The file also records the homomorphism `C5 → Petersen` (a 5-cycle `01, 23, 04, 12, 34` of the
Petersen graph), so that the C5 statements also follow from the Petersen ones
(`c5_lemma_via_petersen`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace E128

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **P4 (C5).** If `G[supp w]` maps homomorphically to `C5`, then `β(G, w, 1/2) ≤ 1/50`. -/
theorem safe_of_hom_C5 (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin 5) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hf : ∀ u v, 0 < w u → 0 < w v → G.Adj u v → C5.Adj (f u) (f v)) :
    beta G w (1 / 2) ≤ 1 / 50 :=
  (beta_le_beta_of_hom G C5 f hw hf _).trans
    (c5_lemma (push_nonneg f hw) (by rw [sum_push, hw1]))

/-- **P4 (Petersen).** If `G[supp w]` maps homomorphically to the Petersen graph, then
`β(G, w, 1/2) ≤ 1/50`. -/
theorem safe_of_hom_petersen (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin 10)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hf : ∀ u v, 0 < w u → 0 < w v → G.Adj u v → Petersen.Adj (f u) (f v)) :
    beta G w (1 / 2) ≤ 1 / 50 :=
  (beta_le_beta_of_hom G Petersen f hw hf _).trans
    (petersen_lemma (push_nonneg f hw) (by rw [sum_push, hw1]))

/-- **P4, Mathlib-homomorphism form.** A graph with a homomorphism to `C5` is safe: β ≤ 1/50 for
every weighting `w ≥ 0` with `Σw = 1`. -/
theorem safe_of_C5_hom {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G →g C5) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) : beta G w (1 / 2) ≤ 1 / 50 :=
  safe_of_hom_C5 G φ hw hw1 fun _ _ _ _ h => φ.map_rel h

/-- **P4, Mathlib-homomorphism form.** A graph with a homomorphism to the Petersen graph is safe. -/
theorem safe_of_petersen_hom {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G →g Petersen)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) : beta G w (1 / 2) ≤ 1 / 50 :=
  safe_of_hom_petersen G φ hw hw1 fun _ _ _ _ h => φ.map_rel h

/-- The 5-cycle `01 – 23 – 04 – 12 – 34 – 01` in the Petersen graph. -/
def c5ToPetersen : Fin 5 → Fin 10 := ![0, 7, 3, 4, 9]

theorem c5ToPetersen_hom : ∀ i j, C5.Adj i j → Petersen.Adj (c5ToPetersen i) (c5ToPetersen j) := by
  decide

/-- The C5 lemma again, now as a consequence of P1 and the Petersen lemma. -/
theorem c5_lemma_via_petersen {w : Fin 5 → ℝ} (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) :
    beta C5 w (1 / 2) ≤ 1 / 50 :=
  safe_of_hom_petersen C5 c5ToPetersen hw hw1 fun i j _ _ h => c5ToPetersen_hom i j h

end E128

#print axioms E128.safe_of_hom_C5
#print axioms E128.safe_of_hom_petersen
#print axioms E128.safe_of_C5_hom
#print axioms E128.safe_of_petersen_hom
#print axioms E128.c5_lemma_via_petersen
