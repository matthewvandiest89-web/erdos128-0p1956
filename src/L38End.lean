import L38TopEnd
import L38FiveCover
import L38FiveMass
import L38TopFeePool
import L38Fee
import L38BaseJoin

/-! No nine-vertex automorphism orders or histogram assertions in the hypotheses. -/
namespace E128.L38Final
open E128.L29 E128.L30 E128.L33 E128.L38Base E128.L38Join E128.L38Five Finset
open E128.L33Top (autCount)
open E128.L38Top (row_mem r9_valid)
universe u
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def mass (r : ℕ) := feeMass r

attribute [local irreducible] table R9 E128.Eight.permN E128.L35.free9 autCount
  E128.L27B.GeneralBound E128.L33Five.val E128.L33Top.value mass byRow weighted
  E128.L38Top.weighted E128.L38Top.filed FiveBound TopBound BaseBound

theorem exact_mass (r : ℕ) (hr : r ∈ R9) :
    (autCount r : ℤ) * mass r = 362880 := by
  obtain ⟨ht,hn⟩ := r9_valid hr
  rw [mass]
  exact normalized_fee hr ht hn (fee_total ht)

theorem five_column (lo : E128.L33Five.Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ r ∈ R9, ∀ s ∈ byRow r, (lo s : ℚ) ≤ (den : ℚ) * E128.L33Five.val s)
    (hb : ∀ x ∈ table, x.c * mass x.mask * (den : ℤ) ≤
      25000000 * weighted x.mask (byRow x.mask) lo) :
    ∀ x ∈ table, FiveBound x :=
  fun x hx => fromFive (massCert routed x (row_mem hx) (r9_valid (row_mem hx)).1
    (r9_valid (row_mem hx)).2 (mass x.mask) (exact_mass _ (row_mem hx))
    lo den hp (hl _ (row_mem hx)) (hb x hx))

theorem numerical (top : E128.L33Top.Sig → ℤ) (five : E128.L33Five.Sig → ℤ)
    (dt df : ℕ) (pt : 0 < dt) (pf : 0 < df)
    (ltop : ∀ s ∈ E128.L36Top.pool, (top s : ℚ) ≤ (dt : ℚ) * E128.L33Top.value s)
    (lfive : ∀ r ∈ R9, ∀ s ∈ byRow r, (five s : ℚ) ≤ (df : ℚ) * E128.L33Five.val s)
    (st : ∀ x ∈ table, x.a ≠ 0 → x.a * mass x.mask * (dt : ℤ) ≤
      50000000 * E128.L38Top.weighted (E128.L38Top.filed x.mask) top)
    (sf : ∀ x ∈ table, x.c * mass x.mask * (df : ℤ) ≤
      25000000 * weighted x.mask (byRow x.mask) five)
    (h2 : Need table2 twoTerm) (h4 : Need table4 fourTerm) (h6 : Need table6 sixTerm) :
    E128.L27B.GeneralBound.{u} (1956/10000) :=
  gb_01956_of_table (E128.L38Top.top_column mass top dt pt exact_mass ltop st)
    (base_of_bounds8 (bounds_of_three h2 h4 h6)) (five_column five df pf lfive sf)

#print axioms exact_mass
#print axioms five_column
#print axioms numerical
#check numerical
end
end E128.L38Final
