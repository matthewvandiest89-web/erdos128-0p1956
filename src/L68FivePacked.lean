import L68FiveRows
import L46OddEnd

/- Route each admissible completion once. A single packed integer
   stores the exact scores and the masses at all 1897 indices. -/
namespace E128.L68Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five E128.L55Five
open E128.L46Odd (domain5 term5 dest slot9 Packed5 packed5_eq)
open E128.L38Final (fiveSum mass exact_mass)
open E128.L38Top (row_mem)
open Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def route (B : ℤ) (t : Sig) :=
  ∑ b : Missing, if Good t b then B ^ (slot9 (dest (t,b))) else 0

def deposit (z : Sig → ℤ) (t : Sig) := (weight t : ℤ) * z t

attribute [local irreducible] owner bits weight R9 table compact reps sourceKeys
  score together weighted slot9 E128.L33Top.autCount fiveSum mass dest

theorem packed_sum (R : Finset Sig) (z : Sig → ℤ) (B : ℤ) :
    (∑ p ∈ domain5 R, term5 z p * B^(slot9 (dest p))) =
      ∑ t ∈ R, deposit z t * route B t := by
  rw [domain5,sum_filter,sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [route,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hg : Good t b <;> simp only [hg,ite_true,ite_false,mul_zero,term5,deposit]

theorem packed_norm (R : Finset Sig) (z : Sig → ℤ) :
    (∑ p ∈ domain5 R, |term5 z p|) ≤ 16 * ∑ t ∈ R, |deposit z t| := by
  rw [domain5,sum_filter,sum_product,mul_sum]
  refine sum_le_sum fun t _ => ?_
  calc
    _ ≤ ∑ _b : Missing, |deposit z t| := by
      refine sum_le_sum fun b _ => ?_
      by_cases hg : Good t b
      · rw [if_pos hg] <;> exact le_rfl
      · rw [if_neg hg]
        exact abs_nonneg _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show (univ : Finset Missing).card = 16 by decide]
      norm_num

structure Record (R : Finset Sig) (z : Sig → ℤ) (w : ℕ → ℤ) (B M : ℤ) : Prop where
  positive : 0 < B
  room : M+M ≤ B
  total : 16 * (∑ t ∈ R, |deposit z t|) < M
  bounds : ∀ i < 1897, 0 ≤ w i + M ∧ w i + M < B
  identity : (∑ t ∈ R, deposit z t * route B t) = E128.L38Outer.code B 1897 w

variable {R : Finset Sig} {z : Sig → ℤ} {w : ℕ → ℤ} {B M : ℤ}

theorem Record.packed (c : Record R z w B M) : Packed5 R z w B M :=
  ⟨c.positive,c.room,lt_of_le_of_lt (packed_norm R z) c.total,
    c.bounds,(packed_sum R z B).trans c.identity⟩

variable {D : ℕ → Layout} {v : Matrices}
attribute [local irreducible] route deposit domain5 term5

theorem mass_recovered (h : Checked D) (c : Record (compact D) (together D v) w B M)
    (r : ℕ) (hr : r ∈ R9) :
    w (slot9 r) % 524288 = mass r := by
  rw [← packed5_eq c.packed r hr]
  exact (read_row h v hr).1

theorem shared_mass (h : Checked D) (c : Record (compact D) (together D v) w B M)
    (r : ℕ) (hr : r ∈ R9) :
    (E128.L33Top.autCount r : ℤ) * (w (slot9 r) % 524288) = 362880 := by
  rw [mass_recovered h c r hr]
  exact exact_mass r hr

theorem hf_packed (h : Checked D) (hv : Certified v)
    (c : Record (compact D) (together D v) w B M)
    (ok : ∀ x ∈ table, passes x.c (w (slot9 x.mask))) :
    ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask := by
  refine hf h hv ?_
  intro x hx
  rw [packed5_eq c.packed x.mask (row_mem hx)]
  exact ok x hx

#print axioms packed_sum
#print axioms packed_norm
#print axioms Record.packed
#print axioms mass_recovered
#print axioms shared_mass
#print axioms hf_packed
end
end E128.L68Five
