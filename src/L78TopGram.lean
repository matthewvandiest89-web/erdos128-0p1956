import L46OddCompact

/- Quantize each signed Gram coordinate by two integer square tests.
   P is the original scale divided by the new scale. -/
namespace E128.L78Top
open E128.L38Base (IntFamily dotZ)
noncomputable section
set_option maxHeartbeats 650000

def divisor : ℤ := 25*10^100
def scale : ℕ := 10^20
theorem pos : 0 < divisor := by decide +kernel
theorem scales : divisor*(scale : ℤ) = E128.L38Top.H7 := by decide +kernel

structure Near (P f x a : ℤ) : Prop where
  sign : 0 ≤ x*a
  lower : P*a^2 ≤ f*x^2
  upper : f*x^2 ≤ P*(|a|+1)^2

private theorem from_sq {a b : ℤ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt) (show 0 < a + b by omega)
  nlinarith only [h,hp]

theorem gram_term {P f x y a b : ℤ} (hP : 0 ≤ P) (hf : 0 ≤ f)
    (hx : Near P f x a) (hy : Near P f y b) :
    P * (-2 * (a*b + (|a|+|b|+1))) ≤ -2 * (f * (x*y)) := by
  have he : f * (x*y) ≤ P * (a*b + (|a|+|b|+1)) := by
    by_cases h : 0 ≤ a*b
    · have hmul := mul_le_mul hx.upper hy.upper
        (mul_nonneg hf (sq_nonneg _)) (mul_nonneg hP (sq_nonneg _))
      have heq : a*b + (|a|+|b|+1) = (|a|+1)*(|b|+1) := by
        have hprod : |a| * |b| = a*b := (abs_mul a b).symm.trans (abs_of_nonneg h)
        rw [add_mul,mul_add,hprod]
        ring
      rw [heq]
      refine from_sq (by positivity) ?_
      calc
        _ = f*x^2*(f*y^2) := by ring
        _ ≤ _ := hmul
        _ = _ := by ring
    · have hs : x*y ≤ 0 := by
        by_contra! hp
        have hh : 0 ≤ x*y*(a*b) := by
          rw [show x*y*(a*b) = x*a*(y*b) by ring]
          exact mul_nonneg hx.sign hy.sign
        exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hp (lt_of_not_ge h))
      have hmul := mul_le_mul hx.lower hy.lower
        (mul_nonneg hP (sq_nonneg _)) (mul_nonneg hf (sq_nonneg _))
      have hsmall : -(P*(a*b)) ≤ -(f*(x*y)) := by
        apply from_sq (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hf hs))
        calc
          _ = P*a^2*(P*b^2) := by ring
          _ ≤ _ := hmul
          _ = _ := by ring
      exact (neg_le_neg_iff.mp hsmall).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hP)
  ring_nf at he ⊢
  linarith only [he]

abbrev Vector := (ℤ × List ℤ) × List ℤ

def atPoint (q : Vector) (i : ℕ) : Prop :=
  0 ≤ q.1.1 ∧ Near divisor q.1.1 (q.1.2.getD i 0) (q.2.getD i 0)

def smallDot (l : List Vector) (i j : ℕ) :=
  (l.map fun q => (q.2.getD i 0)*(q.2.getD j 0)).sum
def columnMass (l : List Vector) (i : ℕ) :=
  (l.map fun q => |q.2.getD i 0|).sum
def lowerGram (l : List Vector) (i j : ℕ) :=
  -2 * (smallDot l i j + (columnMass l i + columnMass l j + (l.length : ℤ)))

theorem gram_lower {l : List Vector} {i j : ℕ}
    (hi : ∀ q ∈ l, atPoint q i) (hj : ∀ q ∈ l, atPoint q j) :
    divisor * lowerGram l i j ≤ -2 * dotZ (l.map Prod.fst) i j := by
  induction l with
  | nil => simp [lowerGram,columnMass,smallDot,dotZ]
  | cons q l ih =>
    have step := gram_term pos.le (hi q (by simp)).1 (hi q (by simp)).2 (hj q (by simp)).2
    have tail := ih (fun v h => hi v (List.mem_cons_of_mem _ h))
      (fun v h => hj v (List.mem_cons_of_mem _ h))
    simp only [lowerGram,columnMass,smallDot,dotZ,List.map_cons,List.sum_cons,
      List.length_cons,Nat.cast_succ] at tail ⊢
    ring_nf at step tail ⊢
    linarith only [step,tail]

#print axioms gram_term
#print axioms gram_lower
end
end E128.L78Top
