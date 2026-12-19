import L41BasePack

/- A single division by the place value replaces the recursion through
   all lower coordinates. This works even for negative packed words. -/
namespace E128.L66Base
open E128.L41Base.Pack
noncomputable section
set_option maxHeartbeats 650000

theorem div_pair (w a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (w / a) / b = w / (a*b) := by
  let r := w % a + a*((w/a) % b)
  have hr : 0 ≤ r :=
    add_nonneg (Int.emod_nonneg _ ha.ne') (mul_nonneg ha.le (Int.emod_nonneg _ hb.ne'))
  have hs : r < a*b := by
    have h1 := Int.emod_lt_of_pos w ha
    have h2 := Int.emod_lt_of_pos (w/a) hb
    have ht : (w/a) % b ≤ b-1 := by omega
    have hu := mul_le_mul_of_nonneg_left ht ha.le
    dsimp [r]
    linarith only [h1,hu]
  have he : w = r + a*b*((w/a)/b) := by
    calc
      w = w%a + a*(w/a) := (Int.emod_add_mul_ediv w a).symm
      _ = w%a + a*((w/a)%b + b*((w/a)/b)) :=
        congrArg (fun z => w%a+a*z) (Int.emod_add_mul_ediv (w/a) b).symm
      _ = _ := by dsimp [r]; ring
  have hm : w % (a*b) = r := by
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hr hs]
  have hx := Int.emod_add_mul_ediv w (a*b)
  rw [hm] at hx
  exact mul_left_cancel₀ (mul_pos ha hb).ne' (add_left_cancel (he.symm.trans hx.symm))

theorem digit_jump (j : ℕ) (w : ℤ) : digit j w = (w / radix^j) % radix := by
  induction j generalizing w with
  | zero => simp [digit]
  | succ j ih =>
    have hr : 0 < radix := by norm_num [radix]
    rw [digit,ih,div_pair w radix (radix^j) hr (pow_pos hr j),pow_succ']

def jump (offset w : ℤ) (j : ℕ) := ((w+offset) / radix^j) % radix - half

theorem jump_eq (n : ℕ) (w : ℤ) (j : ℕ) : jump (pad n) w j = readRow n w j := by
  rw [jump,readRow,digit_jump]

theorem split_list {α : Type} {x y : List α} {n : ℕ}
    (ht : x.take n = y.take n) (hd : x.drop n = y.drop n) : x = y := by
  calc
    x = x.take n ++ x.drop n := (List.take_append_drop n x).symm
    _ = y.take n ++ y.drop n := by rw [ht,hd]
    _ = y := List.take_append_drop n y

#print axioms div_pair
#print axioms jump_eq
#print axioms split_list
end
end E128.L66Base
