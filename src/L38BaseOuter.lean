import L30Split

/- Generic algebra for the six-root compression used in L38BaseSix.py. -/
namespace E128.L38Outer
open Finset
set_option maxHeartbeats 900000

theorem affine_edge (u v e s d a b g : ℚ) :
    (u+v-2*u*v)*e + s*(d-e)*(u+v) - 2*(a+b*(u+v-1)+g*(2*u-1)*(2*v-1)) =
    -2*(a-b+g) + (s*d-2*b+4*g)*(u+v) - 8*g*u*v + e*((1-s)*(u+v)-2*u*v) := by
  ring

def code (B : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + B * code B n (fun i => f (i+1))

theorem code_add (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    code B n (fun i => f i + g i) = code B n f + code B n g := by
  induction n generalizing f g with
  | zero => simp [code]
  | succ n ih =>
    simp only [code]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem code_inj {B : ℤ} (hb : 0 < B) (n : ℕ) (f g : ℕ → ℤ)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < B) (hg : ∀ i < n, 0 ≤ g i ∧ g i < B)
    (he : code B n f = code B n g) : ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [code,code] at he
    have e := congrArg (fun z : ℤ => z % B) he
    have f0 := hf 0 (Nat.zero_lt_succ n)
    have g0 := hg 0 (Nat.zero_lt_succ n)
    simp only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt f0.1 f0.2,
      Int.emod_eq_of_lt g0.1 g0.2] at e
    rw [e] at he
    have h := mul_left_cancel₀ hb.ne' (add_left_cancel he)
    intro i hi
    cases i with
    | zero => exact e
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1))
        (fun j hj => hf (j+1) (by omega)) (fun j hj => hg (j+1) (by omega))
        h i (by omega)

variable {α β : Type*} [Fintype α]

theorem packed_sum (B : ℤ) (n : ℕ) (t : α → ℤ) (v : α → ℕ → ℤ) :
    code B n (fun i => ∑ j, t j * v j i) = ∑ j, t j * code B n (v j) := by
  induction n generalizing v with
  | zero => simp [code]
  | succ n ih =>
    simp only [code]
    rw [ih (fun j i => v j (i+1)),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

theorem row_certificate {B : ℤ} (hb : 0 < B) (n : ℕ) (t : α → ℤ) (v : α → ℕ → ℤ)
    (a : ℕ) (H : ℤ) (w : ℕ → ℤ)
    (hv : ∀ i < n, 0 ≤ (∑ j, t j * v j a * v j i) + H ∧ (∑ j, t j * v j a * v j i) + H < B)
    (hw : ∀ i < n, 0 ≤ w i + H ∧ w i + H < B)
    (he : (∑ j, t j * v j a * code B n (v j)) = code B n w) :
    ∀ i < n, (∑ j, t j * v j a * v j i) = w i := by
  have hc : code B n (fun i => (∑ j, t j * v j a * v j i) + H) =
      code B n (fun i => w i + H) := by
    rw [code_add B n (fun i => ∑ j, t j * v j a * v j i) (fun _ => H),
      code_add B n w (fun _ => H),packed_sum B n (fun j => t j * v j a) v,he]
  intro i hi
  exact add_right_cancel (code_inj hb n _ _ hv hw hc i hi)

theorem weighted_image [DecidableEq β] (p : α → β) (F : β → ℤ) (r : ℕ)
    (h : ∀ y ∈ univ.image p, (univ.filter fun x => p x = y).card = r) :
    ∑ x, F (p x) = (r : ℤ) * ∑ y ∈ univ.image p, F y := by
  calc
    _ = ∑ x, ∑ y ∈ univ.image p, if p x = y then F y else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have hx : p x ∈ univ.image p := mem_image_of_mem p (mem_univ x)
      simp [hx]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_filter,sum_const,h y hy,nsmul_eq_mul]

#print axioms affine_edge
#print axioms code_inj
#print axioms row_certificate
#print axioms weighted_image
end E128.L38Outer
