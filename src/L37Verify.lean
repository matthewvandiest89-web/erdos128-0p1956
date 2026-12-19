import L37Packed
import L37Vertex

/-! A short exact certificate for the automorphism order of one nine-mask.
    Every possible image other than the original vertex must be witnessed.
    The identity witnesses the original image, including the last step. -/
namespace E128.L37
open E128.L35 Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

structure AutoRow where
  mask : ℕ
  code : ℕ
  answer : ℕ
  moves : List ℕ

def factor (r : ℕ) (p : Fin 9 → Fin 9) (i : Fin 9) : ℕ :=
  sum9 fun v => if allowed r p i v then 1 else 0

def product9 (f : Fin 9 → ℕ) : ℕ :=
  f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8

theorem product9_eq (f : Fin 9 → ℕ) : product9 f = ∏ i, f i := by
  simp [product9,Fin.prod_univ_succ,Nat.mul_assoc] <;> rfl

theorem factor_eq (r : ℕ) (p : Fin 9 → Fin 9) (i : Fin 9) :
    factor r p i = (options r p i).card := by
  unfold factor options
  rw [sum9_eq,← sum_filter]
  simp

/-- First compare the one required image so that irrelevant witnesses
    do not need a full permutation check. -/
def matchesMove (r : ℕ) (p : Fin 9 → Fin 9) (i v : Fin 9) (w : ℕ) : Bool :=
  (unpack9 w (p i) == v) && moveOK r p i v w

def verifyRow (x : AutoRow) : Bool :=
  let p := unpack9 x.code
  (orderOK x.code && (permN 9 x.mask (fun i => i) == x.mask)) &&
  (decide (∀ i v : Fin 9, allowed x.mask p i v → v ≠ p i →
       x.moves.any (matchesMove x.mask p i v) = true) &&
    (product9 (factor x.mask p) == x.answer))

attribute [local irreducible] permN unpack9 orderOK moveOK allowed factor product9
  E128.L33Top.autCount

theorem verify_sound {x : AutoRow} (h : verifyRow x = true) :
    E128.L33Top.autCount x.mask = x.answer := by
  simp only [verifyRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hw : Realize x.mask (unpack9 x.code) := by
    intro i v ha hn
    obtain ⟨w,_,he⟩ := List.any_eq_true.mp (h.2.1 i v ha hn)
    rw [matchesMove,Bool.and_eq_true] at he
    exact move_sound he.2
  rw [aut_via_options h.1.2 (order_sound h.1.1) hw]
  have he := h.2.2
  simp only [product9_eq,factor_eq] at he
  exact he

theorem checked_rows {xs : List AutoRow} (h : xs.all verifyRow = true) :
    ∀ x ∈ xs, E128.L33Top.autCount x.mask = x.answer :=
  fun x hx => verify_sound (List.all_eq_true.mp h x hx)

#print axioms factor_eq
#print axioms verify_sound
#print axioms checked_rows
end
end E128.L37
