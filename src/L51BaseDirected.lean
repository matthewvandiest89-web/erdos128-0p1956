import L46BaseFuse
import L38BaseTemplate

/- Keep the four-root blocks of one prefix. All products sharing the
   first index then require a single row factor for that index. -/
namespace E128.L51Base
open E128.L27 E128.L29 E128.L30 E128.L46Base Finset
open E128.L33Five (dot tableBl tablePr sorted rowSum gram)
open E128.L38Template (rhs gather)
open E128.L38Top (sum_scaled)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def Z : ℤ := F4*V4*V4
def coeff : ℤ := 2*10^52
theorem scales : H4 = L4*Z ∧ H4 = coeff*L4*L4*W4 := by
  refine ⟨?_,factor4.2⟩
  rw [factor4.1,Z]
  ring

def activeBl (k : ℕ) (b : Bl) := decide (k = (rowAt b.1).2.rkey)
def activePr (k : ℕ) (p : Pr) := decide (k = (rowAt p.2.1).2.rkey)
def blocks (k : ℕ) := blocks4.filter (activeBl k)
def products (k : ℕ) := products4.filter (activePr k)

private theorem filter_dot {α : Type} (l : List α) (f : α → State → ℚ) (s : State)
    (test : α → Bool) (h : ∀ a, test a = false → f a s = 0) :
    dot l f s = dot (l.filter test) f s := by
  unfold dot
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases he : test a
    · simp [List.filter_cons,he,h a he,ih]
    · simp [List.filter_cons,he,ih]

attribute [local irreducible] blocks4 products4 rowAt H4 L4 W4 F4 V4 coeff Z

theorem directed_eq (s : State) :
    directed s = dot (blocks s.1) tableBl (sorted s) +
      dot (products s.1) tablePr (sorted s) := by
  unfold directed blocks products
  refine congrArg₂ (· + ·) (filter_dot _ _ _ _ ?_) (filter_dot _ _ _ _ ?_)
  · intro b h
    have hn : s.1 ≠ (rowAt b.1).2.rkey := by simpa [activeBl] using h
    exact ite_eq_right hn
  · intro p h
    have hn : s.1 ≠ (rowAt p.2.1).2.rkey := by simpa [activePr] using h
    exact ite_eq_right hn

theorem block_scaled (s : State) {b : Bl} (hb : b ∈ blocks s.1) (x y : ℤ)
    (hx : (x : ℚ) = (L4 : ℚ) * rowSum (rowAt b.1).2 (sorted s).2.1)
    (hy : (y : ℚ) = (Z : ℚ) * gram b.2 (sorted s).2.2) :
    ((x * (2*y) : ℤ) : ℚ) = (H4 : ℚ) * tableBl b (sorted s) := by
  have he : (sorted s).1 = (rowAt b.1).2.rkey :=
    of_decide_eq_true (List.mem_filter.mp hb).2
  rw [tableBl,ite_eq_left he,scales.1]
  push_cast
  rw [hx,hy]
  ring

theorem product_scaled (s : State) {p : Pr} (hp : p ∈ products s.1) (x y w : ℤ)
    (hx : (x : ℚ) = (L4 : ℚ) * rowSum (rowAt p.2.1).2 (sorted s).2.1)
    (hy : (y : ℚ) = (L4 : ℚ) * rowSum (rowAt p.2.2).2 (sorted s).2.2)
    (hw : (w : ℚ) = (W4 : ℚ) * p.1) :
    ((x * (-coeff*w*y) : ℤ) : ℚ) = (H4 : ℚ) * tablePr p (sorted s) := by
  have he : (sorted s).1 = (rowAt p.2.1).2.rkey :=
    of_decide_eq_true (List.mem_filter.mp hp).2
  rw [tablePr,ite_eq_left he,scales.2]
  push_cast
  rw [hx,hy,hw]
  ring

def entry (k : ℕ) (S : Finset ℕ) (X Y : ℕ → ℤ) (G : Bl → ℤ) (C : Pr → ℤ) :=
  ∑ i ∈ S, X i * (rhs (blocks k) Prod.fst (fun b => 2*G b) i +
    rhs (products k) (fun p => p.2.1) (fun p => -coeff*C p*Y p.2.2) i)

structure Evidence (s : State) (S : Finset ℕ) (X Y : ℕ → ℤ) (G : Bl → ℤ)
    (C : Pr → ℤ) : Prop where
  leftBlock : ∀ b ∈ blocks s.1, b.1 ∈ S
  leftProduct : ∀ p ∈ products s.1, p.2.1 ∈ S
  left : ∀ i ∈ S, (X i : ℚ) = (L4 : ℚ) * rowSum (rowAt i).2 (sorted s).2.1
  right : ∀ p ∈ products s.1, (Y p.2.2 : ℚ) =
    (L4 : ℚ) * rowSum (rowAt p.2.2).2 (sorted s).2.2
  grams : ∀ b ∈ blocks s.1, (G b : ℚ) = (Z : ℚ) * gram b.2 (sorted s).2.2
  weights : ∀ p ∈ products s.1, (C p : ℚ) = (W4 : ℚ) * p.1

attribute [local irreducible] blocks products directed
theorem entry_scaled {s : State} {S : Finset ℕ} {X Y : ℕ → ℤ} {G : Bl → ℤ} {C : Pr → ℤ}
    (h : Evidence s S X Y G C) :
    (entry s.1 S X Y G C : ℚ) = (H4 : ℚ)*directed s := by
  have hb := sum_scaled H4 (blocks s.1) (fun b => X b.1 * (2*G b))
    (fun b => tableBl b (sorted s))
    (fun b he => block_scaled s he _ _ (h.left b.1 (h.leftBlock b he)) (h.grams b he))
  have hp := sum_scaled H4 (products s.1) (fun p => X p.2.1 * (-coeff*C p*Y p.2.2))
    (fun p => tablePr p (sorted s))
    (fun p he => product_scaled s he _ _ _ (h.left p.2.1 (h.leftProduct p he))
      (h.right p he) (h.weights p he))
  unfold entry
  simp only [mul_add,sum_add_distrib]
  rw [← gather S (blocks s.1) Prod.fst X (fun b => 2*G b) h.leftBlock,
    ← gather S (products s.1) (fun p => p.2.1) X (fun p => -coeff*C p*Y p.2.2) h.leftProduct,
    Int.cast_add,hb,hp,← mul_add,directed_eq]
  rfl

theorem combined {s : State} {x y g : ℤ}
    (hx : (x : ℚ) = (H4 : ℚ) * directed s)
    (hy : (y : ℚ) = (H4 : ℚ) * directed (switch s))
    (hg : (g : ℚ) = (H4 : ℚ) * (-2 * dot squares4 gated s)) :
    ((x+y+g : ℤ) : ℚ) = (H4 : ℚ)*kernel4 s := by
  rw [Int.cast_add,Int.cast_add,hx,hy,hg,kernel4]
  ring

#print axioms directed_eq
#print axioms entry_scaled
#print axioms combined
end
end E128.L51Base
