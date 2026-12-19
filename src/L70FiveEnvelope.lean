import L56FiveInteger

/- All matrix entries have one bound computed solely from coefficients.
   In particular the fan, ranks and graph completions never occur here. -/
namespace E128.L70Five
open E128.L33Five (Pair)
open E128.L38Base (IntFamily dotZ)
open E128.L56Five.Z
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def rowNorm (u : Linear) : ℤ :=
  4*L*(1+|u.s|) + 2*(|u.al| + |u.be| + |u.ga|)

private theorem signs (u : Linear) (x y z : Bool) :
    let a := bitZ x
    let b := bitZ y
    let e := bitZ z
    |L*(a+b-2*a*b)*e + u.s*(base-L*e)*(a+b) -
      2*(u.al+u.be*(a+b-1)+u.ga*(2*a-1)*(2*b-1))| ≤ rowNorm u := by
  dsimp only
  apply abs_le.mpr
  cases x <;> cases y <;> cases z <;> constructor <;>
    norm_num [rowNorm,bitZ,L,base] <;>
    linarith only [le_abs_self u.s,neg_le_abs u.s,abs_nonneg u.s,
      le_abs_self u.al,neg_le_abs u.al,le_abs_self u.be,neg_le_abs u.be,
      le_abs_self u.ga,neg_le_abs u.ga]

theorem row_le (u : Linear) (p : Pair) : |rowZ u p| ≤ rowNorm u :=
  signs u (u.cells.testBit p.1) (u.cells.testBit p.2.1) p.2.2

private theorem abs_product {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_terms {α : Type} (l : List α) (f g : α → ℤ)
    (h : ∀ i, |f i| ≤ g i) : |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h i) ih)

def vecNorm (v : List ℤ) := (v.map fun x => |x|).sum

theorem coord_le (v : List ℤ) (i : ℕ) : |v.getD i 0| ≤ vecNorm v := by
  induction v generalizing i with
  | nil => simp [vecNorm,List.getD_eq_getElem?_getD]
  | cons x v ih =>
    have e : vecNorm (x::v) = |x| + vecNorm v := by
      rw [vecNorm,List.map_cons,List.sum_cons] <;> rfl
    rw [e]
    cases i with
    | zero =>
      have hn := (abs_nonneg _).trans (ih 0)
      simpa [List.getD_eq_getElem?_getD] using
        (le_add_of_nonneg_right hn : |x| ≤ |x| + vecNorm v)
    | succ i =>
      simpa [List.getD_eq_getElem?_getD] using
        ((ih i).trans (le_add_of_nonneg_left (abs_nonneg x)))

def familyNorm (v : IntFamily) : ℤ :=
  (v.map fun q => |q.1| * (vecNorm q.2 * vecNorm q.2)).sum

theorem dot_le (v : IntFamily) (i j : ℕ) : |dotZ v i j| ≤ familyNorm v := by
  unfold dotZ familyNorm
  refine abs_terms _ _ _ fun q => ?_
  exact abs_product le_rfl (abs_product (coord_le q.2 i) (coord_le q.2 j))

def boundBl (u : ℕ → Linear) (b : IBlock) :=
  rowNorm (u b.1) * (2*K*familyNorm b.2)

def boundPr (u : ℕ → Linear) (p : IProd) :=
  rowNorm (u p.2.1) * (|p.1| * rowNorm (u p.2.2))

def envelope (u : ℕ → Linear) (b : List IBlock) (p : List IProd) :=
  (b.map (boundBl u)).sum + (p.map (boundPr u)).sum

theorem entry_le (u : ℕ → Linear) (b : List IBlock) (p : List IProd) (x y : Pair) :
    |entry u b p x y| ≤ envelope u b p := by
  rw [entry,envelope]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_terms _ _ _ fun t => ?_
    unfold blTerm boundBl
    exact abs_product (row_le _ _) (abs_product (by norm_num [K]) (dot_le _ _ _))
  · refine abs_terms _ _ _ fun t => ?_
    unfold prTerm boundPr
    exact abs_product (row_le _ _) (abs_product (abs_neg t.1).le (row_le _ _))

def ceiling : ℤ := 2^340

theorem bounded {u : ℕ → Linear} {b : List IBlock} {p : List IProd}
    (h : envelope u b p ≤ ceiling) (x y : Pair) :
    |entry u b p x y| ≤ ceiling :=
  (entry_le u b p x y).trans h

#print axioms row_le
#print axioms coord_le
#print axioms dot_le
#print axioms entry_le
#print axioms bounded
end
end E128.L70Five
