import L30Bridge
import E128.L28Mask

/-! Four oriented evaluations of the actual five-root part of 220b become
one table lookup on an ordered pair of internally sorted test pairs.
The two pairs are NOT interchanged. A pair with equal cells still has two
orientations. Multiplicities of the lookup keys are a separate question. -/
namespace E128.L33Five
open E128.L27 E128.L28 E128.L29 E128.L30 E128.Seven Finset
open E128.Eight (permN LnQ)
open E128.Six (b2q)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 230000
attribute [local irreducible] rows220b blk220b prods rowAt

abbrev Pair := ℕ × ℕ × Bool
abbrev Sig := ℕ × Pair × Pair

def rev (p : Pair) : Pair := (p.2.1,p.1,p.2.2)
def sortPair (p : Pair) : Pair := (min p.1 p.2.1,max p.1 p.2.1,p.2.2)
def sorted (s : Sig) : Sig := (s.1,sortPair s.2.1,sortPair s.2.2)
def flipA (s : Sig) : Sig := (s.1,rev s.2.1,s.2.2)
def flipB (s : Sig) : Sig := (s.1,s.2.1,rev s.2.2)

def testPair (m a b : ℕ) : Pair := (cellM 5 a m, cellM 5 b m, adjC m a b)
def raw (m : ℕ) : Sig := (m % 2 ^ cC 5, testPair m 5 6, testPair m 7 8)
def key (m : ℕ) : Sig := sorted (raw m)

def lin (X : D2Row) (p : Pair) : ℚ :=
  LnQ (489/2500) X.p.s X.p.al X.p.be X.p.ga
    (b2q (X.cells.testBit p.1)) (b2q (X.cells.testBit p.2.1)) (b2q p.2.2)

/-- The formula of exact.py, table(5,...), before clearing denominators. -/
def rowSum (X : D2Row) (p : Pair) : ℚ :=
  let u := b2q (X.cells.testBit p.1)
  let v := b2q (X.cells.testBit p.2.1)
  let e := b2q p.2.2
  (u+v-2*u*v)*e + (X.p.s : ℚ)*(489/2500-e)*(u+v) -
    2*(X.p.al+X.p.be*(u+v-1)+X.p.ga*(2*u-1)*(2*v-1))

abbrev Gram := List (ℚ × List (ℕ × ℚ))
def gram (L : Gram) (p : Pair) : ℚ := zval L p.1 p.2.1

theorem lin_pair (X : D2Row) (p : Pair) :
    lin X p + lin X (rev p) = rowSum X (sortPair p) := by
  rcases le_total p.1 p.2.1 with h|h
  · simp only [lin,LnQ,rev,rowSum,sortPair,min_eq_left h,max_eq_right h]
    ring
  · simp only [lin,LnQ,rev,rowSum,sortPair,min_eq_right h,max_eq_left h]
    ring

theorem gram_pair (L : Gram) (p : Pair) :
    gram L p + gram L (rev p) = 2*gram L (sortPair p) := by
  have hsym : zval L p.1 p.2.1 = zval L p.2.1 p.1 := by
    unfold zval
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [mul_comm (pval q.2 p.1) (pval q.2 p.2.1)]
  rcases le_total p.1 p.2.1 with h|h
  · simp only [gram,rev,sortPair,min_eq_left h,max_eq_right h]
    rw [hsym,two_mul]
  · simp only [gram,rev,sortPair,min_eq_right h,max_eq_left h]
    rw [hsym,two_mul]

def singleBl (b : Bl) (s : Sig) : ℚ :=
  if s.1 = (rowAt b.1).2.rkey then lin (rowAt b.1).2 s.2.1 * gram b.2 s.2.2 else 0
def singlePr (p : Pr) (s : Sig) : ℚ :=
  if s.1 = (rowAt p.2.1).2.rkey then
    -(p.1 * (lin (rowAt p.2.1).2 s.2.1 * lin (rowAt p.2.2).2 s.2.2)) else 0
def tableBl (b : Bl) (s : Sig) : ℚ :=
  if s.1 = (rowAt b.1).2.rkey then
    rowSum (rowAt b.1).2 s.2.1 * (2*gram b.2 s.2.2) else 0
def tablePr (p : Pr) (s : Sig) : ℚ :=
  if s.1 = (rowAt p.2.1).2.rkey then
    rowSum (rowAt p.2.1).2 s.2.1 * (-p.1 * rowSum (rowAt p.2.2).2 s.2.2) else 0

def blocks : List Bl := blk220b.filter fun b => (rowAt b.1).1 == 5
def products : List Pr := prods.filter fun p => (rowAt p.2.1).1 == 5

attribute [local irreducible] blocks products

def dot {α : Type} (l : List α) (f : α → Sig → ℚ) (s : Sig) : ℚ :=
  (l.map fun a => f a s).sum
def single (s : Sig) : ℚ := dot blocks singleBl s + dot products singlePr s
def val (s : Sig) : ℚ := dot blocks tableBl s + dot products tablePr s

theorem q5_single (m : ℕ) : q5 m = single (raw m) := by
  unfold q5 single
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold part dot blocks
    congr 1
    refine List.map_congr_left fun b hb => ?_
    have h : (rowAt b.1).1 = 5 := by simpa using (List.mem_filter.mp hb).2
    unfold evBl locT
    rw [h]; rfl
  · unfold part dot products
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have h : (rowAt p.2.1).1 = 5 := by simpa using (List.mem_filter.mp hp).2
    unfold evPr prodT
    rw [h]; rfl

def quad (f : Sig → ℚ) (s : Sig) : ℚ :=
  f s + f (flipA s) + (f (flipB s) + f (flipA (flipB s)))

private theorem quad_gate (p : Prop) [Decidable p] (x y z w t : ℚ)
    (h : x + y + (z + w) = t) :
    (if p then x else 0) + (if p then y else 0) +
    ((if p then z else 0) + (if p then w else 0)) = (if p then t else 0) := by
  by_cases e : p
  · simp only [ite_eq_left e]
    exact h
  · simp only [ite_eq_right e,add_zero]

theorem block_quad (b : Bl) (s : Sig) :
    quad (singleBl b) s = tableBl b (sorted s) := by
  simp only [quad,flipA,flipB,singleBl,tableBl,sorted]
  refine quad_gate (s.1 = (rowAt b.1).2.rkey) _ _ _ _ _ ?_
  rw [← lin_pair,← gram_pair]
  ring

theorem product_quad (p : Pr) (s : Sig) :
    quad (singlePr p) s = tablePr p (sorted s) := by
  simp only [quad,flipA,flipB,singlePr,tablePr,sorted]
  refine quad_gate (s.1 = (rowAt p.2.1).2.rkey) _ _ _ _ _ ?_
  rw [← lin_pair,← lin_pair]
  ring

theorem dot_quad {α : Type} (l : List α) (f g : α → Sig → ℚ) (s : Sig)
    (h : ∀ a, quad (f a) s = g a (sorted s)) :
    quad (dot l f) s = dot l g (sorted s) := by
  induction l with
  | nil => simp [quad,dot]
  | cons a l ih =>
    have ha := h a
    unfold quad at ha ih ⊢
    unfold dot at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    rw [← ha,← ih]
    ring

theorem single_quad (s : Sig) : quad single s = val (sorted s) := by
  unfold val
  rw [← dot_quad blocks singleBl tableBl s (fun b => block_quad b s),
      ← dot_quad products singlePr tablePr s (fun p => product_quad p s)]
  unfold quad single
  ring

/-! Mask semantics. Only the first five labels must be fixed. -/
attribute [local irreducible] permN maskC adjC E128.Six.bitsToNat cellM

def fixes (τ : P) : Prop :=
  ∀ i : Fin 5, τ (Fin.castLE (show 5 ≤ 9 by decide) i) = Fin.castLE (show 5 ≤ 9 by decide) i

theorem cell_perm (m : ℕ) (τ : P) (h : fixes τ) (a : Fin 9) (ha : 5 ≤ a.val) :
    cellM 5 a.val (permN 9 m τ) = cellM 5 (τ a).val m := by
  unfold cellM
  apply congrArg E128.Six.bitsToNat
  refine List.map_congr_left fun i _ => ?_
  let j := Fin.castLE (show 5 ≤ 9 by decide) i
  have hj : τ j = j := h i
  have hv : j.val = i.val := rfl
  have hne : j ≠ a := by intro he; rw [← he,hv] at ha; omega
  change adjC (permN 9 m τ) j.val a.val = adjC m j.val (τ a).val
  exact (adjC_permN m τ hne).trans (congrArg (fun t : Fin 9 => adjC m t (τ a)) hj)

theorem test_perm (m : ℕ) (τ : P) (h : fixes τ) (a b : Fin 9)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hne : a ≠ b) :
    testPair (permN 9 m τ) a.val b.val = testPair m (τ a).val (τ b).val := by
  unfold testPair
  rw [cell_perm m τ h a ha,cell_perm m τ h b hb,adjC_permN m τ hne]

theorem raw_perm (r : ℕ) (σ τ : P) (h : fixes τ) :
    raw (permN 9 r ⇑(σ*τ)) =
      ((permN 9 r σ) % 2 ^ cC 5,
       testPair (permN 9 r σ) (τ 5).val (τ 6).val,
       testPair (permN 9 r σ) (τ 7).val (τ 8).val) := by
  have hkey : permN 9 r ⇑(σ*τ) % 2 ^ cC 5 = permN 9 r σ % 2 ^ cC 5 := by
    unfold permN
    rw [maskC_mod 9 5 (by decide), maskC_mod 9 5 (by decide)]
    apply congrArg (maskC 5)
    funext a b
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h a,h b]
  unfold raw
  rw [hkey]
  have he : permN 9 r ⇑(σ*τ) = permN 9 (permN 9 r σ) τ := by
    rw [permN_permN_all r σ τ τ.injective, Equiv.Perm.coe_mul]
  rw [he]
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk
    (test_perm _ τ h 5 6 (by decide) (by decide) (by decide))
    (test_perm _ τ h 7 8 (by decide) (by decide) (by decide)))

theorem test_rev (m a b : ℕ) : testPair m b a = rev (testPair m a b) := by
  unfold testPair rev
  rw [adjC_comm m b a]

theorem flipA_perm (r : ℕ) (σ : P) :
    raw (permN 9 r ⇑(σ * Equiv.swap (5 : Fin 9) 6)) = flipA (raw (permN 9 r σ)) := by
  let τ : P := Equiv.swap 5 6
  have ht : fixes τ := by unfold fixes τ; decide
  have a : τ 5 = 6 := by unfold τ; decide
  have b : τ 6 = 5 := by unfold τ; decide
  have c : τ 7 = 7 := by unfold τ; decide
  have d : τ 8 = 8 := by unfold τ; decide
  change raw (permN 9 r ⇑(σ*τ)) = _
  rw [raw_perm r σ τ ht,a,b,c,d]
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (test_rev (permN 9 r σ) 5 6) rfl)

theorem flipB_perm (r : ℕ) (σ : P) :
    raw (permN 9 r ⇑(σ * Equiv.swap (7 : Fin 9) 8)) = flipB (raw (permN 9 r σ)) := by
  let τ : P := Equiv.swap 7 8
  have ht : fixes τ := by unfold fixes τ; decide
  have a : τ 5 = 5 := by unfold τ; decide
  have b : τ 6 = 6 := by unfold τ; decide
  have c : τ 7 = 8 := by unfold τ; decide
  have d : τ 8 = 7 := by unfold τ; decide
  change raw (permN 9 r ⇑(σ*τ)) = _
  rw [raw_perm r σ τ ht,a,b,c,d]
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk rfl (test_rev (permN 9 r σ) 7 8))

theorem four (r : ℕ) (σ : P) :
    run r q5 σ + run r q5 (σ * Equiv.swap 5 6) +
     (run r q5 (σ * Equiv.swap 7 8) + run r q5 (σ * Equiv.swap 7 8 * Equiv.swap 5 6)) =
      val (key (permN 9 r σ)) := by
  simp only [run,q5_single,flipA_perm,flipB_perm]
  exact single_quad (raw (permN 9 r σ))

theorem six_val (r : ℕ) :
    six (run r q5) = ∑ σ : P with σ 5 < σ 6 ∧ σ 7 < σ 8,
        val (key (permN 9 r σ)) := by
  unfold six
  exact sum_congr rfl fun σ _ => four r σ

theorem five_iff (x : Row) : FiveBound x ↔
    (x.c : ℚ) ≤ scale * ∑ σ : P with σ 5 < σ 6 ∧ σ 7 < σ 8,
      val (key (permN 9 x.mask σ)) := by
  unfold FiveBound
  rw [six_val]

#print axioms four
#print axioms five_iff
end
end E128.L33Five
