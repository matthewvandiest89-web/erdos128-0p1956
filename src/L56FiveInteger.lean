import L56FiveSource
import L38BaseMatrix

/- One scale across all fourteen roots. At twice H5 the same vector,
   Gram and product denominators work uniformly. No directed score
   has to be divided, floored or rounded before summation. -/
namespace E128.L56Five.Z
open E128.L27 E128.L29 E128.L30 E128.L33Five
open E128.L38Template (H5)
open E128.L38Base (IntFamily decode dotZ decode_eq)
open E128.L38Top (sum_scaled)
open E128.Six (b2q)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def H : ℤ := 2*H5
def L : ℤ := 10^34
def W : ℤ := 10^24
def F : ℤ := 10^27
def V : ℤ := 10^12
def G : ℤ := F*V*V
def K : ℤ := 10^7
def base : ℤ := 489*4*10^30
theorem scales : H = K*L*G ∧ H = L*L*W ∧ H = 10^92 := by decide +kernel
theorem base_eq : (base : ℚ) = (L : ℚ)*(489/2500) := by norm_num [base,L]

structure Linear where
  cells : ℕ
  s : ℤ
  al : ℤ
  be : ℤ
  ga : ℤ

def rowMatch (i : ℕ) (u : Linear) :=
  let v := (late i).2
  decide (v.cells = u.cells ∧ v.p.s = u.s ∧
    (L : ℚ)*v.p.al = u.al ∧ (L : ℚ)*v.p.be = u.be ∧ (L : ℚ)*v.p.ga = u.ga)

def bitZ (b : Bool) : ℤ := if b then 1 else 0
theorem bitQ (b : Bool) : (bitZ b : ℚ) = b2q b := by cases b <;> norm_num [bitZ,b2q]

def rowZ (u : Linear) (p : Pair) : ℤ :=
  let a := bitZ (u.cells.testBit p.1)
  let b := bitZ (u.cells.testBit p.2.1)
  let e := bitZ p.2.2
  L*(a+b-2*a*b)*e + u.s*(base-L*e)*(a+b) -
    2*(u.al+u.be*(a+b-1)+u.ga*(2*a-1)*(2*b-1))

attribute [local irreducible] late
theorem rowZ_eq {i : ℕ} {u : Linear} (hi : rowMatch i u = true) (p : Pair) :
    (rowZ u p : ℚ) = (L : ℚ)*rowSum (late i).2 p := by
  simp only [rowMatch,decide_eq_true_eq] at hi
  obtain ⟨hc,hs,ha,hb,hg⟩ := hi
  simp only [rowZ,rowSum,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    Int.cast_one,bitQ,hc,hs,base_eq,← ha,← hb,← hg]
  ring

abbrev IBlock := ℕ × IntFamily
abbrev IProd := ℤ × ℕ × ℕ
def toBl (b : IBlock) : Bl := (b.1,decode (List.range 32) id F V b.2)
def toPr (p : IProd) : Pr := ((p.1 : ℚ)/W,p.2)
private theorem scale_div (x y : ℚ) (hy : y ≠ 0) : y*(x/y) = x := by field_simp

theorem gramZ_eq (b : IBlock) (p : Pair) (ha : p.1 < 32) (hb : p.2.1 < 32) :
    (dotZ b.2 p.1 p.2.1 : ℚ) = (G : ℚ)*gram (toBl b).2 p := by
  have hn : (F : ℚ)*V*V ≠ 0 := by norm_num [F,V]
  change _ = (G : ℚ)*zval (decode (List.range 32) id F V b.2) p.1 p.2.1
  rw [decode_eq _ List.nodup_range _ _ _ _ (List.mem_range.mpr ha) (List.mem_range.mpr hb),
    G,Int.cast_mul,Int.cast_mul,scale_div _ _ hn] <;> rfl

theorem prodZ_eq (p : IProd) : (p.1 : ℚ) = (W : ℚ)*(toPr p).1 := by
  have hn : (W : ℚ) ≠ 0 := by norm_num [W]
  change _ = (W : ℚ)*((p.1 : ℚ)/W)
  rw [scale_div _ _ hn]

def blTerm (u : ℕ → Linear) (x y : Pair) (b : IBlock) : ℤ :=
  rowZ (u b.1) x * (2*K*dotZ b.2 y.1 y.2.1)
def prTerm (u : ℕ → Linear) (x y : Pair) (p : IProd) : ℤ :=
  rowZ (u p.2.1) x * (-p.1*rowZ (u p.2.2) y)
def entry (u : ℕ → Linear) (b : List IBlock) (r : List IProd) (x y : Pair) : ℤ :=
  (b.map (blTerm u x y)).sum + (r.map (prTerm u x y)).sum

structure Accurate (k : ℕ) (g : ℕ → Bool) (u : ℕ → Linear)
    (b : List IBlock) (r : List IProd) : Prop where
  support : marks k = flags g
  bl : keptBl g = b.map toBl
  pr : keptPr g = r.map toPr
  left : ∀ t ∈ b, rowMatch t.1 (u t.1) = true
  both : ∀ t ∈ r, rowMatch t.2.1 (u t.2.1) = true ∧ rowMatch t.2.2 (u t.2.2) = true

attribute [local irreducible] keptBl keptPr H L W F V G K E128.L33Five.val
theorem entry_eq {k : ℕ} {g : ℕ → Bool} {u : ℕ → Linear} {b : List IBlock} {r : List IProd}
    (h : Accurate k g u b r) (x y : Pair) (ha : y.1 < 32) (hb : y.2.1 < 32) :
    (entry u b r x y : ℚ) = (H : ℚ)*E128.L33Five.val (k,x,y) := by
  rw [actual_eq h.support,actual,h.bl,h.pr,entry,Int.cast_add,mul_add,
    List.map_map,List.map_map]
  apply congrArg₂ (· + ·)
  · apply sum_scaled
    intro t ht
    have hx := rowZ_eq (h.left t ht) x
    have hy := gramZ_eq t y ha hb
    change ((rowZ (u t.1) x * (2*K*dotZ t.2 y.1 y.2.1) : ℤ) : ℚ) =
      (H : ℚ) * (rowSum (late t.1).2 x * (2*gram (toBl t).2 y))
    rw [scales.1]
    push_cast
    rw [hx,hy]
    ring
  · apply sum_scaled
    intro t ht
    have hx := rowZ_eq (h.both t ht).1 x
    have hy := rowZ_eq (h.both t ht).2 y
    change ((rowZ (u t.2.1) x * (-t.1*rowZ (u t.2.2) y) : ℤ) : ℚ) =
      (H : ℚ) * (rowSum (late t.2.1).2 x * (-(toPr t).1*rowSum (late t.2.2).2 y))
    rw [scales.2.1]
    push_cast
    rw [hx,hy,prodZ_eq t]
    ring

#print axioms scales
#print axioms rowZ_eq
#print axioms entry_eq
end
end E128.L56Five.Z
