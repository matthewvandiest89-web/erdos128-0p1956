import L52BaseLow
import L52BaseSupport

/- Integer source blocks for the directed part of the four-root score.
   Matching tests use the low-index tail, never the full list of rows. -/
namespace E128.L52Base
open E128.L27 E128.L29 E128.L30 E128.L46Base E128.L51Base
open E128.L38Base (IntFamily decode dotZ decode_eq)
open E128.L33Five (rowSum gram sorted sortPair tableBl tablePr dot)
open E128.Six (b2q)
open E128.L38Top (sum_scaled)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

structure Linear where
  cells : ℕ
  s : ℤ
  al : ℤ
  be : ℤ
  ga : ℤ

def rowMatch (i : ℕ) (u : Linear) :=
  let v := (late i).2
  decide (10200 ≤ i ∧ v.cells = u.cells ∧ v.p.s = u.s ∧
    (L4 : ℚ)*v.p.al = u.al ∧ (L4 : ℚ)*v.p.be = u.be ∧ (L4 : ℚ)*v.p.ga = u.ga)

def bitZ (b : Bool) : ℤ := if b then 1 else 0
theorem bitQ (b : Bool) : (bitZ b : ℚ) = b2q b := by cases b <;> norm_num [bitZ,b2q]

def lambda4 : ℤ := 489*4*10^30
theorem lambda4_eq : (lambda4 : ℚ) = (L4 : ℚ)*(489/2500) := by norm_num [lambda4,L4]
def rowZ (u : Linear) (p : Test) : ℤ :=
  let a := bitZ (u.cells.testBit p.1)
  let b := bitZ (u.cells.testBit p.2.1)
  let e := bitZ p.2.2
  L4*(a+b-2*a*b)*e + u.s*(lambda4-L4*e)*(a+b) -
    2*(u.al+u.be*(a+b-1)+u.ga*(2*a-1)*(2*b-1))

attribute [local irreducible] late rowAt
theorem rowZ_eq {i : ℕ} {u : Linear} (hi : rowMatch i u = true) (p : Test) :
    (rowZ u p : ℚ) = (L4 : ℚ)*rowSum (rowAt i).2 p := by
  simp only [rowMatch,decide_eq_true_eq] at hi
  obtain ⟨hl,hc,hs,ha,hb,hg⟩ := hi
  rw [late_eq hl]
  simp only [rowZ,rowSum,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    Int.cast_one,bitQ,hc,hs,lambda4_eq,← ha,← hb,← hg]
  ring

abbrev IBlock := ℕ × IntFamily
abbrev IProd := ℤ × ℕ × ℕ
def toBl (b : IBlock) : Bl := (b.1,decode (List.range 16) id F4 V4 b.2)
def toPr (p : IProd) : Pr := ((p.1 : ℚ)/W4,p.2)

private theorem scale_div (x y : ℚ) (hy : y ≠ 0) : y*(x/y) = x := by field_simp

theorem gramZ_eq (b : IBlock) (p : Test) (ha : p.1 < 16) (hb : p.2.1 < 16) :
    (dotZ b.2 p.1 p.2.1 : ℚ) = (Z : ℚ)*gram (toBl b).2 p := by
  have hn : (F4 : ℚ)*V4*V4 ≠ 0 := by norm_num [F4,V4]
  change _ = (Z : ℚ)*zval (decode (List.range 16) id F4 V4 b.2) p.1 p.2.1
  rw [decode_eq _ List.nodup_range _ _ _ _ (List.mem_range.mpr ha) (List.mem_range.mpr hb),
    Z,Int.cast_mul,Int.cast_mul,scale_div _ _ hn] <;> rfl

theorem prodZ_eq (p : IProd) : (p.1 : ℚ) = (W4 : ℚ)*(toPr p).1 := by
  have hn : (W4 : ℚ) ≠ 0 := by norm_num [W4]
  change _ = (W4 : ℚ)*((p.1 : ℚ)/W4)
  rw [scale_div _ _ hn]

def blTerm (u : ℕ → Linear) (s : State) (b : IBlock) : ℤ :=
  rowZ (u b.1) (sorted s).2.1 * (2*dotZ b.2 (sorted s).2.2.1 (sorted s).2.2.2.1)
def prTerm (u : ℕ → Linear) (s : State) (p : IProd) : ℤ :=
  rowZ (u p.2.1) (sorted s).2.1 * (-coeff*p.1*rowZ (u p.2.2) (sorted s).2.2)
def directZ (u : ℕ → Linear) (b : List IBlock) (r : List IProd) (s : State) : ℤ :=
  (b.map (blTerm u s)).sum + (r.map (prTerm u s)).sum

structure Accurate (k : ℕ) (u : ℕ → Linear) (b : List IBlock) (r : List IProd) : Prop where
  bl : keptBl k = b.map toBl
  pr : keptPr k = r.map toPr
  left : ∀ t ∈ b, rowMatch t.1 (u t.1) = true
  both : ∀ t ∈ r, rowMatch t.2.1 (u t.2.1) = true ∧ rowMatch t.2.2 (u t.2.2) = true

attribute [local irreducible] blocks products keptBl keptPr
theorem direct_eq {k : ℕ} {u : ℕ → Linear} {b : List IBlock} {r : List IProd}
    (h : Accurate k u b r) (p q : Test) (ha : q.1 < 16) (hb : q.2.1 < 16) :
    (directZ u b r (k,p,q) : ℚ) = (H4 : ℚ)*directed (k,p,q) := by
  have he : blocks (k,p,q).1 = b.map toBl := (blocks_eq k).trans h.bl
  have hf : products (k,p,q).1 = r.map toPr := (products_eq k).trans h.pr
  have hq : (sortPair q).1 < 16 ∧ (sortPair q).2.1 < 16 := by
    change min q.1 q.2.1 < 16 ∧ max q.1 q.2.1 < 16
    omega
  rw [directed_eq,he,hf,directZ,Int.cast_add,mul_add]
  unfold dot
  rw [List.map_map,List.map_map]
  apply congrArg₂ (· + ·)
  · apply sum_scaled
    intro t ht
    have hm : toBl t ∈ blocks (k,p,q).1 := by rw [he]; exact List.mem_map.mpr ⟨t,ht,rfl⟩
    exact block_scaled (k,p,q) hm _ _ (rowZ_eq (h.left t ht) _)
      (gramZ_eq t (sortPair q) hq.1 hq.2)
  · apply sum_scaled
    intro t ht
    have hm : toPr t ∈ products (k,p,q).1 := by rw [hf]; exact List.mem_map.mpr ⟨t,ht,rfl⟩
    exact product_scaled (k,p,q) hm _ _ _ (rowZ_eq (h.both t ht).1 _)
      (rowZ_eq (h.both t ht).2 _) (prodZ_eq t)

#print axioms rowZ_eq
#print axioms gramZ_eq
#print axioms direct_eq
end
end E128.L52Base
