import L36TopRoute
import L38BaseMatrix

/-! Integer decomposition for the seven-root contribution. The two
    channels are a matrix independent of the test edge and a smaller
    correction matrix using only the cut multipliers. -/
namespace E128.L38Top
open E128.L27 E128.L29 E128.L30 E128.L33Top
open E128.L38Base (IntFamily decode dotZ decode_eq)
open E128.Six (b2q)
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 100000

def bitZ (b : Bool) : ℤ := if b then 1 else 0
theorem cast_bitZ (b : Bool) : (bitZ b : ℚ) = b2q b := by cases b <;> simp [bitZ,b2q]

structure CutZ where
  alpha : ℤ
  beta : ℤ
  gamma : ℤ
  lam : ℤ

structure Scaled (L W : ℤ) (q : ℕ × D2Row) (z : CutZ) : Prop where
  alpha : (z.alpha : ℚ) = (L : ℚ) * q.2.p.al
  beta : (z.beta : ℚ) = (L : ℚ) * q.2.p.be
  gamma : (z.gamma : ℚ) = (L : ℚ) * q.2.p.ga
  lam : (z.lam : ℚ) = (W : ℚ) * q.2.p.lam

def mainZ (D : ℤ) (z : CutZ) (s u v : ℤ) : ℤ :=
  z.lam * (-2 * (z.alpha - z.beta + z.gamma) +
    (s * D - 2 * z.beta + 4 * z.gamma) * (u + v) - 8 * z.gamma * u * v)

def edgeZ (z : CutZ) (s u v : ℤ) : ℤ :=
  z.lam * ((1-s)*(u+v) - 2*u*v)

def cutZ (L K D : ℤ) (z : CutZ) (a b : ℕ) (e : Bool) (q : ℕ × D2Row) : ℤ :=
  let u := bitZ (q.2.cells.testBit a)
  let v := bitZ (q.2.cells.testBit b)
  K * (mainZ D z q.2.p.s u v + L * bitZ e * edgeZ z q.2.p.s u v)

theorem cut_scaled {L W K D H : ℤ} (hH : H = K*L*W)
    (hd : (D : ℚ) = (L : ℚ) * (489/2500))
    {q : ℕ × D2Row} {z : CutZ} (h : Scaled L W q z) (a b : ℕ) (e : Bool) :
    (cutZ L K D z a b e q : ℚ) = (H : ℚ) * cutPair a b e q := by
  simp only [cutZ,mainZ,edgeZ,cutPair,hH,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_neg,Int.cast_ofNat,Int.cast_one,cast_bitZ,h.alpha,h.beta,h.gamma,h.lam,hd]
  ring

theorem block_scaled (s : List ℕ) (hs : s.Nodup) (idx : ℕ → ℕ)
    (F V H : ℤ) (hH : H = F*V*V) (hp : 0 < H) (L : IntFamily)
    (q : Sq) (hq : q.2.2.2 = decode s idx F V L)
    {k a b : ℕ} (ha : k + 2^21*a ∈ s) (hb : k + 2^21*b ∈ s) :
    ((-2 * dotZ L (idx (k + 2^21*a)) (idx (k + 2^21*b)) : ℤ) : ℚ) =
      (H : ℚ) * blockPair k a b q := by
  have he : (F : ℚ) * V * V = (H : ℚ) := by exact_mod_cast hH.symm
  have hn : (H : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hp)
  rw [blockPair,hq,decode_eq s hs idx _ _ L ha hb,he]
  push_cast
  field_simp

theorem sum_scaled {α : Type} (H : ℤ) (l : List α) (z : α → ℤ) (f : α → ℚ)
    (h : ∀ q ∈ l, (z q : ℚ) = (H : ℚ) * f q) :
    ((l.map z).sum : ℚ) = (H : ℚ) * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons,List.sum_cons,Int.cast_add,List.map_cons,List.sum_cons,mul_add,
      h q (by simp),ih (fun u hu => h u (List.mem_cons_of_mem q hu))]

attribute [local irreducible] cuts blocks cutRows sq220b value cutPair blockPair

theorem value_floor (k a b : ℕ) (e : Bool) (H lo : ℤ) (hp : 0 < H)
    (c : ℕ × D2Row → ℤ) (g : Sq → ℤ)
    (hc : ∀ q ∈ cuts k, (c q : ℚ) = (H : ℚ) * cutPair a b e q)
    (hg : ∀ q ∈ blocks k, (g q : ℚ) = (H : ℚ) * blockPair k a b q)
    (h : lo * H ≤ 10^12 * (((cuts k).map c).sum + ((blocks k).map g).sum)) :
    (lo : ℚ) ≤ (10:ℚ)^12 * value (k,a,b,e) := by
  have he : ((((cuts k).map c).sum + ((blocks k).map g).sum : ℤ) : ℚ) =
      (H : ℚ) * value (k,a,b,e) := by
    rw [Int.cast_add,sum_scaled H _ _ _ hc,sum_scaled H _ _ _ hg,← mul_add,value]
  have hi : (lo : ℚ) * (H : ℚ) ≤ (10:ℚ)^12 *
      ((((cuts k).map c).sum + ((blocks k).map g).sum : ℤ) : ℚ) := by exact_mod_cast h
  rw [he,mul_comm (H : ℚ) (value _),← mul_assoc] at hi
  exact le_of_mul_le_mul_right hi (by exact_mod_cast hp : (0:ℚ) < H)

def L7 : ℤ := 5 * 10^34
def W7 : ℤ := 10^22
def F7 : ℤ := 10^34
def V7 : ℤ := 5 * 10^43
def H7 : ℤ := 25 * 10^120
def K7 : ℤ := 5 * 10^64
def D7 : ℤ := 978 * 10^31

theorem scales : H7 = K7*L7*W7 ∧ H7 = F7*V7*V7 ∧ 0 < H7 ∧
    (D7 : ℚ) = (L7 : ℚ) * (489/2500) := by
  norm_num [H7,K7,L7,W7,F7,V7,D7]

#print axioms cut_scaled
#print axioms block_scaled
#print axioms value_floor
#print axioms scales
end
end E128.L38Top
