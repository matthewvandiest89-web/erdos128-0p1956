import L38BaseJoin
import L38BaseOuter
import L33Top

/- Two channels for the actual six-root term. The signature proof specializes L33Top to order eight. -/
namespace E128.L38Six
open E128.L30 E128.L29 E128.L27 E128.L28 E128.Eight E128.Seven Finset
open E128.Six (b2q bitsToNat)
open E128.L38Join E128.L36Base E128.L38Outer
open E128.L33Top (cutPair merge zswap)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

def sqList := afterTwo.filter fun s => !(s.1 == 4)
def cutList := cutRows.filter fun q => !(q.1 == 7)

theorem widths : sqList.all (fun s => decide (s.1 = 6 ∧ s.2.1 = 1)) = true := by decide +kernel
theorem sizes : cutList.all (fun q => decide (q.1 = 6)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  unfold cutList cutRows at hq
  obtain ⟨h,h7⟩ := List.mem_filter.mp hq
  obtain ⟨hr,h6⟩ := List.mem_filter.mp h
  have hb := List.all_eq_true.mp E128.L27.rows220b_ok q hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  have h8 : q.1 < 8 := hb.1.1
  have hlo : 6 ≤ q.1 := of_decide_eq_true h6
  have hne : q.1 ≠ 7 := by
    intro he
    simp [he] at h7
  exact decide_eq_true (by omega)

attribute [local irreducible] sq220b cutRows rows220b

abbrev Sig := ℕ × ℕ × ℕ × Bool

def root (r : ℕ) (σ : P8) := maskC 6 fun i j =>
  adjC r (σ (Fin.castLE (by decide : 6 ≤ 8) i)) (σ (Fin.castLE (by decide : 6 ≤ 8) j))

def cell (r : ℕ) (σ : P8) (a : Fin 8) := bitsToNat ((List.finRange 6).map
  fun i => adjC r (σ (Fin.castLE (by decide : 6 ≤ 8) i)) (σ a))

def signature (r : ℕ) (σ : P8) : Sig :=
  (root r σ, min (cell r σ 6) (cell r σ 7), max (cell r σ 6) (cell r σ 7),
    adjC r (σ 6) (σ 7))

def blocks (k : ℕ) := sqList.filter fun s => k == s.2.2.1
def cuts (k : ℕ) := cutList.filter fun q => k == q.2.rkey

def blockPair (k a b : ℕ) (s : Sq) : ℚ :=
  -2 * zval s.2.2.2 (k + 2^15*a) (k + 2^15*b)

def value (s : Sig) : ℚ :=
  ((cuts s.1).map (cutPair s.2.1 s.2.2.1 s.2.2.2)).sum +
  ((blocks s.1).map (blockPair s.1 s.2.1 s.2.2.1)).sum

theorem front (r : ℕ) (σ : P8) :
    subMask 6 (fun i => i.val) (permN 8 r σ) = root r σ := by
  let f : Fin 6 → Fin 8 := Fin.castLE (by decide)
  have hf : Function.Injective f := by
    intro a b h
    have h' : (f a).val = (f b).val := congrArg Fin.val h
    exact Fin.ext h'
  exact subMask_permN r σ f hf

theorem root_eq (r : ℕ) (σ : P8) :
    permN 8 r σ % 2^cC 6 = root r σ := by
  unfold permN root
  rw [maskC_mod 8 6 (by decide)]

theorem cell_eq (r : ℕ) (σ : P8) (a : Fin 8) (ha : 6 ≤ a.val) :
    cellM 6 a.val (permN 8 r σ) = cell r σ a := by
  unfold cellM cell
  refine congrArg bitsToNat ?_
  refine List.map_congr_left fun i _ => ?_
  exact adjC_permN r σ (i := Fin.castLE (by decide : 6 ≤ 8) i) (j := a)
    (by intro h; have h' : i.val = a.val := congrArg (fun z : Fin 8 => z.val) h; omega)

theorem sub_first (m : ℕ) :
    subMask (6+1) (fun i => i.val) m =
    subMask 6 (fun i => i.val) m + 2^15*cellM 6 6 m := by
  unfold subMask
  rw [maskC_succ 6]
  rfl

theorem sub_second (m : ℕ) :
    subMask (6+1) (half2 6 1) m =
    subMask 6 (fun i => i.val) m + 2^15*cellM 6 7 m := by
  have keep (i : Fin 6) : half2 6 1 i.castSucc = i.val := by
    unfold half2
    exact ite_eq_left i.isLt
  have last : half2 6 1 (Fin.last 6) = 7 := by decide
  unfold subMask
  rw [maskC_succ 6]
  simp only [keep,last]
  rfl

def Matches (m k a b : ℕ) (e : Bool) :=
  m % 2^cC 6 = k ∧ subMask 6 (fun i => i.val) m = k ∧
  cellM 6 6 m = a ∧ cellM 6 7 m = b ∧ adjC m 6 7 = e

theorem pair_eval {m n k a b : ℕ} {e : Bool} (hm : Matches m k a b e)
    (hn : Matches n k b a e) : sixTerm m + sixTerm n = value (k,a,b,e) := by
  obtain ⟨rm,sm,am,bm,em⟩ := hm
  obtain ⟨rn,sn,bn,an,en⟩ := hn
  unfold sixTerm part value cuts blocks sqList cutList
  rw [add_add_add_comm]
  apply congrArg₂ (· + ·)
  · apply merge
    intro q hq
    have hr : q.1 = 6 := of_decide_eq_true (List.all_eq_true.mp sizes q hq)
    change cutT q m + cutT q n = if (k == q.2.rkey) then cutPair a b e q else 0
    unfold cutT rowV
    rw [hr,rm,rn]
    by_cases h : k = q.2.rkey
    · simp only [h,beq_self_eq_true,ite_true,am,bm,em,bn,an,en,cutPair,LnQ]
      ring
    · simp [h]
  · apply merge
    intro s hs
    have hsw : s.1 = 6 ∧ s.2.1 = 1 := of_decide_eq_true (List.all_eq_true.mp widths s hs)
    have hr := hsw.1
    have hw := hsw.2
    change evSq s m + evSq s n = if (k == s.2.2.1) then blockPair k a b s else 0
    unfold evSq sqT
    rw [hr,hw,rm,rn]
    by_cases h : k = s.2.2.1
    · simp only [h,beq_self_eq_true,ite_true,sub_first,sub_second,sm,sn,am,bm,bn,an,blockPair]
      rw [zswap s.2.2.2 (s.2.2.1 + 2^15*b) (s.2.2.1 + 2^15*a)]
      ring
    · simp [h]

theorem matches_run (r : ℕ) (σ : P8) :
    Matches (permN 8 r σ) (root r σ) (cell r σ 6) (cell r σ 7) (adjC r (σ 6) (σ 7)) :=
  ⟨root_eq r σ,front r σ,cell_eq r σ 6 (by decide),cell_eq r σ 7 (by decide),
    adjC_permN r σ (i:=6) (j:=7) (by decide)⟩

attribute [local irreducible] permN maskC adjC cellM bitsToNat Matches

theorem matches_flip (r : ℕ) (σ : P8) :
    Matches (permN 8 r ⇑(σ * Equiv.swap (6 : Fin 8) 7 : P8)) (root r σ) (cell r σ 7) (cell r σ 6)
      (adjC r (σ 6) (σ 7)) := by
  have keep : ∀ i : Fin 6, Equiv.swap (6 : Fin 8) 7 (Fin.castLE (by decide : 6 ≤ 8) i) =
      Fin.castLE (by decide : 6 ≤ 8) i := by decide
  have h := matches_run r (σ * Equiv.swap 6 7)
  simp only [root,cell,Equiv.Perm.mul_apply,keep,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  rw [adjC_comm r (σ 7) (σ 6)] at h
  exact h

theorem pair_value (r : ℕ) (σ : P8) :
    sixTerm (permN 8 r σ) + sixTerm (permN 8 r (σ * Equiv.swap 6 7 : P8)) = value (signature r σ) := by
  unfold signature
  rcases le_total (cell r σ 6) (cell r σ 7) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact pair_eval (matches_run r σ) (matches_flip r σ)
  · rw [min_eq_right h,max_eq_left h,add_comm]
    exact pair_eval (matches_flip r σ) (matches_run r σ)

def intercept (a b : ℕ) (q : ℕ × D2Row) : ℚ :=
  let X := q.2
  let U := b2q (X.cells.testBit a)
  let V := b2q (X.cells.testBit b)
  X.p.lam * (-2*(X.p.al-X.p.be+X.p.ga) +
    ((X.p.s : ℚ)*(489/2500)-2*X.p.be+4*X.p.ga)*(U+V) - 8*X.p.ga*U*V)

def slope (a b : ℕ) (q : ℕ × D2Row) : ℚ :=
  let X := q.2
  let U := b2q (X.cells.testBit a)
  let V := b2q (X.cells.testBit b)
  X.p.lam * ((1-(X.p.s : ℚ))*(U+V)-2*U*V)

theorem cut_split (a b : ℕ) (e : Bool) (q : ℕ × D2Row) :
    cutPair a b e q = intercept a b q + b2q e * slope a b q := by
  simp only [cutPair,intercept,slope,affine_edge]
  ring

theorem cuts_split (l : List (ℕ × D2Row)) (a b : ℕ) (e : Bool) :
    (l.map (cutPair a b e)).sum =
      (l.map (intercept a b)).sum + b2q e * (l.map (slope a b)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons,List.sum_cons,cut_split,ih]
    simp only [List.map_cons,List.sum_cons]
    ring

def channels (s : Sig) :=
  ((cuts s.1).map (intercept s.2.1 s.2.2.1)).sum +
  ((blocks s.1).map (blockPair s.1 s.2.1 s.2.2.1)).sum +
  b2q s.2.2.2 * ((cuts s.1).map (slope s.2.1 s.2.2.1)).sum

theorem channels_eq (s : Sig) : channels s = value s := by
  unfold channels value
  rw [cuts_split]
  ring

attribute [local irreducible] sixTerm signature
theorem channel_sum (m : ℕ) :
    (∑ σ : P8, channels (signature m σ)) =
      2 * ∑ σ : P8, sixTerm (permN 8 m σ) := by
  have he : (∑ σ : P8, sixTerm (permN 8 m (σ * Equiv.swap 6 7 : P8))) =
      ∑ σ : P8, sixTerm (permN 8 m σ) :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap (6 : Fin 8) 7))
      (fun σ : P8 => sixTerm (permN 8 m σ))
  simp_rw [channels_eq,← pair_value]
  rw [sum_add_distrib,he,two_mul]

theorem need_six (h : ∀ m ∈ T8.toList,
    2*(table6.read m : ℚ) ≤ 100000000000000 * ∑ σ : P8, channels (signature m σ)) :
    Need table6 sixTerm := by
  intro m hm
  have he := h m hm
  rw [channel_sum] at he
  linarith only [he]

#print axioms widths
#print axioms sizes
#print axioms pair_value
#print axioms channels_eq
#print axioms need_six
end
end E128.L38Six
