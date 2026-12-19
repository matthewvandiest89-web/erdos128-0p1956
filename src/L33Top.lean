import L30Bridge

/-! Exact seven-root contribution of 220b. First restrict to the active
root key. Sum both cut orientations as one polynomial, use the same Gram
entry twice, then sort the cells. The resulting signature consists of the
root mask, min and max of the two test cells, and the edge bit. -/
namespace E128.L33Top
open E128.L30 E128.L29 E128.L27 E128.L28 E128.Eight E128.Seven Finset
open E128.Six (b2q bitsToNat)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 350000

theorem top_widths :
    sq220b.all (fun s => decide (s.1 = 7 → s.2.1 = 1)) = true := by
  decide +kernel

attribute [local irreducible] sq220b cutRows rows220b

abbrev Sig := ℕ × ℕ × ℕ × Bool

def root (r : ℕ) (σ : P) := maskC 7 fun i j =>
  adjC r (σ (Fin.castLE (by decide : 7 ≤ 9) i)) (σ (Fin.castLE (by decide : 7 ≤ 9) j))

def cell (r : ℕ) (σ : P) (a : Fin 9) := bitsToNat ((List.finRange 7).map
  fun i => adjC r (σ (Fin.castLE (by decide : 7 ≤ 9) i)) (σ a))

def signature (r : ℕ) (σ : P) : Sig :=
  (root r σ, min (cell r σ 7) (cell r σ 8), max (cell r σ 7) (cell r σ 8),
    adjC r (σ 7) (σ 8))

def blocks (k : ℕ) := (sq220b.filter fun s => s.1 == 7).filter fun s => k == s.2.2.1
def cuts (k : ℕ) := (cutRows.filter fun q => q.1 == 7).filter fun q => k == q.2.rkey

def cutPair (a b : ℕ) (e : Bool) (q : ℕ × D2Row) : ℚ :=
  let X := q.2
  let U := b2q (X.cells.testBit a)
  let V := b2q (X.cells.testBit b)
  X.p.lam * ((U + V - 2*U*V)*b2q e + (X.p.s : ℚ)*(489/2500 - b2q e)*(U+V)
    - 2*(X.p.al + X.p.be*(U+V-1) + X.p.ga*(2*U-1)*(2*V-1)))

def blockPair (k a b : ℕ) (s : Sq) : ℚ :=
  -2 * zval s.2.2.2 (k + 2^21*a) (k + 2^21*b)

def value (s : Sig) : ℚ :=
  ((cuts s.1).map (cutPair s.2.1 s.2.2.1 s.2.2.2)).sum +
  ((blocks s.1).map (blockPair s.1 s.2.1 s.2.2.1)).sum

theorem zswap (L : List (ℚ × List (ℕ × ℚ))) (u v : ℕ) : zval L u v = zval L v u := by
  unfold zval
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [mul_comm (pval q.2 u) (pval q.2 v)]

theorem merge {α : Type} (l : List α) (key : α → Bool) (f g h : α → ℚ)
    (e : ∀ x ∈ l, f x + g x = if key x then h x else 0) :
    (l.map f).sum + (l.map g).sum = ((l.filter key).map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he := e a (by simp)
    have ht := ih (fun x hx => e x (List.mem_cons_of_mem _ hx))
    cases hk : key a <;> simp [hk] at he ⊢ <;> linarith only [he,ht]

theorem front (r : ℕ) (σ : P) :
    subMask 7 (fun i => i.val) (permN 9 r σ) = root r σ := by
  let f : Fin 7 → Fin 9 := Fin.castLE (by decide)
  have hf : Function.Injective f := by
    intro a b h
    have h' : (f a).val = (f b).val := congrArg Fin.val h
    exact Fin.ext h'
  exact subMask_permN r σ f hf

theorem root_eq (r : ℕ) (σ : P) :
    permN 9 r σ % 2^cC 7 = root r σ := by
  unfold permN root
  rw [maskC_mod 9 7 (by decide)]

theorem cell_eq (r : ℕ) (σ : P) (a : Fin 9) (ha : 7 ≤ a.val) :
    cellM 7 a.val (permN 9 r σ) = cell r σ a := by
  unfold cellM cell
  refine congrArg bitsToNat ?_
  refine List.map_congr_left fun i _ => ?_
  exact adjC_permN r σ (i := Fin.castLE (by decide : 7 ≤ 9) i) (j := a)
    (by intro h; have h' : i.val = a.val := congrArg (fun z : Fin 9 => z.val) h; omega)

theorem sub_first (m : ℕ) :
    subMask (7+1) (fun i => i.val) m =
    subMask 7 (fun i => i.val) m + 2^21*cellM 7 7 m := by
  unfold subMask
  rw [maskC_succ 7]
  rfl

theorem sub_second (m : ℕ) :
    subMask (7+1) (half2 7 1) m =
    subMask 7 (fun i => i.val) m + 2^21*cellM 7 8 m := by
  have keep (i : Fin 7) : half2 7 1 i.castSucc = i.val := by
    unfold half2
    exact ite_eq_left i.isLt
  have last : half2 7 1 (Fin.last 7) = 8 := by decide
  unfold subMask
  rw [maskC_succ 7]
  simp only [keep,last]
  rfl

def Matches (m k a b : ℕ) (e : Bool) :=
  m % 2^cC 7 = k ∧ subMask 7 (fun i => i.val) m = k ∧
  cellM 7 7 m = a ∧ cellM 7 8 m = b ∧ adjC m 7 8 = e

theorem pair_eval {m n k a b : ℕ} {e : Bool} (hm : Matches m k a b e)
    (hn : Matches n k b a e) : top m + top n = value (k,a,b,e) := by
  obtain ⟨rm,sm,am,bm,em⟩ := hm
  obtain ⟨rn,sn,bn,an,en⟩ := hn
  unfold top part value cuts blocks
  rw [add_add_add_comm]
  apply congrArg₂ (· + ·)
  · apply merge
    intro q hq
    have hr : q.1 = 7 := eq_of_beq (List.mem_filter.mp hq).2
    change cutT q m + cutT q n = if (k == q.2.rkey) then cutPair a b e q else 0
    unfold cutT rowV
    rw [hr,rm,rn]
    by_cases h : k = q.2.rkey
    · simp only [h,beq_self_eq_true,ite_true,am,bm,em,bn,an,en,cutPair,LnQ]
      ring
    · simp [h]
  · apply merge
    intro s hs
    have hr : s.1 = 7 := eq_of_beq (List.mem_filter.mp hs).2
    have hw : s.2.1 = 1 :=
      (of_decide_eq_true (List.all_eq_true.mp top_widths s (List.mem_filter.mp hs).1)) hr
    change evSq s m + evSq s n = if (k == s.2.2.1) then blockPair k a b s else 0
    unfold evSq sqT
    rw [hr,hw,rm,rn]
    by_cases h : k = s.2.2.1
    · simp only [h,beq_self_eq_true,ite_true,sub_first,sub_second,sm,sn,am,bm,bn,an,blockPair]
      rw [zswap s.2.2.2 (s.2.2.1 + 2^21*b) (s.2.2.1 + 2^21*a)]
      ring
    · simp [h]

theorem matches_run (r : ℕ) (σ : P) :
    Matches (permN 9 r σ) (root r σ) (cell r σ 7) (cell r σ 8) (adjC r (σ 7) (σ 8)) :=
  ⟨root_eq r σ,front r σ,cell_eq r σ 7 (by decide),cell_eq r σ 8 (by decide),
    adjC_permN r σ (i:=7) (j:=8) (by decide)⟩

attribute [local irreducible] permN maskC adjC cellM bitsToNat Matches

theorem matches_flip (r : ℕ) (σ : P) :
    Matches (permN 9 r ⇑(σ * Equiv.swap (7 : Fin 9) 8 : P)) (root r σ) (cell r σ 8) (cell r σ 7)
      (adjC r (σ 7) (σ 8)) := by
  have keep : ∀ i : Fin 7, Equiv.swap (7 : Fin 9) 8 (Fin.castLE (by decide : 7 ≤ 9) i) =
      Fin.castLE (by decide : 7 ≤ 9) i := by decide
  have h := matches_run r (σ * Equiv.swap 7 8)
  simp only [root,cell,Equiv.Perm.mul_apply,keep,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  rw [adjC_comm r (σ 8) (σ 7)] at h
  exact h

theorem pair_value (r : ℕ) (σ : P) :
    run r top σ + run r top (σ * Equiv.swap 7 8) = value (signature r σ) := by
  unfold signature E128.L30.run
  rcases le_total (cell r σ 7) (cell r σ 8) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact pair_eval (matches_run r σ) (matches_flip r σ)
  · rw [min_eq_right h,max_eq_left h,add_comm]
    exact pair_eval (matches_flip r σ) (matches_run r σ)

theorem top_iff (x : Row) : TopBound x ↔
    (x.a : ℚ) ≤ scale * ∑ σ : P with σ 7 < σ 8, value (signature x.mask σ) := by
  unfold TopBound two
  simp_rw [pair_value]

#print axioms top_widths
#print axioms pair_value
#print axioms top_iff
#check top_iff
end
end E128.L33Top
