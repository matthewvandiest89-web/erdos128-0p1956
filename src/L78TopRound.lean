import L78TopGram
import L38Done

/- The original Gram vectors are decoded once. Checking rounded cells
   needs integer squares and signs only. Each cut value is floored on
   the small scale before summation. -/
namespace E128.L78Top
open E128.L27 E128.L29 E128.L33Top E128.L46Odd
open E128.L38Base (decode dotZ)
open E128.L42Cut (Entry restore evalZ selected projected stripped)
open E128.L38Top (F7 V7 H7 block_scaled)
open E128.L41Base (H6)
noncomputable section
set_option maxHeartbeats 650000

def lowerCut (z : List Entry) (a b : ℕ) (e : Bool) :=
  (z.map fun v => evalZ a b e v / (multiplier*divisor)).sum

theorem floor_sum (z : List Entry) (a b : ℕ) (e : Bool) :
    multiplier*divisor*lowerCut z a b e ≤ (z.map (evalZ a b e)).sum := by
  induction z with
  | nil => simp [lowerCut]
  | cons q z ih =>
    have hp : (0 : ℤ) < multiplier*divisor := by decide +kernel
    have hc : multiplier*divisor*(evalZ a b e q / (multiplier*divisor)) ≤ evalZ a b e q := by
      rw [mul_comm]
      exact Int.ediv_mul_le _ hp.ne'
    simp only [lowerCut,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    exact add_le_add hc ih

structure Chart where
  idx : ℕ → ℕ
  l : List Vector
  cuts : List Entry

def rounded (d : Chart) (k a b : ℕ) (e : Bool) :=
  lowerCut d.cuts a b e +
    lowerGram d.l (d.idx (k + 2^21*a)) (d.idx (k + 2^21*b))

structure Valid (z : List Entry) (k : ℕ) (d : Chart) : Prop where
  restoreGram : source7 k =
    decode (support7 k) d.idx F7 V7 (d.l.map Prod.fst)
  restoreCut : d.cuts = selected k z
  close : ∀ a ∈ E128.Eight.I7 k, ∀ q ∈ d.l, atPoint q (d.idx (k + 2^21*a))

attribute [local irreducible] gram7 source7 support7 dotZ selected lowerGram
  lowerCut rows220b multiplier divisor scale H6 H7 cuts blocks value

private theorem scale_down {u v : ℤ} {A : ℚ}
    (hu : multiplier*divisor*u ≤ v)
    (hv : (v : ℚ) = (H6 : ℚ)*A) :
    (u : ℚ) ≤ (scale : ℚ)*A := by
  have hp : (0 : ℤ) < multiplier*divisor := by decide +kernel
  have hx : (0 : ℚ) < ((multiplier*divisor : ℤ) : ℚ) := by exact_mod_cast hp
  have he : H6 = multiplier*divisor*(scale : ℤ) := by
    rw [mul_assoc,scales,enlarge]
  apply le_of_mul_le_mul_left _ hx
  have hs : ((multiplier*divisor : ℤ) : ℚ)*(scale : ℚ) = (H6 : ℚ) := by
    exact_mod_cast he.symm
  rw [← Int.cast_mul,← mul_assoc,hs,← hv]
  exact_mod_cast hu

theorem rounded_le {z : List Entry} (hz : project7 rows220b = z.map restore)
    {k a b : ℕ} {d : Chart} (hd : Valid z k d)
    (ha : a ∈ E128.Eight.I7 k) (hb : b ∈ E128.Eight.I7 k) (e : Bool) :
    (rounded d k a b e : ℚ) ≤ (scale : ℚ)*value (k,a,b,e) := by
  let i := d.idx (k + 2^21*a)
  let j := d.idx (k + 2^21*b)
  let g := -2 * dotZ (d.l.map Prod.fst) i j
  have hg : (g : ℚ) = (H7 : ℚ)*gram7 k a b := by
    rw [gram7_eq]
    exact block_scaled (support7 k) (support7_nodup k) d.idx F7 V7 H7
      E128.L38Top.scales.2.1 E128.L38Top.scales.2.2.1 (d.l.map Prod.fst)
      (7,1,k,source7 k) hd.restoreGram
      (supported7 _ _ (E128.Eight.mem_I7 ha).1)
      (supported7 _ _ (E128.Eight.mem_I7 hb).1)
  have hc : divisor * lowerGram d.l i j ≤ g := gram_lower (hd.close a ha) (hd.close b hb)
  refine scale_down (v := (d.cuts.map (evalZ a b e)).sum + multiplier*g) ?_ ?_
  · rw [rounded,mul_add]
    refine add_le_add (floor_sum _ _ _ _) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by decide +kernel : (0 : ℤ) ≤ multiplier)
  · rw [hd.restoreCut,Int.cast_add,projected,← hz,Int.cast_mul,hg,← mul_assoc,
        ← Int.cast_mul multiplier H7,← enlarge]
    unfold project7
    rw [stripped,← mul_add]
    unfold value cuts gram7 E128.L29.cutRows
    rfl

#print axioms floor_sum
#print axioms rounded_le
end
end E128.L78Top
