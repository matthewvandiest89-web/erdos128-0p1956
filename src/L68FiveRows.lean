import L55FiveCompact
import L56FivePackets

/- One integer per representative combines both directed scores and the
   mass.  Its low nineteen bits recover the mass after summation.
   The numerical premise is a row check, with no rounding certificate. -/
namespace E128.L68Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five E128.L55Five
open E128.L56Five.Z (Accurate Linear IBlock IProd entry packetZ packetZ_eq H scales)
open E128.L38Final (fiveSum mass exact_mass)
open E128.L38Top (row_mem)
open Finset
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

abbrev Matrices := ℕ → Pair → Pair → ℤ

def Certified (v : Matrices) : Prop :=
  ∀ k ∈ labels, ∃ (g : ℕ → Bool) (u : ℕ → Linear) (b : List IBlock) (r : List IProd),
    Accurate k g u b r ∧ v k = entry u b r

def score (D : ℕ → Layout) (v : Matrices) (t : Sig) :=
  packetZ D (v t.1) t

def charge (D : ℕ → Layout) (t : Sig) : ℤ :=
  (spanSize D t : ℤ) * fee t.1

def together (D : ℕ → Layout) (v : Matrices) (t : Sig) : ℤ :=
  524288 * score D v t + charge D t

def passes (c w : ℤ) : Prop :=
  c * (w % 524288) * H ≤ 25000000 * (w / 524288)

instance (c w : ℤ) : Decidable (passes c w) := by
  unfold passes
  infer_instance

variable {D : ℕ → Layout} {v : Matrices} {r : ℕ}
attribute [local irreducible] table R9 roots labels sourceKeys reps compact pairs
  E128.L33Five.val bits weight fee mass fiveSum spanSize orientationSum
  E128.L33Top.autCount rate packetZ entry H

theorem score_eq (h : Checked D) (hv : Certified v) {t : Sig} (ht : t ∈ reps D) :
    (score D v t : ℚ) = (H : ℚ) * orientationSum D t := by
  rcases t with ⟨k,a,b⟩
  have hk : k ∈ labels := (labels_iff k).mp (rep_valid h ht).1
  obtain ⟨g,u,B,P,ha,he⟩ := hv k hk
  change (packetZ D (v k) (k,a,b) : ℚ) = _
  rw [he]
  exact packetZ_eq h ht ha

attribute [local irreducible] score
theorem score_sum (h : Checked D) (hv : Certified v) (hr : r ∈ R9) :
    (weighted r (compact D) (score D v) : ℚ) = (H : ℚ) * fiveSum r := by
  rw [compact_eq h,weighted,Int.cast_sum,real_groups (planned h) hr,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    score_eq h hv ht,group_sum (t:=t) h ht,mul_left_comm (H : ℚ)] <;> rfl

theorem charge_sum (h : Checked D) (hr : r ∈ R9) :
    weighted r (compact D) (charge D) = mass r := by
  rw [compact_eq h,← rate_mass (planned h) hr,weighted,weighted]
  refine sum_congr rfl fun t ht => ?_
  rw [rate,group_size (t:=t) h ht,charge]

attribute [local irreducible] charge
theorem combined_sum (h : Checked D) (v : Matrices) (hr : r ∈ R9) :
    weighted r (compact D) (together D v) =
      524288 * weighted r (compact D) (score D v) + mass r := by
  rw [← charge_sum h hr]
  unfold weighted together
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem product_bound {a m : ℤ} (ha : 0 ≤ a) (he : a * m = 362880) :
    0 < m ∧ m < 524288 := by
  have hp : 0 < m := by
    by_contra! hn
    have hu := mul_nonpos_of_nonneg_of_nonpos ha hn
    omega
  have hu : 1 ≤ a := by
    by_contra! hn
    have hz : a = 0 := by omega
    rw [hz,zero_mul] at he
    omega
  have hl := mul_le_mul_of_nonneg_right hu hp.le
  rw [one_mul,he] at hl
  omega

theorem mass_digit (hr : r ∈ R9) : 0 < mass r ∧ mass r < 524288 :=
  product_bound (Int.ofNat_nonneg _) (exact_mass r hr)

private theorem unpack (s m : ℤ) (hm : 0 < m ∧ m < 524288) :
    (524288 * s + m) % 524288 = m ∧ (524288 * s + m) / 524288 = s := by
  omega

attribute [local irreducible] weighted together
theorem read_row (h : Checked D) (v : Matrices) (hr : r ∈ R9) :
    let w := weighted r (compact D) (together D v)
    w % 524288 = mass r ∧ w / 524288 = weighted r (compact D) (score D v) := by
  dsimp only
  rw [combined_sum h v hr]
  exact unpack _ _ (mass_digit hr)

private theorem rescale {c m z : ℤ} {s : ℚ}
    (hz : (z : ℚ) = (H : ℚ) * s)
    (hc : c * m * H ≤ 25000000 * z) :
    (c : ℚ) * (m : ℚ) ≤ 25000000 * s := by
  have hh : (0 : ℤ) < H := by rw [scales.2.2]; positivity
  have hp : (0 : ℚ) < H := by exact_mod_cast hh
  have hc' : (c : ℚ) * (m : ℚ) * (H : ℚ) ≤ 25000000 * (z : ℚ) := by
    exact_mod_cast hc
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [hz] at hc'
  linarith only [hc']

theorem hf (h : Checked D) (hv : Certified v)
    (hc : ∀ x ∈ table, passes x.c (weighted x.mask (compact D) (together D v))) :
    ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask := by
  intro x hx
  have hr := row_mem hx
  have hu := read_row h v hr
  have hc' := hc x hx
  rw [passes,hu.1,hu.2] at hc'
  exact rescale (score_sum h hv hr) hc'

#print axioms score_eq
#print axioms score_sum
#print axioms charge_sum
#print axioms combined_sum
#print axioms mass_digit
#print axioms read_row
#print axioms hf
end
end E128.L68Five
