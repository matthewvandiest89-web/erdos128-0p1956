import L78TopRound
import L46OddTotals

/- Heterogeneous row certificates. A filed signature may use the older
   exact-scale reader, or a coarse signed lower bound. Only the keys of
   this particular row need witnesses. -/
namespace E128.L78Top
open E128.L27 E128.L33Top E128.L46Odd
open E128.L30 (Row table)
open E128.L33 (TopCert)
open E128.L42Cut (Entry restore)
open E128.L38Top (weighted H7 filed filed_routing ratioCert row_mem r9_valid)
open E128.L38Final (mass exact_mass)
open E128.L36Top (pool)
open Finset
noncomputable section
set_option maxHeartbeats 650000

def Supplied (z : List Entry) (s : Sig) (v : ℤ) : Prop :=
  (∃ d : Block7, Active7 s.1 d ∧ v = score7 d s) ∨
  (∃ d : Chart, Valid z s.1 d ∧
    v = divisor * rounded d s.1 s.2.1 s.2.2.1 s.2.2.2)

private theorem convert_small {v : ℤ} {q : ℚ} (h : (v : ℚ) ≤ (scale : ℚ)*q) :
    ((divisor*v : ℤ) : ℚ) ≤ (H7 : ℚ)*q := by
  have hp : (0 : ℚ) ≤ (divisor : ℚ) := by exact_mod_cast pos.le
  have hh : (divisor : ℚ)*(scale : ℚ) = (H7 : ℚ) := by exact_mod_cast scales
  rw [Int.cast_mul,← hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp

private theorem target_eq : (targetScale : ℚ) = (H7 : ℚ) := by
  norm_num [targetScale,H7]

attribute [local irreducible] pool filed weighted table mass rows220b
  autCount score7 value rounded H7
theorem supplied_le {z : List Entry} (hz : project7 rows220b = z.map restore)
    {s : Sig} {v : ℤ} (hs : s ∈ pool) (h : Supplied z s v) :
    (v : ℚ) ≤ (targetScale : ℚ) * value s := by
  rw [target_eq]
  rw [← stream7_pool,List.mem_toFinset] at hs
  obtain ⟨k,_,ht⟩ := List.mem_flatMap.mp hs
  obtain ⟨hk,ha,hb⟩ := origin_walk ht
  rcases s with ⟨j,a,b,e⟩
  change j = k at hk
  subst j
  rcases h with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact hd _ ha _ hb e
  · exact convert_small (rounded_le hz hd ha hb e)

def row_cert {z : List Entry} (hz : project7 rows220b = z.map restore)
    (x : Row) (hx : x ∈ table) (lo : Sig → ℤ)
    (hl : ∀ s ∈ filed x.mask, Supplied z s (lo s))
    (hnum : x.a * mass x.mask * (targetScale : ℤ) ≤
        50000000 * weighted (filed x.mask) lo) : TopCert x := by
  have hr := row_mem hx
  obtain ⟨ht,hn⟩ := r9_valid hr
  refine ratioCert filed_routing x hr ht hn (mass x.mask) (exact_mass _ hr)
    lo targetScale (by decide +kernel) ?_ hnum
  intro s hs
  have h := hl s hs
  unfold filed at hs
  exact supplied_le hz (mem_filter.mp hs).1 h

#print axioms supplied_le
#print axioms row_cert
end
end E128.L78Top
