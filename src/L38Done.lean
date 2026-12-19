import L38End
import L38BaseTotals

/-! Exact rational statements after eliminating the two-root obligation.
    No rounding, external orbit orders or supplied histogram required. -/
namespace E128.L38Final
open E128.L30 E128.L29 E128.L33 E128.L38Join E128.L38Base Finset
open E128.L33Top (autCount)
open E128.L38Top (row_mem r9_valid)
open E128.Eight (permN)
noncomputable section
universe u
set_option maxHeartbeats 550000
set_option maxRecDepth 100000

attribute [local irreducible] R9 table autCount permN E128.L35.free9 mass
  E128.L33Five.val E128.L33Top.value E128.L33Top.signature E128.L33Five.key
  E128.L38Top.filed E128.L38Five.byRow E128.L38Five.bits E128.L27B.GeneralBound
  TopBound FiveBound BaseBound

def sevenSum (r : ℕ) : ℚ := ∑ s ∈ E128.L38Top.filed r,
    (E128.L38Top.weight s : ℚ) * E128.L33Top.value s

def fiveSum (r : ℕ) : ℚ := ∑ s ∈ E128.L38Five.byRow r,
    ((E128.L38Five.bits r s).card : ℚ) * (E128.L38Five.weight s : ℚ) * E128.L33Five.val s

theorem hist_rat {I K : Type} [DecidableEq K] (s : Finset I) (f : I → K) (ks : Finset K)
    (v : K → ℚ) (w : K → ℕ) (t a : ℕ)
    (om : ∀ i ∈ s, f i ∉ ks → v (f i) = 0)
    (eq : ∀ k ∈ ks, t * hit s f k = a*w k) :
    (t : ℚ) * ∑ i ∈ s, v (f i) = (a : ℚ) * ∑ k ∈ ks, (w k : ℚ) * v k := by
  have he : ∑ k ∈ ks, (hit s f k : ℚ)*v k = ∑ i ∈ s, v (f i) := by
    calc
      _ = ∑ k ∈ ks, ∑ i ∈ s, if f i = k then v k else 0 := by
          refine sum_congr rfl fun k _ => ?_
          rw [hit,← sum_filter,sum_const,nsmul_eq_mul]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun i hi => ?_
          rw [sum_ite_eq]
          split
          · rfl
          · rename_i h
            exact (om i hi h).symm
  rw [← he,mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h : (t : ℚ) * hit s f k = (a : ℚ)*w k := by exact_mod_cast eq k hk
  rw [← mul_assoc,h,mul_assoc]

theorem seven_eq {r : ℕ} (hr : r ∈ R9) :
    2 * ∑ σ ∈ topDomain, E128.L33Top.value (E128.L33Top.signature r σ) =
    (autCount r : ℚ) * sevenSum r := by
  obtain ⟨ht,hn⟩ := r9_valid hr
  refine hist_rat topDomain (E128.L33Top.signature r) (E128.L38Top.filed r) E128.L33Top.value
    E128.L38Top.weight 2 (autCount r)
    (fun σ _ h => E128.L36Top.omitted E128.L38Top.filed_routing hr ht σ h) ?_
  intro s hs
  have hh := E128.L38Top.hit_order E128.L38Top.filed_routing hr ht hn hs
  have h : E128.L33Top.mult s * E128.L38Top.weight s = 2 := by
    unfold E128.L33Top.mult E128.L38Top.weight
    split <;> decide
  rw [← hh,mul_assoc,h,mul_comm]

theorem five_eq {r : ℕ} (hr : r ∈ R9) :
    4 * ∑ σ ∈ fiveDomain, E128.L33Five.val (E128.L33Five.key (permN 9 r σ)) =
    (autCount r : ℚ) * fiveSum r := by
  obtain ⟨ht,hn⟩ := r9_valid hr
  have h := hist_rat fiveDomain (fun σ => E128.L33Five.key (permN 9 r σ))
    (E128.L38Five.byRow r) E128.L33Five.val
    (fun s => (E128.L38Five.bits r s).card * E128.L38Five.weight s) 4 (autCount r)
    (fun _ hs h => E128.L38Five.omitted E128.L38Five.routed hr ht hn hs h)
    (fun s hs => E128.L38Five.hit_order hr ht hn (E128.L38Five.routed.stored r s hs))
  simpa only [fiveSum,Nat.cast_ofNat,Nat.cast_mul] using h

theorem raw_bound {r : ℕ} (hr : r ∈ R9) {p S t c : ℚ} (ht : t*c=100000000)
    (eq : t*p=(autCount r : ℚ)*S) (x : ℤ)
    (ok : (x : ℚ)*mass r ≤ c*S) : (x : ℚ) ≤ scale*p := by
  have hm : (autCount r : ℚ) * (mass r : ℚ) = 362880 := by exact_mod_cast exact_mass r hr
  have h := mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg (α:=ℚ) (autCount r))
  unfold scale
  linarith only [h,congrArg (fun z : ℚ => z*(x:ℚ)) hm,
    congrArg (fun z : ℚ => z*c) eq,congrArg (fun z : ℚ => z*p) ht]

theorem four_checks
    (ht : ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask)
    (hf : ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask)
    (h4 : Need table4 fourTerm) (h6 : Need table6 sixTerm) :
    E128.L27B.GeneralBound.{u} (1956/10000) := by
  refine gb_01956_of_table ?_ (base_of_bounds8 (E128.L38Project.bounds_of_two h4 h6)) ?_
  · intro x hx
    by_cases h : x.a=0
    · exact E128.L36Top.zero_top x hx h
    apply (E128.L33Top.top_iff x).mpr
    exact raw_bound (row_mem hx) (t:=2) (c:=50000000) (by norm_num)
      (seven_eq (row_mem hx)) _ (ht x hx h)
  · intro x hx
    apply (E128.L33Five.five_iff x).mpr
    exact raw_bound (row_mem hx) (t:=4) (c:=25000000) (by norm_num)
      (five_eq (row_mem hx)) _ (hf x hx)

#print axioms seven_eq
#print axioms five_eq
#print axioms four_checks
#check four_checks
end
end E128.L38Final
