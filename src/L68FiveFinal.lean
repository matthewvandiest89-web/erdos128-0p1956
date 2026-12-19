import L68FivePacked
import L68FiveDigits
import L61FiveAll

/- The explicit candidate at the actual World layout. It remains to
   bind the integer matrices to their input data and to prove the
   norm and packed identity for the list of representatives. -/
namespace E128.L68Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L55Five
open E128.L38Final (fiveSum mass)
open E128.L46Odd (slot9)
open Finset
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 100000

attribute [local irreducible] World.data table R9 compact sourceKeys
  score together deposit route Digits.value Digits.base Digits.offset
  slot9 fiveSum mass E128.L33Top.autCount

def normGoal (v : Matrices) : Prop :=
  16 * (∑ t ∈ compact World.data, |deposit (together World.data v) t|) < Digits.offset

def identityGoal (v : Matrices) : Prop :=
  (∑ t ∈ compact World.data, deposit (together World.data v) t * route Digits.base t) =
    E128.L38Outer.code Digits.base 1897 Digits.value

variable {v : Matrices}

theorem actual_record (hn : normGoal v) (he : identityGoal v) :
    Record (compact World.data) (together World.data v)
      Digits.value Digits.base Digits.offset :=
  ⟨Digits.positive,Digits.room,hn,fun i _ => Digits.bounds i,he⟩

theorem actual_hf (hv : Certified v) (hn : normGoal v) (he : identityGoal v) :
    ∀ x ∈ table, (x.c : ℚ) * mass x.mask ≤ 25000000 * fiveSum x.mask :=
  hf_packed World.checked hv (actual_record hn he) Digits.all_pass

theorem actual_mass (hn : normGoal v) (he : identityGoal v) :
    ∀ r ∈ R9, (E128.L33Top.autCount r : ℤ) * (Digits.value (slot9 r) % 524288) = 362880 :=
  shared_mass World.checked (actual_record hn he)

#print axioms actual_record
#print axioms actual_hf
#print axioms actual_mass
end
end E128.L68Five
