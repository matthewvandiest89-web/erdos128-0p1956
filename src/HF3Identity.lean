import HF3Key0
import HF3Key1
import HF3Key3
import HF3Key11
import HF3Key12
import HF3Key13
import HF3Key30
import HF3Key75
import HF3Key76
import HF3Key77
import HF3Key86
import HF3Key94
import HF3Key222
import HF3Key236

/- hf: the single remaining identity `identityGoal bank` (E128.L68Five), from the 14 key values. -/
namespace E128.HF3
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def targets (k : ℕ) : ℤ :=
  if k = 0 then fromWindows K0.zs K0.z29 else
  if k = 1 then fromWindows K1.zs K1.z29 else
  if k = 3 then fromWindows K3.zs K3.z29 else
  if k = 11 then fromWindows K11.zs K11.z29 else
  if k = 12 then fromWindows K12.zs K12.z29 else
  if k = 13 then fromWindows K13.zs K13.z29 else
  if k = 30 then fromWindows K30.zs K30.z29 else
  if k = 75 then fromWindows K75.zs K75.z29 else
  if k = 76 then fromWindows K76.zs K76.z29 else
  if k = 77 then fromWindows K77.zs K77.z29 else
  if k = 86 then fromWindows K86.zs K86.z29 else
  if k = 94 then fromWindows K94.zs K94.z29 else
  if k = 222 then fromWindows K222.zs K222.z29 else
  if k = 236 then fromWindows K236.zs K236.z29 else
  0

theorem mem_none {P : ℕ → Prop} : ∀ k ∈ ([] : List ℕ), P k :=
  fun _ h => absurd h List.not_mem_nil

theorem mem_step {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (ha : P a) (hl : ∀ k ∈ l, P k) :
    ∀ k ∈ a :: l, P k := by
  intro k hk
  rcases List.mem_cons.mp hk with h | h
  · subst h
    exact ha
  · exact hl k h

theorem per_key : ∀ k ∈ E128.L55Five.labels,
    E128.L100Five.contribution E128.L68Five.bank k = targets k :=
  mem_step (P := fun k => E128.L100Five.contribution E128.L68Five.bank k = targets k)
    (K0.value.trans (by decide +kernel))
    (mem_step (K1.value.trans (by decide +kernel))
    (mem_step (K3.value.trans (by decide +kernel))
    (mem_step (K11.value.trans (by decide +kernel))
    (mem_step (K12.value.trans (by decide +kernel))
    (mem_step (K13.value.trans (by decide +kernel))
    (mem_step (K30.value.trans (by decide +kernel))
    (mem_step (K75.value.trans (by decide +kernel))
    (mem_step (K76.value.trans (by decide +kernel))
    (mem_step (K77.value.trans (by decide +kernel))
    (mem_step (K86.value.trans (by decide +kernel))
    (mem_step (K94.value.trans (by decide +kernel))
    (mem_step (K222.value.trans (by decide +kernel))
    (mem_step (K236.value.trans (by decide +kernel))
    (mem_none))))))))))))))

theorem total : (E128.L55Five.labels.map targets).sum = E128.L100Five.word := by decide +kernel

theorem identity : E128.L68Five.identityGoal E128.L68Five.bank :=
  E128.L100Five.assemble E128.L68Five.bank targets per_key total

#print axioms identity
#check @identity
end
end E128.HF3
