import L100FiveWord
import L68FiveBound

/- Partition the exact source first by key, then by the first leader.
   No permutation invariance of individual matrix entries is assumed. -/
namespace E128.L100Five
open E128.L33Five (Sig Pair)
open E128.L38Five (pairs)
open E128.L55Five
open E128.L68Five (Matrices identityGoal deposit route)
open Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def partValue (v : Matrices) (t : Sig) :=
  deposit (E128.L68Five.together World.data v) t * route E128.L68Five.Digits.base t

def contribution (v : Matrices) (k : ℕ) :=
  ∑ t ∈ slice k (World.data k), partValue v t

def tailPairs (k : ℕ) (a : Pair) :=
  (pairs k).toFinset.filter fun b => (World.data k).rank a ≤ (World.data k).rank b

def leaderValue (v : Matrices) (k : ℕ) (a : Pair) :=
  ∑ b ∈ tailPairs k a, partValue v (k,a,b)

attribute [local irreducible] World.data labels pairs leaders partValue

private theorem home {k : ℕ} {t : Sig} (h : t ∈ slice k (World.data k)) :
    t.1 = k := by
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  rfl

theorem by_key (v : Matrices) :
    (∑ t ∈ compact World.data, partValue v t) =
      ∑ k ∈ labels.toFinset, contribution v k := by
  unfold compact contribution
  apply Finset.sum_biUnion
  intro i _ j _ hne
  refine disjoint_left.mpr ?_
  intro t hi hj
  exact hne ((home hi).symm.trans (home hj))

private theorem first_coord {k : ℕ} {a : Pair} {t : Sig}
    (h : t ∈ (tailPairs k a).image (fun b => (k,a,b))) : t.2.1 = a := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp h
  rfl

theorem by_leader (v : Matrices) (k : ℕ) :
    contribution v k = ∑ a ∈ leaders k (World.data k), leaderValue v k a := by
  let f := fun a => (tailPairs k a).image (fun b => (k,a,b))
  have hd : (↑(leaders k (World.data k)) : Set Pair).PairwiseDisjoint f := by
    intro i _ j _ hne
    refine disjoint_left.mpr ?_
    intro t hi hj
    exact hne ((first_coord hi).symm.trans (first_coord hj))
  change (∑ t ∈ (leaders k (World.data k)).biUnion f, partValue v t) = _
  rw [Finset.sum_biUnion hd]
  refine sum_congr rfl fun a _ => ?_
  unfold f leaderValue
  rw [Finset.sum_image]
  intro b _ c _ he
  exact congrArg (fun t : Sig => t.2.2) he

attribute [local irreducible] compact contribution word

theorem split_identity (v : Matrices) :
    identityGoal v ↔ (∑ k ∈ labels.toFinset, contribution v k) = word := by
  simp only [identityGoal,rhs,← by_key,partValue]

theorem assemble (v : Matrices) (targets : ℕ → ℤ)
    (ht : ∀ k ∈ labels, contribution v k = targets k)
    (hs : (labels.map targets).sum = word) : identityGoal v := by
  have hn : labels.Nodup := by decide +kernel
  rw [split_identity]
  calc
    _ = ∑ k ∈ labels.toFinset, targets k :=
      sum_congr rfl fun k hk => ht k (List.mem_toFinset.mp hk)
    _ = word := by rw [List.sum_toFinset _ hn,hs]

#print axioms by_key
#print axioms by_leader
#print axioms split_identity
#print axioms assemble
end
end E128.L100Five
