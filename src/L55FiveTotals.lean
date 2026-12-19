import L55FiveGroups

/- Finset equalities are proved on abstract inputs. This avoids
   definitional comparison of the entire finite source of signatures. -/
namespace E128.L55Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five Finset
open E128.L38Template (H5)
open E128.L38Final (fiveSum mass)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

variable {D : ℕ → Layout} {t : Sig}

theorem line_injective (D : ℕ → Layout) (t : Sig) : Function.Injective (line D t) :=
  fun _ _ he => congrArg (fun s : Sig => s.2.1) he

theorem swap_injective : Function.Injective exchange :=
  fun _ _ he => congrArg exchange he

def spanSize (D : ℕ → Layout) (t : Sig) :=
  if firstRank D t < secondRank D t then 2*(fan D t).card else (fan D t).card

def signedLine (D : ℕ → Layout) (t : Sig) (p : Pair) : ℚ :=
  let s := line D t p
  val s + if firstRank D t < secondRank D t then val (exchange s) else 0

def orientationSum (D : ℕ → Layout) (t : Sig) :=
  ∑ p ∈ fan D t, signedLine D t p

def amount (D : ℕ → Layout) (z : Sig → ℤ) (c : ℤ) (t : Sig) :=
  z t - correction*c*((spanSize D t : ℤ)*fee t.1)

private theorem pair_card (A : Finset Pair) (f : Pair → Sig) (g : Sig → Sig)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (P : Prop) [Decidable P]
    (hd : P → Disjoint (A.image f) ((A.image f).image g)) :
    (A.image f ∪ (if P then (A.image f).image g else ∅)).card =
      if P then 2*A.card else A.card := by
  by_cases hp : P
  · rw [ite_eq_left hp,ite_eq_left hp,card_union_of_disjoint (hd hp),
      card_image_of_injective _ hg,card_image_of_injective _ hf,two_mul]
  · rw [ite_eq_right hp,ite_eq_right hp,union_empty,card_image_of_injective _ hf]

private theorem pair_sum (A : Finset Pair) (f : Pair → Sig) (g : Sig → Sig)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (P : Prop) [Decidable P] (v : Sig → ℚ)
    (hd : P → Disjoint (A.image f) ((A.image f).image g)) :
    (∑ s ∈ A.image f ∪ (if P then (A.image f).image g else ∅), v s) =
      ∑ a ∈ A, (v (f a) + if P then v (g (f a)) else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp,sum_union (hd hp),sum_image hg.injOn]
    rw [sum_image hf.injOn,sum_image hf.injOn]
    simp only [ite_eq_left hp,sum_add_distrib]
  · rw [ite_eq_right hp,union_empty,sum_image hf.injOn]
    simp only [ite_eq_right hp,add_zero]

attribute [local irreducible] E128.L33Five.val fan firstRank secondRank
  table sourceKeys pool reps groups rep bits weight mass fiveSum fee

theorem group_size (h : Checked D) (ht : t ∈ reps D) :
    (groups (rep D) t).card = spanSize D t := by
  rw [packet (t:=t) h ht,spanSize]
  exact pair_card (fan D t) (line D t) exchange (line_injective D t) swap_injective
    (firstRank D t < secondRank D t) (separate (t:=t) h ht)

theorem group_sum (h : Checked D) (ht : t ∈ reps D) :
    (∑ s ∈ groups (rep D) t, val s) = orientationSum D t := by
  rw [packet (t:=t) h ht,orientationSum]
  exact pair_sum (fan D t) (line D t) exchange (line_injective D t) swap_injective
    (firstRank D t < secondRank D t) E128.L33Five.val (separate (t:=t) h ht)

private theorem weighted_congr (r : ℕ) (R : Finset Sig) (u v : Sig → ℤ)
    (e : ∀ t ∈ R, u t = v t) : weighted r R u = weighted r R v := by
  unfold weighted
  refine sum_congr rfl fun t ht => ?_
  rw [e t ht]

attribute [local irreducible] weighted E128.L54Five.residual amount rate
theorem hf_by_layout (h : Checked D) (z : Sig → ℤ)
    (hz : ∀ t ∈ reps D, (z t : ℚ) ≤ (H5 : ℚ)*orientationSum D t)
    (hc : ∀ x ∈ table, 0 ≤ weighted x.mask (reps D) (amount D z x.c)) :
    ∀ x ∈ table, (x.c : ℚ)*mass x.mask ≤ 25000000*fiveSum x.mask := by
  refine hf_of_sums (R:=reps D) (rep:=rep D) (planned h) z ?_ ?_
  · intro t ht
    rw [group_sum (t:=t) h ht]
    exact hz t ht
  · intro x hx
    have he := weighted_congr x.mask (reps D) (E128.L54Five.residual (rep D) z x.c)
        (amount D z x.c) (by
      intro t ht
      rw [E128.L54Five.residual,rate,group_size (t:=t) h ht,amount])
    rw [he]
    exact hc x hx

#print axioms group_size
#print axioms group_sum
#print axioms hf_by_layout
end
end E128.L55Five
