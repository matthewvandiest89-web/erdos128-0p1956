import L55FiveKeys
import L55FiveTotals

/- The actual representatives are obtained from the distinct first-pair
   leaders and single-pair rank tests. No image of the full square is
   needed in the numerical conditions of the final theorem. -/
namespace E128.L55Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five Finset
open E128.L38Template (H5)
open E128.L38Final (fiveSum mass)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

variable {D : ℕ → Layout}

def leaders (k : ℕ) (d : Layout) := (pairs k).toFinset.image (lead d)

def slice (k : ℕ) (d : Layout) : Finset Sig :=
  (leaders k d).biUnion fun a =>
    ((pairs k).toFinset.filter fun b => d.rank a ≤ d.rank b).image fun b => (k,a,b)

def compact (D : ℕ → Layout) := labels.toFinset.biUnion fun k => slice k (D k)

attribute [local irreducible] roots labels pairs sourceKeys
theorem rep_iff (h : Checked D) (k : ℕ) (a b : Pair) :
    (k,a,b) ∈ reps D ↔ k ∈ labels ∧ a ∈ leaders k (D k) ∧
      b ∈ pairs k ∧ (D k).rank a ≤ (D k).rank b := by
  constructor
  · intro ht
    obtain ⟨hk,_,hb,he⟩ := rep_valid h ht
    refine ⟨(labels_iff k).mp hk,?_,hb,he⟩
    obtain ⟨⟨j,p,q⟩,hs,hh⟩ := mem_image.mp ht
    have hj : j = k := congrArg Prod.fst hh
    subst j
    obtain ⟨_,hp,hq⟩ := source_iff.mp hs
    have ho : (organize (D k) p q).1 = a := congrArg (fun u : Sig => u.2.1) hh
    unfold organize at ho
    split at ho
    · exact mem_image.mpr ⟨q,List.mem_toFinset.mpr hq,ho⟩
    · exact mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,ho⟩
  · rintro ⟨hk,ha,hb,hord⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have hroot := (labels_iff k).mpr hk
    have hp' := List.mem_toFinset.mp hp
    have hg := (h k hroot).certified p hp'
    let q := ((D k).choose p).back b
    have hq : q ∈ pairs k := hg.returns b hb
    have he : ((D k).choose p).send q = b := hg.redo b hb
    have ha' : (D k).rank (lead (D k) p) = (D k).rank p := hg.preserves p hp'
    have hb' : (D k).rank b = (D k).rank q := (congrArg (D k).rank he.symm).trans (hg.preserves q hq)
    rw [ha',hb'] at hord
    refine mem_image.mpr ⟨(k,p,q),source_iff.mpr ⟨hroot,hp',hq⟩,?_⟩
    change (k,organize (D k) p q) = _
    rw [organize,if_neg (not_lt.mpr hord),run,he]

theorem compact_eq (h : Checked D) : compact D = reps D := by
  ext s
  rcases s with ⟨k,a,b⟩
  rw [compact,mem_biUnion,rep_iff h]
  constructor
  · rintro ⟨j,hj,hs⟩
    obtain ⟨u,hu,ht⟩ := mem_biUnion.mp hs
    obtain ⟨v,hv,he⟩ := mem_image.mp ht
    change (j,u,v) = (k,a,b) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    obtain ⟨hb,hord⟩ := mem_filter.mp hv
    exact ⟨List.mem_toFinset.mp hj,hu,List.mem_toFinset.mp hb,hord⟩
  · rintro ⟨hk,ha,hb,hord⟩
    exact ⟨k,List.mem_toFinset.mpr hk,mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨b,mem_filter.mpr ⟨List.mem_toFinset.mpr hb,hord⟩,rfl⟩⟩⟩

theorem hf_compact (h : Checked D) (z : Sig → ℤ)
    (hz : ∀ t ∈ compact D, (z t : ℚ) ≤ (H5 : ℚ)*orientationSum D t)
    (hc : ∀ x ∈ table, 0 ≤ weighted x.mask (compact D) (amount D z x.c)) :
    ∀ x ∈ table, (x.c : ℚ)*mass x.mask ≤ 25000000*fiveSum x.mask := by
  rw [compact_eq h] at hz hc
  exact hf_by_layout h z hz hc

#print axioms rep_iff
#print axioms compact_eq
#print axioms hf_compact
end
end E128.L55Five
