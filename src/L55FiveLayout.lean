import L54FiveRoute

/- Normalize only the first test pair. Its chosen automorphism acts on
   both pairs. Exchange the positions exactly when the second pair has
   smaller rank. Ties keep their original direction. -/
namespace E128.L55Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

structure Move where
  send : Pair → Pair
  back : Pair → Pair

structure Layout where
  rank : Pair → ℕ
  choose : Pair → Move

structure GoodMove (k : ℕ) (d : Layout) (g : Move) : Prop where
  sends : ∀ p ∈ pairs k, g.send p ∈ pairs k
  returns : ∀ p ∈ pairs k, g.back p ∈ pairs k
  undo : ∀ p ∈ pairs k, g.back (g.send p) = p
  redo : ∀ p ∈ pairs k, g.send (g.back p) = p
  preserves : ∀ p ∈ pairs k, d.rank (g.send p) = d.rank p
  transports : ∀ p ∈ pairs k, ∀ q ∈ pairs k, Related (k,p,q) (k,g.send p,g.send q)

structure Valid (k : ℕ) (d : Layout) : Prop where
  small : k < 1024
  certified : ∀ p ∈ pairs k, GoodMove k d (d.choose p)

def lead (d : Layout) (p : Pair) := (d.choose p).send p
def run (d : Layout) (p q : Pair) : Pair × Pair :=
  (lead d p,(d.choose p).send q)

def organize (d : Layout) (p q : Pair) : Pair × Pair :=
  if d.rank q < d.rank p then run d q p else run d p q

def rep (D : ℕ → Layout) (s : Sig) : Sig :=
  (s.1,organize (D s.1) s.2.1 s.2.2)

def Ordered (p : Pair) := p.1 ≤ p.2.1 ∧ p.1 < 32 ∧ p.2.1 < 32
theorem pair_bounds {k : ℕ} {p : Pair} (hp : p ∈ pairs k) : Ordered p := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hm
  have ha' : a < 32 := List.mem_range.mp (List.mem_filter.mp ha).1
  have hb' : b < 32 := List.mem_range.mp (List.mem_filter.mp hb).1
  by_cases hab : a ≤ b
  · cases e : apart a b <;> simp [hab,e] at h
    · subst p
      exact ⟨hab,ha',hb'⟩
    · rcases h with rfl | rfl <;> exact ⟨hab,ha',hb'⟩
  · simp [hab] at h

theorem pair_fixed {k : ℕ} {p : Pair} (hp : p ∈ pairs k) : sortPair p = p := by
  have h := (pair_bounds hp).1
  rw [sortPair,min_eq_left h,max_eq_right h]

theorem bounded_of {k : ℕ} {p q : Pair} (hk : k < 1024)
    (hp : p ∈ pairs k) (hq : q ∈ pairs k) : Bounded (k,p,q) :=
  ⟨hk,(pair_bounds hp).2.1,(pair_bounds hp).2.2,(pair_bounds hq).2.1,(pair_bounds hq).2.2⟩

attribute [local irreducible] roots pairs
theorem source_iff {k : ℕ} {p q : Pair} :
    (k,p,q) ∈ sourceKeys ↔ k ∈ roots ∧ p ∈ pairs k ∧ q ∈ pairs k := by
  rw [sourceKeys,mem_filter,pool,mem_biUnion]
  constructor
  · rintro ⟨⟨j,hj,h⟩,_⟩
    obtain ⟨a,ha,h'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h'
    change (j,a,b) = (k,p,q) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨hj,ha,hb⟩
  · rintro ⟨hk,hp,hq⟩
    refine ⟨⟨k,hk,List.mem_toFinset.mpr ?_⟩,?_⟩
    · exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
    · simp only [sorted,pair_fixed hp,pair_fixed hq]

def reps (D : ℕ → Layout) := sourceKeys.image (rep D)
def Checked (D : ℕ → Layout) := ∀ k ∈ roots, Valid k (D k)

theorem planned {D : ℕ → Layout} (h : Checked D) : Plan (reps D) (rep D) := by
  refine ⟨fun s hs => mem_image.mpr ⟨s,hs,rfl⟩,?_,fun _ _ => rfl⟩
  rintro ⟨k,p,q⟩ hs
  obtain ⟨hk,hp,hq⟩ := source_iff.mp hs
  change Related (k,p,q) (k,organize (D k) p q)
  unfold organize
  split
  · exact related_trans (exchange_related (bounded_of (h k hk).small hp hq))
      (((h k hk).certified q hq).transports q hq p hp)
  · exact ((h k hk).certified p hp).transports p hp q hq

theorem rep_valid {D : ℕ → Layout} (h : Checked D) {k : ℕ} {a b : Pair}
    (ht : (k,a,b) ∈ reps D) :
    k ∈ roots ∧ a ∈ pairs k ∧ b ∈ pairs k ∧ (D k).rank a ≤ (D k).rank b := by
  obtain ⟨⟨u,p,q⟩,hs,he⟩ := mem_image.mp ht
  obtain ⟨hk,hp,hq⟩ := source_iff.mp hs
  change (u,organize (D u) p q) = (k,a,b) at he
  rw [Prod.mk.injEq] at he
  obtain ⟨hu,he⟩ := he
  subst k
  have aux (i j : Pair) (hi : i ∈ pairs u) (hj : j ∈ pairs u)
      (hle : (D u).rank i ≤ (D u).rank j) (hij : run (D u) i j = (a,b)) :
      a ∈ pairs u ∧ b ∈ pairs u ∧ (D u).rank a ≤ (D u).rank b := by
    have hg := (h u hk).certified i hi
    simp only [run,lead,Prod.mk.injEq] at hij
    rw [← hij.1,← hij.2,hg.preserves i hi,hg.preserves j hj]
    exact ⟨hg.sends i hi,hg.sends j hj,hle⟩
  refine ⟨hk,?_⟩
  unfold organize at he
  split at he
  · exact aux q p hq hp (by omega) he
  · exact aux p q hp hq (by omega) he

#print axioms source_iff
#print axioms planned
#print axioms rep_valid
end
end E128.L55Five
