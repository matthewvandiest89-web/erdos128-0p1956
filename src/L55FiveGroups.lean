import L55FiveLayout

/- Every inverse image is obtained by scanning a single list of test
   pairs. Strictly different ranks add a disjoint second direction.
   For equal ranks there is no second copy. -/
namespace E128.L55Five
open E128.L29 E128.L30 E128.L33Five E128.L38Five E128.L54Five Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def normal (D : ℕ → Layout) (s : Sig) : Sig :=
  (s.1,run (D s.1) s.2.1 s.2.2)
def firstRank (D : ℕ → Layout) (s : Sig) := (D s.1).rank s.2.1
def secondRank (D : ℕ → Layout) (s : Sig) := (D s.1).rank s.2.2

def fan (D : ℕ → Layout) (t : Sig) :=
  (pairs t.1).toFinset.filter fun p => lead (D t.1) p = t.2.1
def line (D : ℕ → Layout) (t : Sig) (p : Pair) : Sig :=
  (t.1,p,((D t.1).choose p).back t.2.2)
def rows (D : ℕ → Layout) (t : Sig) := (fan D t).image (line D t)

variable {D : ℕ → Layout} {s t : Sig}
attribute [local irreducible] pairs sourceKeys roots

theorem mem_rows (h : Checked D) (ht : t ∈ reps D) :
    s ∈ rows D t ↔ s ∈ sourceKeys ∧ normal D s = t := by
  rcases t with ⟨k,a,b⟩
  obtain ⟨hk,_,hb,_⟩ := rep_valid h ht
  constructor
  · intro hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have hh := mem_filter.mp hp
    have hp' : p ∈ pairs k := List.mem_toFinset.mp hh.1
    have hg := (h k hk).certified p hp'
    refine ⟨source_iff.mpr ⟨hk,hp',hg.returns b hb⟩,?_⟩
    have he1 : lead (D k) p = a := hh.2
    change (k,lead (D k) p,((D k).choose p).send (((D k).choose p).back b)) = (k,a,b)
    rw [he1,hg.redo b hb]
  · rintro ⟨hs,he⟩
    rcases s with ⟨j,p,q⟩
    have hj : j = k := congrArg Prod.fst he
    subst j
    obtain ⟨_,hp,hq⟩ := source_iff.mp hs
    have hg := (h k hk).certified p hp
    have he1 : lead (D k) p = a := congrArg (fun u : Sig => u.2.1) he
    have he2 : ((D k).choose p).send q = b := congrArg (fun u : Sig => u.2.2) he
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨List.mem_toFinset.mpr hp,he1⟩,?_⟩
    change (k,p,((D k).choose p).back b) = (k,p,q)
    rw [← he2,hg.undo q hq]

theorem row_order (h : Checked D) (ht : t ∈ reps D) (hs : s ∈ rows D t) :
    firstRank D s = firstRank D t ∧ secondRank D s = secondRank D t ∧
      firstRank D s ≤ secondRank D s := by
  obtain ⟨hm,rfl⟩ := (mem_rows h ht).mp hs
  rcases s with ⟨k,p,q⟩
  obtain ⟨hk,hp,hq⟩ := source_iff.mp hm
  have hg := (h k hk).certified p hp
  have h1 : firstRank D (normal D (k,p,q)) = firstRank D (k,p,q) := hg.preserves p hp
  have h2 : secondRank D (normal D (k,p,q)) = secondRank D (k,p,q) := hg.preserves q hq
  refine ⟨h1.symm,h2.symm,?_⟩
  rw [← h1,← h2]
  exact (rep_valid h (k:=k) (a:=lead (D k) p) (b:=((D k).choose p).send q) ht).2.2.2

theorem swap_key {s : Sig} (hs : s ∈ sourceKeys) : exchange s ∈ sourceKeys := by
  rcases s with ⟨k,p,q⟩
  obtain ⟨hk,hp,hq⟩ := source_iff.mp hs
  exact source_iff.mpr ⟨hk,hq,hp⟩

theorem rep_eq (D : ℕ → Layout) (s : Sig) :
    rep D s = if secondRank D s < firstRank D s then normal D (exchange s) else normal D s := by
  unfold rep organize firstRank secondRank
  split <;> rfl

theorem mem_exchange {l : Finset Sig} : s ∈ l.image exchange ↔ exchange s ∈ l := by
  constructor
  · intro hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact ha
  · intro hh
    exact mem_image.mpr ⟨exchange s,hh,rfl⟩

theorem packet (h : Checked D) (ht : t ∈ reps D) :
    groups (rep D) t = rows D t ∪
      (if firstRank D t < secondRank D t then (rows D t).image exchange else ∅) := by
  ext s
  rw [groups,mem_filter,mem_union,rep_eq]
  have hc : s ∈ (if firstRank D t < secondRank D t then
      (rows D t).image exchange else ∅) ↔
      firstRank D t < secondRank D t ∧ exchange s ∈ rows D t := by
    by_cases hlt : firstRank D t < secondRank D t
    · rw [if_pos hlt,mem_exchange]
      exact (and_iff_right hlt).symm
    · simp [hlt]
  rw [hc]
  constructor
  · rintro ⟨hs,he⟩
    split at he
    · rename_i hlt
      have hm := (mem_rows h ht).mpr ⟨swap_key hs,he⟩
      obtain ⟨hu,hv,_⟩ := row_order h ht hm
      exact Or.inr ⟨by rw [← hu,← hv]; exact hlt,hm⟩
    · exact Or.inl ((mem_rows h ht).mpr ⟨hs,he⟩)
  · rintro (hh | ⟨hlt,hh⟩)
    · rw [if_neg (not_lt.mpr (row_order h ht hh).2.2)]
      exact (mem_rows h ht).mp hh
    · obtain ⟨hu,hv,_⟩ := row_order h ht hh
      rw [← hu,← hv] at hlt
      rw [if_pos (show secondRank D s < firstRank D s from hlt)]
      obtain ⟨hs,he⟩ := (mem_rows h ht).mp hh
      exact ⟨swap_key hs,he⟩

theorem separate (h : Checked D) (ht : t ∈ reps D) (hl : firstRank D t < secondRank D t) :
    Disjoint (rows D t) ((rows D t).image exchange) := by
  rw [disjoint_left]
  intro s hs hi
  obtain ⟨hu,hv,_⟩ := row_order h ht hs
  rw [← hu,← hv] at hl
  have hn : secondRank D s ≤ firstRank D s := (row_order h ht (mem_exchange.mp hi)).2.2
  exact (not_lt.mpr hn) hl

#print axioms mem_rows
#print axioms packet
#print axioms separate
end
end E128.L55Five
