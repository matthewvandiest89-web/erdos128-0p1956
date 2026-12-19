import L55FiveLayout

/- Check a generator on individual test pairs and four frames only.
   Arbitrary binary words preserve these guarantees under composition.
   No table of paths needs to be trusted for correctness. -/
namespace E128.L55Five
open E128.L29 E128.L30 E128.L28 E128.Eight E128.L33Five E128.L38Five E128.L54Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def unchanged : Move := ⟨id,id⟩
def thenMove (u v : Move) : Move := ⟨v.send ∘ u.send,u.back ∘ v.back⟩
def chain (u v : Move) : List Bool → Move
  | [] => unchanged
  | a::w => thenMove (if a then v else u) (chain u v w)

def build (rank : Pair → ℕ) (u v : Move) (path : Pair → List Bool) : Layout :=
  ⟨rank,fun p => chain u v (path p)⟩

attribute [local irreducible] pairs

theorem good_id {k : ℕ} (hk : k < 1024) (d : Layout) : GoodMove k d unchanged := by
  refine ⟨fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro p hp q hq
  exact related_trans (exchange_related (bounded_of hk hp hq)) (exchange_related (bounded_of hk hq hp))

theorem good_comp {k : ℕ} {d : Layout} {u v : Move}
    (hu : GoodMove k d u) (hv : GoodMove k d v) : GoodMove k d (thenMove u v) := by
  refine ⟨fun p hp => hv.sends _ (hu.sends p hp),fun p hp => hu.returns _ (hv.returns p hp),
    ?_,?_,?_,?_⟩
  · intro p hp
    change u.back (v.back (v.send (u.send p))) = p
    rw [hv.undo _ (hu.sends _ hp),hu.undo _ hp]
  · intro p hp
    change v.send (u.send (u.back (v.back p))) = p
    rw [hu.redo _ (hv.returns _ hp),hv.redo _ hp]
  · intro p hp
    exact (hv.preserves _ (hu.sends _ hp)).trans (hu.preserves _ hp)
  · intro p hp q hq
    exact related_trans (hu.transports p hp q hq)
      (hv.transports _ (hu.sends p hp) _ (hu.sends q hq))

theorem good_chain {k : ℕ} {d : Layout} {u v : Move} (hk : k < 1024)
    (hu : GoodMove k d u) (hv : GoodMove k d v) (w : List Bool) :
    GoodMove k d (chain u v w) := by
  induction w with
  | nil => exact good_id hk d
  | cons a w ih =>
    cases a
    · exact good_comp hu ih
    · exact good_comp hv ih

theorem built {k : ℕ} {rank : Pair → ℕ} {u v : Move} {path : Pair → List Bool}
    (hk : k < 1024) (hu : GoodMove k (build rank u v path) u)
    (hv : GoodMove k (build rank u v path) v) : Valid k (build rank u v path) :=
  ⟨hk,fun p _ => good_chain hk hu hv (path p)⟩

def flipped (α : P5) (p : Pair) : Bool :=
  decide (renameCell α p.2.1 < renameCell α p.1)

def motion (α : P5) : Move :=
  ⟨fun p => sortPair (renamePair α p),fun p => sortPair (renamePair α⁻¹ p)⟩

def frames (α : P5) := ∀ l r : Bool, ∃ τ : P, frame τ α l r ∧ frame τ⁻¹ α⁻¹ l r

set_option synthInstance.maxSize 4096
def oneTest (k : ℕ) (rank : Pair → ℕ) (α : P5) (p : Pair) :=
  let g := motion α
  let b := flipped α p
  decide (g.send p ∈ pairs k ∧ g.back p ∈ pairs k ∧
    g.back (g.send p) = p ∧ g.send (g.back p) = p ∧ rank (g.send p) = rank p ∧
    renamePair α (orient b p) = g.send p ∧
    renamePair α⁻¹ (orient b (g.send p)) = p ∧ pairWeight p = pairWeight (g.send p))

theorem single_checks {k : ℕ} (hk : k < 1024) (d : Layout) (α : P5)
    (hf : frames α) (hr : permN 5 k α = k) (hi : permN 5 k (α⁻¹ : P5) = k)
    (hc : (pairs k).all (oneTest k d.rank α) = true) : GoodMove k d (motion α) := by
  have H := List.all_eq_true.mp hc
  simp only [oneTest,decide_eq_true_eq] at H
  refine ⟨fun p hp => (H p hp).1,fun p hp => (H p hp).2.1,fun p hp => (H p hp).2.2.1,
    fun p hp => (H p hp).2.2.2.1,fun p hp => (H p hp).2.2.2.2.1,?_⟩
  intro p hp q hq
  obtain ⟨hp',_,_,_,_,ha,hb,hw⟩ := H p hp
  obtain ⟨hq',_,_,_,_,hc',hd,hw'⟩ := H q hq
  obtain ⟨τ,he,he'⟩ := hf (flipped α p) (flipped α q)
  refine linked he he' (bounded_of hk hp hq) (bounded_of hk hp' hq') ?_ ?_ ?_
  · simp only [transfer5,hr,ha,hc']
  · simp only [transfer5,hi,hb,hd]
  · simp only [weight,hw,hw']

#print axioms good_chain
#print axioms built
#print axioms single_checks
end
end E128.L55Five
