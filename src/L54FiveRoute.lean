import L54FiveRaw

/- A root permutation and two optional pair reversals determine the
   image of a signature independently of all missing edges. Thus one
   structural witness replaces sixteen comparisons in each direction. -/
namespace E128.L54Five
open E128.L29 E128.L30 E128.L28 E128.Eight E128.Seven E128.L33Five E128.L38Five
open E128.Six (bitsToNat)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def renameCell (α : P5) (x : ℕ) :=
  bitsToNat ((List.finRange 5).map fun i => x.testBit (α i).val)

def renamePair (α : P5) (p : Pair) : Pair :=
  (renameCell α p.1,renameCell α p.2.1,p.2.2)

def orient (b : Bool) (p : Pair) := if b then rev p else p

def transfer5 (α : P5) (l r : Bool) (s : Sig) : Sig :=
  (permN 5 s.1 α,renamePair α (orient l s.2.1),renamePair α (orient r s.2.2))

def mapsRoots (τ : P) (α : P5) : Prop :=
  ∀ i : Fin 5, τ (Fin.castLE (show 5 ≤ 9 by decide) i) =
    Fin.castLE (show 5 ≤ 9 by decide) (α i)

def stays (τ : P) (a b : Fin 9) (x : Bool) : Prop :=
  τ a = (if x then b else a) ∧ τ b = (if x then a else b)

def frame (τ : P) (α : P5) (l r : Bool) : Prop :=
  mapsRoots τ α ∧ stays τ 5 6 l ∧ stays τ 7 8 r

theorem renamed {τ : P} {α : P5} (ht : mapsRoots τ α) (m : ℕ)
    (a : Fin 9) (ha : 5 ≤ a.val) :
    cellM 5 a.val (permN 9 m τ) = renameCell α (cellM 5 (τ a).val m) := by
  unfold renameCell
  change bitsToNat ((List.finRange 5).map fun i => adjC (permN 9 m τ) i.val a.val) = _
  apply congrArg bitsToNat
  refine List.map_congr_left fun i _ => ?_
  let j := Fin.castLE (show 5 ≤ 9 by decide) i
  have hne : j ≠ a := by
    intro he
    have hh : i.val = a.val := congrArg (fun x : Fin 9 => x.val) he
    omega
  rw [cell_bit _ _ _ (α i).isLt]
  have h := adjC_permN m τ hne
  change adjC (permN 9 m τ) j.val a.val = adjC m (α i).val (τ a).val
  have hj : τ j = Fin.castLE (show 5 ≤ 9 by decide) (α i) := ht i
  rw [hj] at h
  exact h

theorem renamed_pair {τ : P} {α : P5} (ht : mapsRoots τ α) (m : ℕ)
    (a b : Fin 9) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hne : a ≠ b)
    {x : Bool} (hx : stays τ a b x) :
    testPair (permN 9 m τ) a.val b.val =
      renamePair α (orient x (testPair m a.val b.val)) := by
  have he : testPair m (τ a).val (τ b).val = orient x (testPair m a.val b.val) := by
    rw [hx.1,hx.2]
    cases x
    · rfl
    · exact test_rev _ _ _
  rw [← he]
  unfold testPair renamePair
  rw [renamed ht m a ha,renamed ht m b hb,adjC_permN m τ hne]

theorem signature_transport {τ : P} {α : P5} {l r : Bool} (h : frame τ α l r) (m : ℕ) :
    raw (action τ m) = transfer5 α l r (raw m) := by
  change raw (permN 9 m τ) = _
  have h56 : testPair (permN 9 m τ) 5 6 = renamePair α (orient l (testPair m 5 6)) :=
    renamed_pair h.1 m 5 6 (by decide) (by decide) (by decide) h.2.1
  have h78 : testPair (permN 9 m τ) 7 8 = renamePair α (orient r (testPair m 7 8)) :=
    renamed_pair h.1 m 7 8 (by decide) (by decide) (by decide) h.2.2
  rw [raw,permN_mod (by decide : 5 ≤ 9) m τ α h.1,h56,h78] <;> rfl

theorem routes {τ : P} {α : P5} {l r : Bool} {s t : Sig}
    (h : frame τ α l r) (hs : Bounded s) (he : transfer5 α l r s = t) :
    Moves s t τ := by
  intro b
  rw [signature_transport h,raw_back hs,he]

theorem linked {τ : P} {α : P5} {l r : Bool} {s t : Sig}
    (h : frame τ α l r) (hi : frame τ⁻¹ α⁻¹ l r)
    (hs : Bounded s) (ht : Bounded t)
    (he : transfer5 α l r s = t) (hf : transfer5 α⁻¹ l r t = s)
    (hw : weight s = weight t) : Related s t :=
  ⟨hw,τ,routes h hs he,routes hi ht hf⟩

theorem moves_trans {s t u : Sig} {σ τ : P} (h : Moves s t σ) (g : Moves t u τ) :
    Moves s u (σ*τ) := by
  intro b
  have hb := rebuild_eq (rebuild s b) σ
  rw [h b] at hb
  have hg := g (missing (action σ (rebuild s b)))
  rw [hb] at hg
  rw [trans_action]
  exact hg

theorem related_trans {s t u : Sig} (h : Related s t) (g : Related t u) : Related s u := by
  obtain ⟨hs,σ,ha,hb⟩ := h
  obtain ⟨ht,τ,hc,hd⟩ := g
  refine ⟨hs.trans ht,σ*τ,moves_trans ha hc,?_⟩
  rw [mul_inv_rev]
  exact moves_trans hd hb

#print axioms signature_transport
#print axioms linked
#print axioms related_trans
end
end E128.L54Five
