import L100FiveSplit

/- A statement per orientation, with no supplied individual matrix values.
   The trace is computed from the actual movement table. -/
namespace E128.L106Five
open E128.L33Five E128.L38Five E128.L55Five E128.L68Five E128.L100Five Finset
open E128.L56Five.Z (lifted packetZ)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

structure Mark where
  b : Pair
  f : ℤ
  r : ℤ
  slots : List ℕ

abbrev D := World.data
def front (v : Matrices) (k : ℕ) (ps : List Pair) (b : Pair) : ℤ :=
  (ps.map fun p => v k p (((D k).choose p).back b)).sum

def reversePart (v : Matrices) (k : ℕ) (a : Pair) (ps : List Pair) (b : Pair) : ℤ :=
  (ps.map fun p => if (D k).rank a < (D k).rank b
    then v k (((D k).choose p).back b) p else 0).sum

def slotSum (s : List ℕ) : ℤ := (s.map fun i => Digits.base ^ i).sum

structure Agrees (v : Matrices) (k : ℕ) (a : Pair) (ps : List Pair) (m : Mark) : Prop where
  ahead : front v k ps m.b = m.f
  back : reversePart v k a ps m.b = m.r
  goes : route Digits.base (k,a,m.b) = slotSum m.slots

def cash (k : ℕ) (a : Pair) (n : ℕ) (m : Mark) : ℤ :=
  let span := if (D k).rank a < (D k).rank m.b then 2*n else n
  (weight (k,a,m.b) : ℤ) * (524288 * (m.f + m.r) + (span : ℤ) * fee k) *
    slotSum m.slots

def checkDomain (k : ℕ) (a : Pair) (ps bs : List Pair) : Bool :=
  (decide (ps.Nodup ∧ bs.Nodup) &&
    ps.all (fun p => allowed k p && decide (lead (D k) p = a))) &&
  (bs.all (allowed k) && (pairs k).all fun p => decide
    (((D k).rank p = (D k).rank a → p ∈ ps ∨ lead (D k) p ≠ a) ∧
     ((D k).rank a ≤ (D k).rank p ↔ p ∈ bs)))

variable {k : ℕ} {a : Pair} {ps bs : List Pair} {v : Matrices}

theorem domain (hk : k ∈ labels) (h : checkDomain k a ps bs = true) :
    ps.Nodup ∧ bs.Nodup ∧
    (∀ b : Pair, fan D (k,a,b) = ps.toFinset) ∧ tailPairs k a = bs.toFinset := by
  simp only [checkDomain,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hb⟩,hm⟩,hr,ht⟩ := h
  have hv := World.checked k ((labels_iff k).mpr hk)
  refine ⟨hp,hb,?_,?_⟩
  · intro b
    ext p
    rw [fan,mem_filter,List.mem_toFinset,List.mem_toFinset]
    change p ∈ pairs k ∧ lead (D k) p = a ↔ p ∈ ps
    constructor
    · rintro ⟨hl,he⟩
      have hh : (D k).rank (lead (D k) p) = (D k).rank p :=
        (hv.certified p hl).preserves p hl
      rw [he] at hh
      have hc := List.all_eq_true.mp ht p hl
      rw [decide_eq_true_eq] at hc
      exact (hc.1 hh.symm).resolve_right (fun hn => hn he)
    · intro hl
      have hc := List.all_eq_true.mp hm p hl
      rw [Bool.and_eq_true,decide_eq_true_eq] at hc
      exact ⟨pair_member hc.1,hc.2⟩
  · ext p
    rw [tailPairs,mem_filter,List.mem_toFinset,List.mem_toFinset]
    constructor
    · rintro ⟨hl,he⟩
      have hc := List.all_eq_true.mp ht p hl
      rw [decide_eq_true_eq] at hc
      exact hc.2.mp he
    · intro hl
      have hm' : p ∈ pairs k := pair_member (List.all_eq_true.mp hr p hl)
      have hc := List.all_eq_true.mp ht p hm'
      rw [decide_eq_true_eq] at hc
      exact ⟨hm',hc.2.mpr hl⟩

theorem part {m : Mark} (hd : ps.Nodup) (he : fan D (k,a,m.b) = ps.toFinset)
    (h : Agrees v k a ps m) :
    partValue v (k,a,m.b) = cash k a ps.length m := by
  have hz : E128.L68Five.score D v (k,a,m.b) = m.f + m.r := by
    rw [E128.L68Five.score,packetZ,he,← h.ahead,← h.back]
    simp only [lifted,Finset.sum_add_distrib]
    rw [List.sum_toFinset _ hd,List.sum_toFinset _ hd]
    <;> rfl
  rw [partValue,deposit,E128.L68Five.together,hz,h.goes,charge,spanSize,he,
    List.toFinset_card_of_nodup hd]
  <;> rfl

theorem batch (hk : k ∈ labels) {ts : List Mark}
    (hd : checkDomain k a ps (ts.map Mark.b) = true)
    (hc : ∀ m ∈ ts, Agrees v k a ps m) :
    leaderValue v k a = (ts.map (cash k a ps.length)).sum := by
  obtain ⟨hp,hb,hf,ht⟩ := domain hk hd
  rw [leaderValue,ht,List.sum_toFinset _ hb,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  exact part hp (hf m.b) (hc m hm)

theorem prepend {m : Mark} {ms : List Mark} (h : Agrees v k a ps m)
    (ht : ∀ t ∈ ms, Agrees v k a ps t) :
    ∀ t ∈ m :: ms, Agrees v k a ps t := by
  intro t ht'
  rcases List.mem_cons.mp ht' with rfl | hm
  · exact h
  · exact ht t hm

theorem boolsum (f : Bool → ℤ) :
    (∑ b : Bool, f b) = f false + f true := by
  rw [show (univ : Finset Bool) = {false,true} by decide,
    sum_insert (by decide),sum_singleton]

#print axioms domain
#print axioms part
#print axioms batch
end
end E128.L106Five
