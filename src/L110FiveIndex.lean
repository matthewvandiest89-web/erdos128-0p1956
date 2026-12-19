import L106FiveBatch

namespace E128.L110Five
open E128.L33Five E128.L38Five E128.L55Five E128.L68Five E128.L100Five
open E128.L106Five Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

structure Layer where
  a : Pair
  ps : List Pair

def rows : List Layer → List Pair
  | [] => []
  | x :: xs => x.ps ++ rows xs

def sortedAt (k : ℕ) : ℕ → List Layer → Bool
  | _, [] => true
  | i, x :: xs =>
    (decide (x.a ∈ x.ps) && x.ps.all (fun p =>
      decide ((D k).rank p = i ∧ lead (D k) p = x.a))) &&
      sortedAt k (i+1) xs

structure Indexed (k i : ℕ) (xs : List Layer) : Prop where
  distinct : (rows xs).Nodup
  exactRows : ∀ p : Pair, p ∈ rows xs ↔ p ∈ pairs k ∧ i ≤ (D k).rank p
  sorted : sortedAt k i xs = true

variable {k i : ℕ} {x : Layer} {xs : List Layer}

theorem start (hd : (rows xs).Nodup)
    (hu : (rows xs).all (allowed k) = true)
    (hv : (pairs k).all (fun p => decide (p ∈ rows xs)) = true)
    (hs : sortedAt k 0 xs = true) : Indexed k 0 xs := by
  refine ⟨hd,?_,hs⟩
  intro p
  exact ⟨fun h => ⟨pair_member (List.all_eq_true.mp hu p h),Nat.zero_le _⟩,
    fun h => of_decide_eq_true (List.all_eq_true.mp hv p h.1)⟩

private theorem floor_rank (hs : sortedAt k i xs = true)
    {p : Pair} (hp : p ∈ rows xs) : i ≤ (D k).rank p := by
  induction xs generalizing i with
  | nil => simp [rows] at hp
  | cons x xs ih =>
    rw [sortedAt,Bool.and_eq_true,Bool.and_eq_true] at hs
    rw [rows,List.mem_append] at hp
    rcases hp with hin | hin
    · have h := List.all_eq_true.mp hs.1.2 p hin
      rw [decide_eq_true_eq] at h
      exact h.1.ge
    · exact (Nat.le_succ i).trans (ih hs.2 hin)

theorem peel (hk : k ∈ labels) (h : Indexed k i (x :: xs)) :
    Indexed k (i+1) xs ∧ x.a ∈ leaders k (D k) ∧ x.ps.Nodup ∧
    (∀ b : Pair, fan D (k,x.a,b) = x.ps.toFinset) ∧
    tailPairs k x.a = (rows (x :: xs)).toFinset := by
  have hs := h.sorted
  rw [sortedAt,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  have here (p : Pair) (hp : p ∈ x.ps) :
      (D k).rank p = i ∧ lead (D k) p = x.a :=
    of_decide_eq_true (List.all_eq_true.mp hs.1.2 p hp)
  have ha := here x.a hs.1.1
  have inc (p : Pair) (hp : p ∈ x.ps) : p ∈ pairs k := by
    have hm : p ∈ rows (x :: xs) := by rw [rows,List.mem_append]; exact Or.inl hp
    exact ((h.exactRows p).mp hm).1
  have hn := h.distinct
  rw [rows,List.nodup_append] at hn
  refine ⟨⟨hn.2.1,?_,hs.2⟩,mem_image.mpr
    ⟨x.a,List.mem_toFinset.mpr (inc x.a hs.1.1),ha.2⟩,hn.1,?_,?_⟩
  · intro p
    have hc := h.exactRows p
    rw [rows,List.mem_append] at hc
    constructor
    · intro hp
      exact ⟨(hc.mp (Or.inr hp)).1,floor_rank hs.2 hp⟩
    · rintro ⟨hp,hr⟩
      refine (hc.mpr ⟨hp,(Nat.le_succ i).trans hr⟩).resolve_left ?_
      intro hx
      rw [(here p hx).1] at hr
      exact Nat.not_succ_le_self i hr
  · intro b
    ext p
    rw [fan,mem_filter,List.mem_toFinset,List.mem_toFinset]
    change p ∈ pairs k ∧ lead (D k) p = x.a ↔ p ∈ x.ps
    refine ⟨?_,fun hp => ⟨inc p hp,(here p hp).2⟩⟩
    rintro ⟨hp,he⟩
    have hv := World.checked k ((labels_iff k).mpr hk)
    have hm : (D k).rank (lead (D k) p) = (D k).rank p :=
      (hv.certified p hp).preserves p hp
    rw [he,ha.1] at hm
    have hc := (h.exactRows p).mpr ⟨hp,hm.le⟩
    rw [rows,List.mem_append] at hc
    exact hc.resolve_right (fun hz =>
      Nat.not_succ_le_self i ((floor_rank hs.2 hz).trans hm.ge))
  · ext p
    rw [tailPairs,mem_filter,List.mem_toFinset,List.mem_toFinset,h.exactRows]
    rw [ha.1]

theorem indexed_batch (hk : k ∈ labels) (h : Indexed k i (x :: xs))
    {v : Matrices} {ts : List Mark} (hb : ts.map Mark.b = rows (x :: xs))
    (hc : ∀ m ∈ ts, Agrees v k x.a x.ps m) :
    leaderValue v k x.a = (ts.map (cash k x.a x.ps.length)).sum := by
  obtain ⟨_,_,hd,hf,ht⟩ := peel hk h
  have hn := h.distinct
  rw [← hb] at ht hn
  rw [leaderValue,ht,List.sum_toFinset _ hn,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  exact E128.L106Five.part hd (hf m.b) (hc m hm)

theorem advance (hk : k ∈ labels) (h : Indexed k i xs) (n : ℕ) (hl : n ≤ xs.length) :
    Indexed k (i+n) (xs.drop n) := by
  induction n generalizing i xs with
  | zero => simpa using h
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [List.drop_succ_cons,show i + (n+1) = i+1+n by omega]
      exact ih (peel hk h).1 (by simpa using hl)

#print axioms start
#print axioms peel
#print axioms indexed_batch
#print axioms advance
end
end E128.L110Five
