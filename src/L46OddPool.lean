import L46OddCompact
import L38TopBuckets

/- The original seven-root enumeration is duplicate free. We retain
   the source order so that disjoint intervals can be checked locally. -/
namespace E128.L46Odd
open E128.L33Top E128.L36Top
open E128.Eight (I7)
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 100000

def pair7 (k a b : ℕ) : List Sig :=
  if a ≤ b then
    if apart a b then [(k,a,b,false),(k,a,b,true)] else [(k,a,b,false)]
  else []
def line7 (k a : ℕ) := (I7 k).flatMap (pair7 k a)
def walk7 (k : ℕ) := (I7 k).flatMap (line7 k)
def stream7 := roots.flatMap walk7

theorem by_index {α β : Type} {s : List α} (hs : s.Nodup) (f : α → List β)
    (g : β → α) (hf : ∀ a ∈ s, (f a).Nodup)
    (hg : ∀ a ∈ s, ∀ b ∈ f a, g b = a) : (s.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, List.Nodup.pairwise_of_forall_ne hs fun a ha b hb hab => ?_⟩
  intro x hxa hxb
  exact hab ((hg a ha x hxa).symm.trans (hg b hb x hxb))

theorem roots7_nodup : roots.Nodup := by decide +kernel
theorem cells7_nodup (k : ℕ) : (I7 k).Nodup := by
  unfold I7
  exact (List.nodup_range).filter _

theorem origin_pair {s : Sig} {k a b : ℕ} (h : s ∈ pair7 k a b) :
    s.1 = k ∧ s.2.1 = a ∧ s.2.2.1 = b := by
  unfold pair7 at h
  split at h
  · split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,rfl,rfl⟩
  · simp at h

theorem origin_line {s : Sig} {k a : ℕ} (h : s ∈ line7 k a) :
    s.1 = k ∧ s.2.1 = a ∧ s.2.2.1 ∈ I7 k := by
  obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨hk,ha,he⟩ := origin_pair hs
  exact ⟨hk,ha,he.symm ▸ hb⟩

theorem origin_walk {s : Sig} {k : ℕ} (h : s ∈ walk7 k) :
    s.1 = k ∧ s.2.1 ∈ I7 k ∧ s.2.2.1 ∈ I7 k := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨hk,he,hb⟩ := origin_line hs
  exact ⟨hk,he.symm ▸ ha,hb⟩

attribute [local irreducible] roots I7 pool apart
theorem stream7_nodup : stream7.Nodup := by
  refine by_index roots7_nodup walk7 Prod.fst ?_ (fun _ _ _ h => (origin_walk h).1)
  intro k _
  refine by_index (cells7_nodup k) (line7 k) (fun s => s.2.1) ?_
    (fun _ _ _ h => (origin_line h).2.1)
  intro a _
  refine by_index (cells7_nodup k) (pair7 k a) (fun s => s.2.2.1) ?_
    (fun _ _ _ h => (origin_pair h).2.2)
  intro b _
  unfold pair7
  split
  · split <;> simp
  · simp

theorem stream7_pool : stream7.toFinset = pool := by
  unfold pool
  rfl

def global7 (data : ℕ → Block7) (s : Sig) := score7 (data s.1) s

theorem global7_le (data : ℕ → Block7) (h : ∀ k ∈ roots, Active7 k (data k))
    {s : Sig} (hs : s ∈ pool) :
    (global7 data s : ℚ) ≤ (E128.L38Top.H7 : ℚ) * value s := by
  rw [← stream7_pool,List.mem_toFinset] at hs
  obtain ⟨k,hk,hx⟩ := List.mem_flatMap.mp hs
  obtain ⟨he,ha,hb⟩ := origin_walk hx
  rcases s with ⟨u,a,b,e⟩
  change u = k at he
  subst u
  exact h k hk a ha b hb e

#print axioms stream7_nodup
#print axioms stream7_pool
#print axioms global7_le
end
end E128.L46Odd
