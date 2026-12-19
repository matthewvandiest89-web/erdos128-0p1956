import L46BaseMass

/- Orient the two cells within each pair, then order the two pairs.
   Equal entries get factor one. All other retained choices get factor two.
   No group action is assumed to be free. -/
namespace E128.L46Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.Six (bitsToNat)
open Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

abbrev Test := ℕ × ℕ × Bool
abbrev State := ℕ × Test × Test
def pair (g : ℕ) (i j : Fin 8) : Test := (cellM 4 i g,cellM 4 j g,adjC g i j)
def state (g : ℕ) : State := (first4 g,pair g 4 5,pair g 6 7)
def rev (x : Test) : Test := (x.2.1,x.1,x.2.2)
def leftFlip (s : State) : State := (s.1,rev s.2.1,s.2.2)
def rightFlip (s : State) : State := (s.1,s.2.1,rev s.2.2)
def switch (s : State) : State := (s.1,s.2.2,s.2.1)
def flipA : P8 := Equiv.swap 4 5
def flipB : P8 := Equiv.swap 6 7
def swapAB : P8 := Equiv.swap 4 6 * Equiv.swap 5 7
def fixes (u : P8) : Prop :=
  ∀ i : Fin 4, u (Fin.castLE (by decide : 4 ≤ 8) i) = Fin.castLE (by decide : 4 ≤ 8) i

theorem fixed_root {r m : ℕ} (hm : m ∈ orbit8 r) {u : P8} (hu : fixes u) :
    first4 (move8 m u) = first4 m := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hm
  have h := permN_mod (by decide : 4 ≤ 8) (permN 8 r σ)
    (fun i => i) (fun i => i) (fun _ => rfl)
  rw [permN_id_permN] at h
  exact (permN_mod (by decide : 4 ≤ 8) (permN 8 r σ) u (fun i => i) hu).trans h.symm

theorem fixed_cell (m : ℕ) {u : P8} (hu : fixes u) {a : Fin 8} (ha : 4 ≤ a.val) :
    cellM 4 a (move8 m u) = cellM 4 (u a) m := by
  unfold cellM move8
  refine congrArg bitsToNat ?_
  refine List.map_congr_left fun i _ => ?_
  have h := adjC_permN m u (i := Fin.castLE (by decide : 4 ≤ 8) i) (j := a)
    (by intro h; have h' : i.val = a.val := congrArg (fun z : Fin 8 => z.val) h; omega)
  rw [hu i] at h
  exact h

theorem pair_move (m : ℕ) {u : P8} (hu : fixes u) {i j : Fin 8}
    (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) (hne : i ≠ j) :
    pair (move8 m u) i j = pair m (u i) (u j) := by
  rw [pair,pair,fixed_cell m hu hi,fixed_cell m hu hj]
  unfold move8
  rw [adjC_permN m u hne]

theorem reverse_pair (m : ℕ) (i j : Fin 8) :
    pair m j i = rev (pair m i j) := by
  simp only [pair,rev,adjC_comm m j i]

theorem state_move {r m : ℕ} (hm : m ∈ orbit8 r) {u : P8} (h : fixes u) :
    state (move8 m u) = (first4 m,pair m (u 4) (u 5),pair m (u 6) (u 7)) := by
  rw [state,fixed_root hm h,pair_move m h (i:=4) (j:=5) (by decide) (by decide) (by decide),
    pair_move m h (i:=6) (j:=7) (by decide) (by decide) (by decide)]

theorem actA {r m : ℕ} (hm : m ∈ orbit8 r) : state (move8 m flipA) = leftFlip (state m) := by
  rw [state_move hm (u:=flipA) (by unfold fixes; decide)]
  change (first4 m,pair m 5 4,pair m 6 7) = _
  rw [reverse_pair]
  rfl

theorem actB {r m : ℕ} (hm : m ∈ orbit8 r) : state (move8 m flipB) = rightFlip (state m) := by
  rw [state_move hm (u:=flipB) (by unfold fixes; decide)]
  change (first4 m,pair m 4 5,pair m 7 6) = _
  rw [reverse_pair m 6 7]
  rfl

theorem actAB {r m : ℕ} (hm : m ∈ orbit8 r) : state (move8 m swapAB) = switch (state m) := by
  rw [state_move hm (u:=swapAB) (by unfold fixes; decide)]
  rfl

def rank4 (x : Test) := 2*(16*min x.1 x.2.1 + max x.1 x.2.1) + x.2.2.toNat
def chooseWeight (a b : ℕ) : ℕ := if a = b then 1 else if a < b then 2 else 0
def inside (x : Test) := chooseWeight x.1 x.2.1
def across (s : State) := chooseWeight (rank4 s.2.1) (rank4 s.2.2)
def weight4 (s : State) := inside s.2.1 * (inside s.2.2 * across s)

theorem rank_rev (x : Test) : rank4 (rev x) = rank4 x := by
  simp only [rank4,rev,min_comm x.2.1 x.1,max_comm x.2.1 x.1]

theorem balanced (a b : ℕ) :
    (chooseWeight a b : ℚ) + (chooseWeight b a : ℚ) = 2 := by
  rcases lt_trichotomy a b with h|h|h
  · simp [chooseWeight,h,h.ne,h.ne',not_lt_of_ge h.le]
  · norm_num [chooseWeight,h]
  · simp [chooseWeight,h,h.ne,h.ne',not_lt_of_ge h.le]

attribute [local irreducible] orbit8 move8 state

theorem remove_weight (r : ℕ) (u : P8) (p : State → State)
    (act : ∀ m ∈ orbit8 r, state (move8 m u) = p (state m))
    (w : State → ℕ) (f : State → ℚ)
    (hw : ∀ s, (w s : ℚ) + (w (p s) : ℚ) = 2)
    (hf : ∀ s, f (p s) = f s) :
    (∑ m ∈ orbit8 r, (w (state m) : ℚ)*f (state m)) =
      ∑ m ∈ orbit8 r, f (state m) := by
  let t (m : ℕ) := (w (state m) : ℚ)*f (state m)
  have he : (∑ m ∈ orbit8 r, (t m + t (move8 m u))) =
      ∑ m ∈ orbit8 r, 2*f (state m) := by
    refine sum_congr rfl fun m hm => ?_
    unfold t
    rw [act m hm,hf,← add_mul,hw]
  rw [sum_add_distrib,orbit_shift,← mul_sum,← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) he

structure Symmetric (f : State → ℚ) : Prop where
  left : ∀ s, f (leftFlip s) = f s
  right : ∀ s, f (rightFlip s) = f s
  sides : ∀ s, f (switch s) = f s

theorem oriented_sum (r : ℕ) (f : State → ℚ) (hf : Symmetric f) :
    (∑ m ∈ orbit8 r, (weight4 (state m) : ℚ)*f (state m)) =
      ∑ m ∈ orbit8 r, f (state m) := by
  let middle (s : State) := (across s : ℚ)*f s
  let outer (s : State) := (inside s.2.2 : ℚ)*middle s
  have ha := remove_weight r flipA leftFlip (fun _ h => actA h)
    (fun s => inside s.2.1) outer (fun _ => balanced _ _) (by
      intro s
      unfold outer middle
      rw [hf.left]
      simp only [across,leftFlip,rank_rev])
  have hb := remove_weight r flipB rightFlip (fun _ h => actB h)
    (fun s => inside s.2.2) middle (fun _ => balanced _ _) (by
      intro s
      unfold middle
      rw [hf.right]
      simp only [across,rightFlip,rank_rev])
  have hc := remove_weight r swapAB switch (fun _ h => actAB h)
    across f (fun _ => balanced _ _) hf.sides
  refine Eq.trans ?_ (ha.trans (hb.trans hc))
  refine sum_congr rfl fun m _ => ?_
  simp only [weight4,Nat.cast_mul,mul_assoc,outer,middle]

#print axioms actA
#print axioms actB
#print axioms actAB
#print axioms oriented_sum
end
end E128.L46Base
