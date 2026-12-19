import L46BaseTarget
import L33Five

/- Lift any single orientation to an eightfold model. The two independent
   flips are exactly the generic quad operation from the five-root proof. -/
namespace E128.L46Base
open E128.L29 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L38FourQuick E128.L38Cubes E128.L40Base
open E128.L33Five (quad)
open Finset
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def average (q : State → ℚ) (s : State) := quad q s + quad q (switch s)

private theorem expand (q : State → ℚ) (s : State) :
    quad q s = q s + q (leftFlip s) + (q (rightFlip s) + q (leftFlip (rightFlip s))) := rfl

theorem average_symm (q : State → ℚ) : Symmetric (average q) := by
  constructor <;> rintro ⟨k,⟨a,b,e⟩,⟨c,d,t⟩⟩ <;>
    simp only [average,expand,leftFlip,rightFlip,switch,rev] <;> ring

theorem average_support {q : State → ℚ} (hz : ∀ s, s.1 ∉ roots4 → q s = 0)
    (s : State) (hs : s.1 ∉ roots4) : average q s = 0 := by
  have hn : ∀ x : State, x.1 = s.1 → q x = 0 := by
    intro x h
    exact hz x (h.symm ▸ hs)
  rw [average,expand,expand,hz s hs,hn (leftFlip s) rfl,hn (rightFlip s) rfl,
    hn (leftFlip (rightFlip s)) rfl,hn (switch s) rfl,hn (leftFlip (switch s)) rfl,
    hn (rightFlip (switch s)) rfl,hn (leftFlip (rightFlip (switch s))) rfl]
  norm_num

theorem stable_orbit {r m : ℕ} (hm : m ∈ orbit8 r) (u : P8) :
    move8 m u ∈ orbit8 r := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  rw [compose8]
  exact mem_image.mpr ⟨v*u,mem_univ _,rfl⟩

attribute [local irreducible] orbit8 move8 state genD T8 fourTerm

theorem four_orientations {q : State → ℚ} (h : ∀ m ∈ genD 8, q (state m) = fourTerm m)
    {r m : ℕ} (hr : r ∈ T8.toList) (hm : m ∈ orbit8 r) :
    quad q (state m) = pairSum flipA (pairSum flipB fourTerm) m := by
  have ha := stable_orbit hm flipA
  have hb := stable_orbit hm flipB
  have hab := stable_orbit ha flipB
  have he : state (move8 (move8 m flipA) flipB) = leftFlip (rightFlip (state m)) := by
    rw [actB ha,actA hm]
    rfl
  rw [expand,← actA hm,← he,← actB hm,h _ (orbit_mem hr hm),
    h _ (orbit_mem hr ha),h _ (orbit_mem hr hb),h _ (orbit_mem hr hab)]
  unfold pairSum
  ring

theorem averaged_model (q : State → ℚ)
    (hz : ∀ s, s.1 ∉ roots4 → q s = 0)
    (h : ∀ m ∈ genD 8, q (state m) = fourTerm m) :
    Model (average q) := by
  refine ⟨average_symm q,average_support hz,?_⟩
  intro m hm
  have hr := (locate hm).1
  have ho : m ∈ orbit8 (owner8 m) := (filed_iff hr hm).mp rfl
  rw [average,← actAB ho,four_orientations h hr ho,
    four_orientations h hr (stable_orbit ho swapAB)]
  rfl

#print axioms average_symm
#print axioms four_orientations
#print axioms averaged_model
end
end E128.L46Base
