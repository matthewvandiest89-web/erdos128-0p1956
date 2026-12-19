import L46BaseSource
import L46BaseMasks

/- Exact four-root model of the original 220b term. The row, block and
   product definitions do not depend on the number of root labels. -/
namespace E128.L46Base
open E128.L27 E128.L28 E128.L29 E128.L30 E128.L38Join E128.Eight
open E128.L33Five (dot quad singleBl singlePr tableBl tablePr sorted block_quad product_quad dot_quad)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

def square (t : Sq) (s : State) : ℚ :=
  if s.1 = t.2.2.1 then
    -zval t.2.2.2 (flag s.1 s.2.1) (flag s.1 s.2.2)
  else 0
def original (s : State) :=
  dot blocks4 singleBl s + dot products4 singlePr s + dot squares4 square s

attribute [local irreducible] rowAt rows220b prods blk220b afterTwo roots4 genD

theorem single_eq {m : ℕ} (hm : m ∈ genD 8) : original (state m) = fourTerm m := by
  unfold original fourTerm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · unfold dot part
    apply congrArg List.sum
    refine List.map_congr_left fun b hb => ?_
    have h := (block_support hb).1
    unfold evBl locT
    rw [h] <;> rfl
  · unfold dot part
    apply congrArg List.sum
    refine List.map_congr_left fun p hp => ?_
    have h := (product_support hp).1
    unfold evPr prodT
    rw [h] <;> rfl
  · unfold dot part
    apply congrArg List.sum
    refine List.map_congr_left fun t ht => ?_
    have h := square_support ht
    unfold evSq sqT
    rw [h.1,h.2.1,first_half hm,second_half hm] <;> rfl

private theorem dot_zero {α : Type} (l : List α) (f : α → State → ℚ) (s : State)
    (h : ∀ a ∈ l, f a s = 0) : dot l f s = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold dot at ht ⊢
    rw [List.map_cons,List.sum_cons,h a (by simp),zero_add,ht]

attribute [local irreducible] blocks4 products4 squares4

theorem original_zero (s : State) (hs : s.1 ∉ roots4) : original s = 0 := by
  have hb : ∀ b ∈ blocks4, singleBl b s = 0 := by
    intro b h
    unfold singleBl
    apply ite_eq_right
    intro he
    apply hs
    rw [he]
    exact (block_support h).2
  have hp : ∀ p ∈ products4, singlePr p s = 0 := by
    intro p h
    unfold singlePr
    apply ite_eq_right
    intro he
    apply hs
    rw [he]
    exact (product_support h).2.1
  have ht : ∀ t ∈ squares4, square t s = 0 := by
    intro t h
    unfold square
    apply ite_eq_right
    intro he
    apply hs
    rw [he]
    exact (square_support h).2.2
  rw [original,dot_zero _ _ _ hb,dot_zero _ _ _ hp,dot_zero _ _ _ ht,zero_add,zero_add]

theorem actual_model : Model (average original) :=
  averaged_model original original_zero (fun _ hm => single_eq hm)

theorem quad_terms (s : State) :
    quad original s = dot blocks4 tableBl (sorted s) + dot products4 tablePr (sorted s) +
      quad (dot squares4 square) s := by
  rw [← dot_quad blocks4 singleBl tableBl s (fun b => block_quad b s),
    ← dot_quad products4 singlePr tablePr s (fun p => product_quad p s)]
  unfold quad original
  ring

#print axioms single_eq
#print axioms original_zero
#print axioms actual_model
#print axioms quad_terms
end
end E128.L46Base
