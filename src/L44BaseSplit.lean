import L44BaseStream

/- Optional subdivision by the first extension. Each chunk has a fixed
   source list, so no filtering of the full 20,367-element pool is needed. -/
namespace E128.L44Base
open E128.L36Base E128.L38Join E128.L40Base E128.L41Base.Pack E128.L43Base
open E128.L38Outer (code)
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 100000

def part (q : Block) (xs : List ℕ) : Pair :=
  (((xs.flatMap (children 7)).filter fun g => decide (ordered g)).map
    (contribution (localScore q))).sum

theorem part_append (q : Block) (xs ys : List ℕ) :
    part q (xs ++ ys) = part q xs + part q ys := by
  simp only [part,List.flatMap_append,List.filter_append,List.map_append,List.sum_append]

theorem part_flat (q : Block) (l : List (List ℕ)) :
    part q l.flatten = (l.map (part q)).sum := by
  induction l with
  | nil => simp [part]
  | cons xs l ih =>
    rw [List.flatten_cons,part_append,ih,List.map_cons,List.sum_cons]

theorem by_chunks (q : Block) (k : ℕ) (l : List (List ℕ))
    (h : children 6 k = l.flatten) : portion q k = (l.map (part q)).sum := by
  rw [← part_flat,← h]
  simp only [portion,stream,List.flatMap_cons,List.flatMap_nil,List.append_nil,descendants,part]

attribute [local irreducible] roots6 portion part E128.L38Outer.code radix expected budget table6

theorem h6_of_subtotals (data : ℕ → Block) (t : ℕ → Pair)
    (h : ∀ k ∈ roots6, Ready k (data k))
    (hp : ∀ k ∈ roots6, portion (data k) k = t k)
    (ht : (roots6.map t).sum = (budget,code radix 410 expected)) : Need table6 sixTerm := by
  apply h6_of_stream data h
  have he : roots6.map (fun k => portion (data k) k) = roots6.map t :=
    List.map_congr_left hp
  rw [result,he,ht]

#print axioms by_chunks
#print axioms h6_of_subtotals
end
end E128.L44Base
