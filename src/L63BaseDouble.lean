import L63BaseDirected

/- Fold both directed contributions into a single signed word before
   the eight-vertex enumeration. The two orientations are added, even
   when their entries have opposite signs. -/
namespace E128.L63Base
open E128.L46Base E128.L52Base E128.L41Base.Pack
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def doubleD (n i : ℕ) (l : Factors) :=
  packedD n i l + packedD n i (l.map Prod.swap)

theorem transposed (l : Factors) (i j : ℕ) :
    evalD (l.map Prod.swap) i j = evalD l j i := by
  simp only [evalD,List.map_map,Function.comp_def,Prod.swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact mul_comm _ _

theorem signed_sum (l : Factors) (h : safeD l = true) (i j : ℕ) :
    0 ≤ evalD l i j + evalD l j i + half ∧
      evalD l i j + evalD l j i + half < radix := by
  rw [safeD,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc : (l.length : ℤ) ≤ 64 := by exact_mod_cast h.1
  have ha := boundD l h.2 i j
  have hb := boundD l h.2 j i
  rw [abs_le] at ha hb
  norm_num at ha hb
  norm_num [half,radix]
  omega

theorem readDouble (n i : ℕ) (l : Factors) (h : safeD l = true) (j : ℕ) (hj : j < n) :
    readRow n (doubleD n i l) j = evalD l i j + evalD l j i := by
  have he : doubleD n i l = encode n (fun u => evalD l i u + evalD l u i) := by
    rw [doubleD,packedD_eq,packedD_eq,encode_plus]
    simp only [transposed]
  rw [readRow,he,pad,encode_plus]
  rw [digit_encode n _ (fun u _ => signed_sum l h i u) j hj,add_sub_cancel_right]

theorem bindDouble {k n : ℕ} {u : ℕ → Linear} {b : List IBlock} {r : List IProd}
    {c : List Test} {idx : Test → ℕ} {l : Factors} {words : List ℤ}
    (hc : (flags k).all (checkTest c n idx) = true)
    (hl : l = blocksD c u b ++ productsD c u r)
    (hs : safeD l = true)
    (hw : (List.range n).all (fun i => decide (words.getD i 0 = doubleD n i l)) = true)
    {p q : Test} (hp : validTest k p) (hq : validTest k q) :
    readRow n (words.getD (idx p) 0) (idx q) =
      directZ u b r (k,p,q) + directZ u b r (k,q,p) := by
  obtain ⟨hi,hi'⟩ := listed hc hp
  obtain ⟨hj,hj'⟩ := listed hc hq
  have he : words.getD (idx p) 0 = doubleD n (idx p) l :=
    of_decide_eq_true (List.all_eq_true.mp hw (idx p) (List.mem_range.mpr hi))
  rw [he,readDouble n (idx p) l hs (idx q) hj,hl,
    factors_eq k u b r hi' hj',factors_eq k u b r hj' hi']

#print axioms signed_sum
#print axioms readDouble
#print axioms bindDouble
end
end E128.L63Base
