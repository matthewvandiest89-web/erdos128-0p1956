import L46OddPool
import L46OddSlots

/- Assemble the seven-root column from 91 signed pairs, one per
   canonical prefix. The mass may be supplied by the five-root column. -/
namespace E128.L46Odd
open E128.L29 E128.L30 E128.L33Top E128.L36Top
open E128.L38Top (H7 packed_column contribution)
open E128.L38Outer (code)
open E128.Eight (I7)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

abbrev Totals7 := ℤ × ℤ
def targetScale : ℕ := 25*10^120
def token7 (B : ℤ) (f : Sig → ℤ) (s : Sig) : Totals7 :=
  (|contribution f s|, contribution f s * B^(slot9 (owner s)))
def portion7 (B : ℤ) (d : Block7) (k : ℕ) :=
  ((walk7 k).map (token7 B (score7 d))).sum
def chunk7 (B : ℤ) (d : Block7) (k : ℕ) (rows : List ℕ) :=
  ((rows.flatMap (line7 k)).map (token7 B (score7 d))).sum

theorem portion7_chunks (B : ℤ) (d : Block7) (k : ℕ) (l : List (List ℕ))
    (h : I7 k = l.flatten) :
    portion7 B d k = (l.map (chunk7 B d k)).sum := by
  rw [portion7,walk7,h]
  clear h
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.flatten_cons,List.flatMap_append,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]
    rfl

attribute [local irreducible] owner roots slot9 pool walk7 score7 value R9 table autCount

theorem local7 (B : ℤ) (d : ℕ → Block7) {k : ℕ} {s : Sig} (hs : s ∈ walk7 k) :
    token7 B (global7 d) s = token7 B (score7 (d k)) s := by
  simp only [token7,contribution,global7,(origin_walk hs).1]

theorem split7 (B : ℤ) (d : ℕ → Block7) (ks : List ℕ) :
    ((ks.flatMap walk7).map (token7 B (global7 d))).sum =
      (ks.map fun k => portion7 B (d k) k).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have he : (walk7 k).map (token7 B (global7 d)) =
        (walk7 k).map (token7 B (score7 (d k))) :=
      List.map_congr_left (fun _ hs => local7 B d hs)
    rw [List.flatMap_cons,List.map_append,List.sum_append,he,ih,List.map_cons,List.sum_cons]
    rfl

theorem tokens7 (B : ℤ) (f : Sig → ℤ) (l : List Sig) :
    (l.map (token7 B f)).sum =
      ((l.map fun s => |contribution f s|).sum,
       (l.map fun s => contribution f s * B^(slot9 (owner s))).sum) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rfl

theorem subtotals7 (B : ℤ) (d : ℕ → Block7) (t : ℕ → Totals7)
    (ht : ∀ k ∈ roots, portion7 B (d k) k = t k) :
    (roots.map t).sum =
      (∑ s ∈ pool, |contribution (global7 d) s|,
       ∑ s ∈ pool, contribution (global7 d) s * B^(slot9 (owner s))) := by
  have he : roots.map (fun k => portion7 B (d k) k) = roots.map t :=
    List.map_congr_left ht
  rw [← he,← split7]
  change (stream7.map (token7 B (global7 d))).sum = _
  rw [tokens7,← List.sum_toFinset _ stream7_nodup,← List.sum_toFinset _ stream7_nodup,
    stream7_pool]

theorem h7_of_subtotals (d : ℕ → Block7) (t : ℕ → Totals7) (N W : ℕ → ℤ)
    (B H : ℤ) (hb : 0 < B) (hh : H+H ≤ B)
    (hd : ∀ k ∈ roots, Active7 k (d k))
    (ht : ∀ k ∈ roots, portion7 B (d k) k = t k)
    (hm : ∀ r ∈ R9, (autCount r : ℤ) * N (slot9 r) = 362880)
    (hs : (roots.map t).sum.1 < H)
    (hw : ∀ i < 1897, 0 ≤ W i + H ∧ W i + H < B)
    (he : (roots.map t).sum.2 = code B 1897 W)
    (hc : ∀ x ∈ table, x.a ≠ 0 →
      x.a * N (slot9 x.mask) * (targetScale : ℤ) ≤ 50000000 * W (slot9 x.mask)) :
    ∀ x ∈ table, TopBound x := by
  rw [subtotals7 B d t ht] at hs he
  refine packed_column hb hh slot9 (fun r hr => (indexed9 r hr).1) unique9
    (fun r => N (slot9 r)) hm (global7 d) targetScale (by norm_num [targetScale])
    ?_ W hs hw he hc
  intro s h
  have hc7 : (targetScale : ℚ) = (H7 : ℚ) := by norm_num [targetScale,H7]
  rw [hc7]
  exact global7_le d hd h

#print axioms portion7_chunks
#print axioms subtotals7
#print axioms h7_of_subtotals
end
end E128.L46Odd
