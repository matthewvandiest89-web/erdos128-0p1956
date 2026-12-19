import L44BaseDigits
import L43BaseBlocks

/- Partition the ordered pool by its original six-root prefix. Every
   stream is a list without repetition. Its two integer totals can
   therefore be checked independently and added exactly once. -/
namespace E128.L44Base
open E128.L29 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L38Cubes E128.L40Base E128.L41Base E128.L41Base.Pack E128.L43Base
open E128.L38Outer (code)
open Finset
noncomputable section
set_option maxHeartbeats 820000
set_option maxRecDepth 100000

def descendants (k : ℕ) := (children 6 k).flatMap (children 7)
def stream (l : List ℕ) := (l.flatMap descendants).filter fun m => decide (ordered m)
theorem roots_distinct : roots6.Nodup := by decide +kernel

attribute [local irreducible] roots6 genD pool orderedPool table6 channels

theorem child_distinct {n k : ℕ} (hk : k ∈ genD n) : (children n k).Nodup := by
  unfold children
  refine List.Nodup.map (fun a b h => ?_) ((List.nodup_range).filter _)
  have he := congrArg (· / 2 ^ cC n) h
  simp only [ext_div (genD_lt n k hk)] at he
  exact he

theorem root_prefix {k m : ℕ} (hk : k ∈ roots6) (hm : m ∈ descendants k) :
    m % 2^cC 6 = k := by
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hm
  exact (double_prefix (root_mem hk) hx hm).2

theorem desc_distinct {k : ℕ} (hk : k ∈ roots6) : (descendants k).Nodup := by
  have hc : ∀ a ∈ children 6 k, a ∈ genD 7 :=
    fun a ha => gen_step.mpr ⟨k,root_mem hk,ha⟩
  rw [descendants,List.nodup_flatMap]
  refine ⟨fun a ha => child_distinct (hc a ha),?_⟩
  refine List.Nodup.pairwise_of_forall_ne (child_distinct (root_mem hk)) fun a ha b hb hab => ?_
  intro x hxa hxb
  exact hab ((prefix_eq (hc a ha) hxa).symm.trans (prefix_eq (hc b hb) hxb))

theorem distinct : (stream roots6).Nodup := by
  unfold stream
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun a ha => desc_distinct ha,?_⟩
  refine List.Nodup.pairwise_of_forall_ne roots_distinct fun a ha b hb hab => ?_
  intro x hxa hxb
  exact hab ((root_prefix ha hxa).symm.trans (root_prefix hb hxb))

theorem as_pool : (stream roots6).toFinset = orderedPool := by
  ext m
  rw [stream,List.mem_toFinset,List.mem_filter,orderedPool,mem_filter,pool,List.mem_toFinset]
  rw [decide_eq_true_eq] <;> rfl

abbrev Pair := ℤ × ℤ
def contribution (z : ℕ → ℤ) (g : ℕ) : Pair :=
  let v := residual z g
  (|v|,v * radix^(slot (owner8 g)))

def localScore (q : Block) := E128.L43Base.score fun _ => q
def portion (q : Block) (k : ℕ) : Pair :=
  ((stream [k]).map (contribution (localScore q))).sum
def result (data : ℕ → Block) : Pair :=
  (roots6.map (fun k => portion (data k) k)).sum

attribute [local irreducible] descendants rawSig owner8 known slot radix

theorem local_eq (data : ℕ → Block) {k g : ℕ} (hk : k ∈ roots6) (hg : g ∈ stream [k]) :
    contribution (E128.L43Base.score data) g = contribution (localScore (data k)) g := by
  have hd : g ∈ descendants k := by simpa [stream] using (List.mem_filter.mp hg).1
  have h : (rawSig g).1 = k := by
    unfold rawSig
    exact root_prefix hk hd
  have he : E128.L43Base.score data g = localScore (data k) g := by
    simp only [localScore,E128.L43Base.score,h]
  simp only [contribution,residual,he]

theorem split_stream (data : ℕ → Block) (l : List ℕ) (hl : ∀ k ∈ l, k ∈ roots6) :
    ((stream l).map (contribution (E128.L43Base.score data))).sum =
      (l.map (fun k => portion (data k) k)).sum := by
  induction l with
  | nil => simp [stream]
  | cons k l ih =>
    have hk := hl k (by simp)
    have ht := ih (fun a ha => hl a (List.mem_cons_of_mem k ha))
    have hc : stream (k::l) = stream [k] ++ stream l := by
      simp only [stream,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_append]
    have hl' : (stream [k]).map (contribution (E128.L43Base.score data)) =
        (stream [k]).map (contribution (localScore (data k))) :=
      List.map_congr_left (fun g hg => local_eq data hk hg)
    rw [hc,List.map_append,List.sum_append,ht,List.map_cons,List.sum_cons,portion,hl']

theorem components (l : List ℕ) (z : ℕ → ℤ) :
    (l.map (contribution z)).sum =
      ((l.map fun g => |residual z g|).sum,
       (l.map fun g => residual z g * radix^(slot (owner8 g))).sum) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rfl

attribute [local irreducible] stream residual E128.L38Outer.code expected budget amount total

theorem result_eq (data : ℕ → Block) :
    result data = (absolute (E128.L43Base.score data),combined slot (E128.L43Base.score data)) := by
  rw [result,← split_stream data roots6 (fun _ h => h),components,
    ← List.sum_toFinset _ distinct,← List.sum_toFinset _ distinct,as_pool] <;> rfl

theorem h6_of_stream (data : ℕ → Block) (h : ∀ k ∈ roots6, Ready k (data k))
    (ht : result data = (budget,code radix 410 expected)) : Need table6 sixTerm := by
  rw [result_eq] at ht
  exact h6_of_totals (E128.L43Base.score data) (fun _ hm _ => le_of_eq (score_eq data h hm))
    (congrArg Prod.fst ht) (congrArg Prod.snd ht)

#print axioms distinct
#print axioms as_pool
#print axioms result_eq
#print axioms h6_of_stream
end
end E128.L44Base
