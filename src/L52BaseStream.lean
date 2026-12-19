import L52BaseTotals

/- Split a single root into independent batches of seven-vertex prefixes.
   Eliminate the reversed first pairs before generating the last two vertices.
   The final test still includes all three orientation conditions. -/
namespace E128.L52Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L38Cubes E128.L40Base E128.L46Base
open E128.L41Base.Pack (radix)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def selected6 (k : ℕ) := (flags k).filter fun f => decide (inside (unpack4 f) ≠ 0)
def forest (k : ℕ) := (selected6 k).flatMap (children 6)
def leaves (l : List ℕ) := (l.flatMap (children 7)).filter retain

theorem valid4 : roots4.all (fun k => decide (k ∈ genD 4)) = true := by decide +kernel

attribute [local irreducible] owner8 roots4 genD
private theorem child_distinct {n k : ℕ} (hk : k ∈ genD n) : (children n k).Nodup := by
  unfold children
  refine List.Nodup.map (fun a b h => ?_) ((List.nodup_range).filter _)
  have he := congrArg (· / 2 ^ cC n) h
  simp only [ext_div (genD_lt n k hk)] at he
  exact he

structure Level (n : ℕ) (l : List ℕ) : Prop where
  clean : l.Nodup
  sound : ∀ a ∈ l, a ∈ genD n

theorem grow {n : ℕ} {l : List ℕ} (h : Level n l) :
    Level (n+1) (l.flatMap (children n)) := by
  constructor
  · rw [List.nodup_flatMap]
    refine ⟨fun a ha => child_distinct (h.sound a ha),?_⟩
    refine List.Nodup.pairwise_of_forall_ne h.clean fun a ha b hb hab => ?_
    intro x hxa hxb
    exact hab ((prefix_eq (h.sound _ ha) hxa).symm.trans (prefix_eq (h.sound _ hb) hxb))
  · intro x hx
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hx
    exact gen_step.mpr ⟨a,h.sound a ha,he⟩

theorem level6 {k : ℕ} (hk : k ∈ roots4) : Level 6 (selected6 k) := by
  have hm : k ∈ genD 4 := of_decide_eq_true (List.all_eq_true.mp valid4 k hk)
  have h : Level 5 (children 4 k) :=
    ⟨child_distinct hm,fun _ ha => gen_step.mpr ⟨k,hm,ha⟩⟩
  have h' : Level 6 (flags k) := grow h
  exact ⟨h'.clean.filter _,fun _ ha => h'.sound _ (List.mem_filter.mp ha).1⟩

theorem leaf_distinct {k : ℕ} (hk : k ∈ roots4) : (leaves (forest k)).Nodup :=
  (grow (grow (level6 hk))).clean.filter _

theorem first_kept {m : ℕ} (hm : m ∈ pool4) : first6 m ∈ selected6 (first4 m) := by
  have hg := in_pool hm
  refine List.mem_filter.mpr ⟨origin6 hg,decide_eq_true ?_⟩
  rw [← prefix_flag hg,unpack_flag (p:=pair m 4 5)
    (show first4 m < 64 from Nat.mod_lt m (by decide : 0 < 2^cC 4))
    (smallCell m 4) (smallCell m 5)]
  exact (retained hm).2.1.2

theorem as_slice {k : ℕ} (hk : k ∈ roots4) : (leaves (forest k)).toFinset = slice4 k := by
  ext m
  rw [leaves,List.mem_toFinset,List.mem_filter,List.mem_flatMap,slice4,Finset.mem_filter]
  constructor
  · rintro ⟨⟨x,hx,h⟩,ht⟩
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    have hh := double_prefix ((level6 hk).sound f hf) hx h
    refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh.1,ht⟩,?_⟩
    obtain ⟨a,ha,hf'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hf).1
    have hg : k ∈ genD 4 := of_decide_eq_true (List.all_eq_true.mp valid4 k hk)
    have hg' : a ∈ genD 5 := gen_step.mpr ⟨k,hg,ha⟩
    unfold first4
    rw [← Nat.mod_mod_of_dvd m (by decide : 2^cC 4 ∣ 2^cC 6),hh.2,
      ← Nat.mod_mod_of_dvd f (by decide : 2^cC 4 ∣ 2^cC 5),prefix_eq hg' hf',prefix_eq hg ha]
  · rintro ⟨hm,rfl⟩
    obtain ⟨x,hx,h⟩ := gen_step.mp (in_pool hm)
    obtain ⟨f,hf,hx⟩ := gen_step.mp hx
    have he : first6 m = f := (double_prefix hf hx h).2
    have hf' := first_kept hm
    rw [he] at hf'
    exact ⟨⟨x,List.mem_flatMap.mpr ⟨f,hf',hx⟩,h⟩,(Finset.mem_filter.mp hm).2⟩

abbrev Tot := ℤ × ℤ
def contribution (z : KeyMatrix) (m : ℕ) : Tot :=
  let v := delta4 (score z) m
  (|v|,v * radix^(E128.L44Base.slot (owner8 m)))
def portion (z : KeyMatrix) (l : List ℕ) : Tot :=
  ((leaves l).map (contribution z)).sum

attribute [local irreducible] delta4 E128.L44Base.slot
theorem components (z : KeyMatrix) (l : List ℕ) :
    (l.map (contribution z)).sum =
      ((l.map (track false (score z))).sum,(l.map (track true (score z))).sum) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rfl

theorem whole {k : ℕ} (hk : k ∈ roots4) (z : KeyMatrix) :
    portion z (forest k) = subtotal k z := by
  rw [portion,components,← List.sum_toFinset _ (leaf_distinct hk),
    ← List.sum_toFinset _ (leaf_distinct hk),as_slice hk] <;> rfl

theorem append (z : KeyMatrix) (l r : List ℕ) :
    portion z (l ++ r) = portion z l + portion z r := by
  simp only [portion,leaves,List.flatMap_append,List.filter_append,List.map_append,List.sum_append]

theorem merge {z : KeyMatrix} {l r : List ℕ} {a b : Tot}
    (hl : portion z l = a) (hr : portion z r = b) : portion z (l ++ r) = a + b := by
  rw [append,hl,hr]

#print axioms as_slice
#print axioms leaf_distinct
#print axioms whole
#print axioms merge
end
end E128.L52Base
