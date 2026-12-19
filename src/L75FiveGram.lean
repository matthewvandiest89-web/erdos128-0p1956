import L69BasePack
import L66BaseJump
import L68FiveRows

/- Compress the actual five-root Gram vectors to valid cell coordinates.
   The four-root word reader returns minus twice the desired dot product.
   The sign is therefore reversed in the five-root block contribution. -/
namespace E128.L75Five
open E128.L33Five (Pair)
open E128.L38Five (cells pairs)
open E128.L38Base (IntFamily dotZ)
open E128.L56Five.Z (IBlock IProd Linear K rowZ blTerm prTerm entry)
open E128.L41Base.Pack (readRow read_exact pad)
open E128.L46Odd (admissible row7 same_dot)
open E128.L66Base (jump jump_eq)
open E128.L69Base (factors cached cached_eq)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def project (s : List ℕ) (l : IntFamily) : IntFamily :=
  l.map fun q => (q.1,s.map (fun a => q.2.getD a 0))

def chart (s : List ℕ) (n : ℕ) (idx : ℕ → ℕ) := s.all fun a =>
  decide (idx a < n ∧ s[idx a]? = some a)

private theorem projected {s : List ℕ} {a i : ℕ} (v : List ℤ)
    (hi : s[i]? = some a) :
    (s.map (fun x => v.getD x 0)).getD i 0 = v.getD a 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,hi]

theorem dot_project {s : List ℕ} {a b i j : ℕ} (l : IntFamily)
    (hi : s[i]? = some a) (hj : s[j]? = some b) :
    dotZ (project s l) i j = dotZ l a b := by
  unfold dotZ project
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply,projected q.2 hi,projected q.2 hj]

theorem member {s : List ℕ} {n a : ℕ} {idx : ℕ → ℕ}
    (h : chart s n idx = true) (ha : a ∈ s) :
    idx a < n ∧ s[idx a]? = some a := by
  unfold chart at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ ha)

theorem coords {k : ℕ} {y : Pair} (hy : y ∈ pairs k) :
    y.1 ∈ cells k ∧ y.2.1 ∈ cells k := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hy
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hm
  split at h
  · split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    · rcases h with rfl | rfl <;> exact ⟨ha,hb⟩
    · subst y
      exact ⟨ha,hb⟩
  · simp at h

def wordOK (l : IntFamily) (ws words : List ℤ) (i : ℕ) :=
  decide (words.getD i 0 = cached i l ws)

def gram (idx : ℕ → ℕ) (offset : ℤ) (words : List ℤ) (a b : ℕ) :=
  jump offset (words.getD (idx a) 0) (idx b)

def block (u : ℕ → Linear) (idx : ℕ → ℕ) (offset : ℤ) (words : List ℤ)
    (x y : Pair) (b : IBlock) :=
  rowZ (u b.1) x * (-K * gram idx offset words y.1 y.2.1)

attribute [local irreducible] cells pairs dotZ row7 pad admissible cached factors

theorem read_gram {k n : ℕ} {idx : ℕ → ℕ} {l : IntFamily}
    {ws words : List ℤ} {offset : ℤ}
    (ht : chart (cells k) n idx = true)
    (hv : admissible (project (cells k) l) = true)
    (hf : ws = factors n (project (cells k) l))
    (hw : (List.range n).all (wordOK (project (cells k) l) ws words) = true)
    (ho : offset = pad n)
    {a b : ℕ} (ha : a ∈ cells k) (hb : b ∈ cells k) :
    gram idx offset words a b = -2 * dotZ l a b := by
  obtain ⟨hi,hia⟩ := member ht ha
  obtain ⟨hj,hjb⟩ := member ht hb
  have he := List.all_eq_true.mp hw (idx a) (List.mem_range.mpr hi)
  rw [wordOK,decide_eq_true_eq] at he
  rw [gram,ho,jump_eq,he,cached_eq hf,row7]
  unfold admissible at hv
  rw [read_exact _ _ _ hv _ hj,same_dot,dot_project l hia hjb]

theorem block_ok {k : ℕ} {idx : ℕ → ℕ} {offset : ℤ} {words : List ℤ} {b : IBlock}
    (hg : ∀ a ∈ cells k, ∀ c ∈ cells k,
      gram idx offset words a c = -2 * dotZ b.2 a c)
    (u : ℕ → Linear) (x y : Pair) (hy : y ∈ pairs k) :
    block u idx offset words x y b = blTerm u x y b := by
  obtain ⟨hi,hj⟩ := coords hy
  rw [block,hg _ hi _ hj,blTerm]
  ring

theorem replace_head {k : ℕ} {idx : ℕ → ℕ} {offset : ℤ}
    {words : List ℤ} {b : IBlock}
    (hg : ∀ a ∈ cells k, ∀ c ∈ cells k,
      gram idx offset words a c = -2 * dotZ b.2 a c)
    (u : ℕ → Linear) (bs : List IBlock) (ps : List IProd)
    (x y : Pair) (hy : y ∈ pairs k) :
    block u idx offset words x y b + entry u bs ps x y =
      entry u (b::bs) ps x y := by
  rw [block_ok hg u x y hy]
  simp only [entry,List.map_cons,List.sum_cons,add_assoc]

#print axioms dot_project
#print axioms coords
#print axioms read_gram
#print axioms block_ok
#print axioms replace_head
end
end E128.L75Five
