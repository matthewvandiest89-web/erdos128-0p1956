import L40BaseRoots
import L38BaseCubes
import L38TopValid

/- Replace the eight-point permutation sum by a single classification of
   the two-step extensions of active six-root masks. -/
namespace E128.L40Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open E128.L38Cubes
open E128.L38Top (noTriangles free_of_noTriangles)
open E128.L35 (graph9 free9)
open Finset
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 100000

def rootValid (k : ℕ) := noTriangles k && (permN 6 k (fun i => i) == k)
theorem roots_valid : roots6.all rootValid = true := by decide +kernel
theorem reps_valid : T8.toList.all noTriangles = true := by decide +kernel

attribute [local irreducible] T8 roots6 genD noTriangles

theorem relabel_mem {n m : ℕ} (hn : n ≤ 9) (ht : noTriangles m = true)
    (σ : Fin n → Fin n) : permN n m σ ∈ genD n := by
  have hf := free_of_noTriangles ht
  unfold free9 at hf
  letI : DecidableRel (graph9 m).Adj := fun i j =>
    inferInstanceAs (Decidable (adjC m i j = true))
  have hg : ∀ a b c, (graph9 m).Adj a b → (graph9 m).Adj b c → ¬ (graph9 m).Adj a c :=
    of_decide_eq_true hf
  let f : Fin n → Fin 9 := fun i => Fin.castLE hn (σ i)
  have he : TmC (graph9 m) n f = permN n m σ := by
    unfold TmC permN
    apply congrArg (maskC n)
    funext i j
    change decide (adjC m (σ i) (σ j) = true) = adjC m (σ i) (σ j)
    simp
  rw [← he]
  exact TmC_mem_genD (graph9 m) hg n f

theorem root_mem {k : ℕ} (hk : k ∈ roots6) : k ∈ genD 6 := by
  have h := List.all_eq_true.mp roots_valid k hk
  rw [rootValid,Bool.and_eq_true] at h
  have hg := relabel_mem (by decide : 6 ≤ 9) h.1 (fun i => i)
  rw [eq_of_beq h.2] at hg
  exact hg

theorem orbit_mem {r m : ℕ} (hr : r ∈ T8.toList) (hm : m ∈ orbit8 r) :
    m ∈ genD 8 := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hm
  exact relabel_mem (by decide : 8 ≤ 9) (List.all_eq_true.mp reps_valid r hr) σ

def children (n m : ℕ) := ((List.range (2^n)).filter (indepB n m)).map (E128.Eight.ext n m)

theorem gen_step {n m : ℕ} : m ∈ genD (n+1) ↔ ∃ k ∈ genD n, m ∈ children n k := by
  rw [genD_succ,List.mem_flatMap] <;> rfl

theorem prefix_eq {n k m : ℕ} (hk : k ∈ genD n) (hm : m ∈ children n k) :
    m % 2^cC n = k := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact ext_mod (genD_lt _ _ hk)

def pool : Finset ℕ := (roots6.flatMap fun k =>
  (children 6 k).flatMap (children 7)).toFinset

theorem double_prefix {k x m : ℕ} (hk : k ∈ genD 6)
    (hx : x ∈ children 6 k) (hm : m ∈ children 7 x) :
    m ∈ genD 8 ∧ m % 2^cC 6 = k := by
  have hg : x ∈ genD 7 := gen_step.mpr ⟨k,hk,hx⟩
  refine ⟨gen_step.mpr ⟨x,hg,hm⟩,?_⟩
  have h1 := prefix_eq hg hm
  have h2 := prefix_eq hk hx
  rw [← Nat.mod_mod_of_dvd m (by decide : 2^cC 6 ∣ 2^cC 7),h1,h2]

theorem pool_exact (m : ℕ) : m ∈ pool ↔ m ∈ genD 8 ∧ m % 2^cC 6 ∈ roots6 := by
  rw [pool,List.mem_toFinset,List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨hg,he⟩ := double_prefix (root_mem hk) hx hm
    rw [he]
    exact ⟨hg,hk⟩
  · rintro ⟨hg,ha⟩
    obtain ⟨x,hx,hm⟩ := gen_step.mp hg
    obtain ⟨k,hk,hk'⟩ := gen_step.mp hx
    have he := (double_prefix hk hk' hm).2
    rw [he] at ha
    exact ⟨k,ha,List.mem_flatMap.mpr ⟨x,hk',hm⟩⟩

attribute [local irreducible] pool permN cube inverse8

theorem filed_iff {r m : ℕ} (hr : r ∈ T8.toList) (hg : m ∈ genD 8) :
    owner8 m = r ↔ m ∈ orbit8 r := by
  constructor
  · intro h
    obtain ⟨σ,he⟩ := (locate hg).2
    rw [h] at he
    exact mem_image.mpr ⟨σ,mem_univ _,he⟩
  · intro h
    obtain ⟨σ,_,rfl⟩ := mem_image.mp h
    unfold owner8 move8
    rw [cube_perm]
    exact owner_rep r hr

def filed (r : ℕ) := pool.filter fun m => owner8 m = r

theorem filed_exact {r : ℕ} (hr : r ∈ T8.toList) :
    filed r = (orbit8 r).filter fun m => m % 2^cC 6 ∈ roots6 := by
  ext m
  rw [filed,mem_filter,mem_filter,pool_exact]
  constructor
  · rintro ⟨⟨hg,ha⟩,he⟩
    exact ⟨(filed_iff hr hg).mp he,ha⟩
  · rintro ⟨ho,ha⟩
    have hg := orbit_mem hr ho
    exact ⟨⟨hg,ha⟩,(filed_iff hr hg).mpr ho⟩

theorem pool_score {r : ℕ} (hr : r ∈ T8.toList) :
    (∑ g ∈ filed r, channels (rawSig g)) = labellingScore r := by
  rw [filed_exact hr,labellingScore,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m % 2^cC 6 ∈ roots6
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact (unsupported (s:=rawSig m) h).symm

theorem need_by_pool (h : ∀ r ∈ T8.toList,
    2*(table6.read r : ℚ)*(orbit8 r).card ≤
    100000000000000*40320*∑ m ∈ filed r, channels (rawSig m)) :
    Need table6 sixTerm := by
  apply need_by_mass
  intro r hr
  rw [← pool_score hr]
  exact h r hr

#print axioms roots_valid
#print axioms reps_valid
#print axioms pool_exact
#print axioms filed_exact
#print axioms pool_score
#print axioms need_by_pool
end
end E128.L40Base
