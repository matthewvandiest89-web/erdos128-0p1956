import L38TopInflate
import L38TopValid

/-! Every generated extension is valid. Triangle-freeness is checked
    on the roots and then proved by extension with an independent set. -/
namespace E128.L38Top
open E128.L29 E128.L33Top E128.L35 E128.L36Top E128.Seven E128.L28
open E128.Eight (ext permN ext_lt adjC_ext_lo adjC_ext_hi indepB mem_I7 I7)
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 100000

def TriFree (n m : ℕ) : Prop :=
  ∀ a b c : ℕ, a < n → b < n → c < n →
    adjC m a b = true → adjC m b c = true → adjC m a c = true → False

theorem root_free : roots.all noTriangles = true := by decide +kernel
attribute [local irreducible] roots permN ext lastCell cellM adjC active signature pool owner

theorem extend_free {n m t : ℕ} (hm : m < 2 ^ cC n)
    (ht : TriFree n m) (hi : indepB n m t = true) :
    TriFree (n+1) (ext n m t) := by
  have pair {u v : ℕ} (hu : u < n) (hv : v < n)
      (huv : adjC (ext n m t) u v = true)
      (hun : adjC (ext n m t) u n = true) (hvn : adjC (ext n m t) v n = true) :
      False := by
    rw [adjC_ext_lo hm hu hv] at huv
    rw [adjC_ext_hi hm hu] at hun
    rw [adjC_ext_hi hm hv] at hvn
    have hh := (indepB_iff_all m t).mp hi
    rcases lt_trichotomy u v with h|h|h
    · exact Bool.false_ne_true ((hh u v h hv huv hun).symm.trans hvn)
    · subst v
      simp [adjC] at huv
    · rw [adjC_comm] at huv
      exact Bool.false_ne_true ((hh v u h hu huv hvn).symm.trans hun)
  intro a b c ha hb hc hab hbc hac
  have h₁ : a ≠ b := by rintro rfl; simp [adjC] at hab
  have h₂ : b ≠ c := by rintro rfl; simp [adjC] at hbc
  have h₃ : a ≠ c := by rintro rfl; simp [adjC] at hac
  by_cases ea : a = n
  · subst a
    rw [adjC_comm] at hab hac
    exact pair (by omega : b < n) (by omega : c < n) hbc hab hac
  by_cases eb : b = n
  · subst b
    rw [adjC_comm] at hbc
    exact pair (by omega : a < n) (by omega : c < n) hac hab hbc
  by_cases ec : c = n
  · subst c
    exact pair (by omega : a < n) (by omega : b < n) hab hac hbc
  have hA : a < n := by omega
  have hB : b < n := by omega
  have hC : c < n := by omega
  rw [adjC_ext_lo hm hA hB] at hab
  rw [adjC_ext_lo hm hB hC] at hbc
  rw [adjC_ext_lo hm hA hC] at hac
  exact ht a b c hA hB hC hab hbc hac

theorem last_independent {k a b : ℕ} (hk : k < 2^cC 7) (hb : b ∈ I7 k)
    (e : Bool) (hd : e = true → apart a b = true) :
    indepB 8 (ext 7 k a) (lastCell b e) = true := by
  obtain ⟨hl,hi⟩ := mem_I7 hb
  apply (indepB_iff_all _ _).mpr
  intro i j hij hj he hu
  have hi' : i < 7 := by omega
  rw [last_lo hl hi'] at hu
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hj'|hj'
  · subst j
    rw [adjC_ext_hi hk hi'] at he
    rw [last_hi hl]
    apply Bool.eq_false_iff.mpr
    intro ht
    have hd' := hd ht
    unfold apart at hd'
    have hh := List.all_eq_true.mp hd' i (List.mem_range.mpr hi')
    simp [he,hu] at hh
  · rw [adjC_ext_lo hk hi' hj'] at he
    rw [last_lo hl hj']
    exact (indepB_iff_all _ _).mp hi i j hij hj' he hu

theorem free_of_tri {m : ℕ} (h : TriFree 9 m) : free9 m = true := by
  unfold free9
  apply decide_eq_true
  intro i j l
  exact h i.val j.val l.val i.isLt j.isLt l.isLt

attribute [local irreducible] free9 valid9 raw rebuild

theorem valid_of_tri {m : ℕ} (h : TriFree 9 m) (hn : permN 9 m (fun i => i) = m) :
    valid9 m = true := by
  rw [valid9,Bool.and_eq_true]
  exact ⟨free_of_tri h,beq_iff_eq.mpr hn⟩

theorem extension_good {k a b : ℕ} (hk : k ∈ roots) (ha : a ∈ I7 k) (hb : b ∈ I7 k)
    (hle : a ≤ b) (e : Bool) (hd : e = true → apart a b = true) :
    Good (k,a,b,e) := by
  have hshape := List.all_eq_true.mp all_shapes k hk
  rw [shape,Bool.and_eq_true,decide_eq_true_eq] at hshape
  have hfree := List.all_eq_true.mp root_free k hk
  obtain ⟨ha',hi⟩ := mem_I7 ha
  have hb' := (mem_I7 hb).1
  have ht : TriFree 7 k := by
    intro u v w hu hv hw
    exact unordered hfree (by omega : u < 9) (by omega : v < 9) (by omega : w < 9)
  have ht' := extend_free hshape.1 ht hi
  have ht'' : TriFree 9 (ext 8 (ext 7 k a) (lastCell b e)) :=
    extend_free (ext_lt hshape.1 ha') ht' (last_independent hshape.1 hb e hd)
  refine ⟨?_,raw_rebuild hshape.1 ha' hb' e,?_⟩
  · simp [canon,min_eq_left hle,max_eq_right hle]
  · refine valid_of_tri ?_ (norm_rebuild hk ha' hb' e)
    rw [rebuild_ext]
    exact ht''

theorem pool_good {s : Sig} (hs : s ∈ pool) : Good s := by
  unfold pool at hs
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hs)
  unfold extensions at h
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  by_cases hle : a ≤ b
  · rw [ite_eq_left hle] at h
    by_cases hd : apart a b = true
    · rw [ite_eq_left hd] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact extension_good hk ha hb hle false (fun _ => hd)
      · exact extension_good hk ha hb hle true (fun _ => hd)
    · rw [ite_eq_right hd] at h
      obtain rfl := List.mem_singleton.mp h
      exact extension_good hk ha hb hle false (by simp)
  · rw [ite_eq_right hle] at h
    simp at h

def filed (r : ℕ) := pool.filter fun s => owner s = r

theorem filed_routing : Routing filed where
  stored := by
    intro r s hs
    obtain ⟨hp,ho⟩ := Finset.mem_filter.mp hs
    exact ⟨pool_good hp,ho⟩
  full := by
    intro s ha hg
    exact Finset.mem_filter.mpr ⟨complete ha hg,rfl⟩

#print axioms root_free
#print axioms extend_free
#print axioms pool_good
#print axioms filed_routing
end
end E128.L38Top
