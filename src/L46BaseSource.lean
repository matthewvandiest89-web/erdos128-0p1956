import L46BaseProject

/- Determine the actual support from the low-index metadata already
   checked with the certificate, without traversing the 11,748 raw rows. -/
namespace E128.L46Base
open E128.L27 E128.L28 E128.L29 E128.L30 E128.L38Join
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def blocks4 := blk220b.filter fun b => !((rowAt b.1).1 == 5)
def products4 := prods.filter fun p => !((rowAt p.2.1).1 == 5)
def squares4 := afterTwo.filter fun b => b.1 == 4
def validKey (q : ℕ × ℕ) := decide (q.1 ≤ 5 → q.1 ≠ 5 → q.1 = 4 ∧ q.2 ∈ roots4)
def validSq (q : Sq) := decide (q.1 = 4 ∧ q.2.1 = 2 ∧ q.2.2.1 ∈ roots4)

theorem low_ok : lowKeys.all validKey = true := by decide +kernel
theorem sq_ok : squares4.all validSq = true := by decide +kernel

attribute [local irreducible] lowKeys rowAt rows220b blk220b prods roots4 afterTwo

theorem meta_ok {i : ℕ} (h1 : 10200 ≤ i) (h2 : i-10200 < lowKeys.length)
    (h3 : (lowKeys.getD (i-10200) (0,0)).1 ≤ 5)
    (h4 : (!((rowAt i).1 == 5)) = true) :
    (rowAt i).1 = 4 ∧ (rowAt i).2.rkey ∈ roots4 := by
  have he := (rowAt_low h1 h2).2
  have hm : keyOf (rowAt i) ∈ lowKeys := by
    rw [he,List.getD_eq_getElem _ _ h2]
    exact List.getElem_mem h2
  have ht := List.all_eq_true.mp low_ok _ hm
  rw [validKey,decide_eq_true_eq,keyOf_fst,keyOf_snd] at ht
  rw [← he,keyOf_fst] at h3
  apply ht h3
  intro h
  simp [h] at h4

theorem block_support {b : Bl} (hb : b ∈ blocks4) :
    (rowAt b.1).1 = 4 ∧ (rowAt b.1).2.rkey ∈ roots4 := by
  obtain ⟨hm,h4⟩ := List.mem_filter.mp hb
  have h := List.all_eq_true.mp blkOK2_true b hm
  simp only [blkP,Bool.and_eq_true,decide_eq_true_eq] at h
  exact meta_ok h.1.1 h.1.2 h.2 h4

theorem product_support {p : Pr} (hp : p ∈ products4) :
    (rowAt p.2.1).1 = 4 ∧ (rowAt p.2.1).2.rkey ∈ roots4 ∧
    keyOf (rowAt p.2.1) = keyOf (rowAt p.2.2) := by
  obtain ⟨hm,h4⟩ := List.mem_filter.mp hp
  have h := List.all_eq_true.mp prodOK2_true p hm
  simp only [prodP,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h5⟩,he⟩,hr⟩ := h
  have hk := meta_ok h1 h2 hr h4
  refine ⟨hk.1,hk.2,?_⟩
  rw [(rowAt_low h1 h2).2,(rowAt_low h3 h5).2,he]

theorem square_support {s : Sq} (hs : s ∈ squares4) :
    s.1 = 4 ∧ s.2.1 = 2 ∧ s.2.2.1 ∈ roots4 :=
  of_decide_eq_true (List.all_eq_true.mp sq_ok s hs)

#print axioms low_ok
#print axioms block_support
#print axioms product_support
#print axioms square_support
end
end E128.L46Base
