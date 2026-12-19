import L33FiveCode
/-! Read the five-root rows using only the blocks and products at the active
root key. This is the filtering step in incidence.cpp and exact.py. -/
namespace E128.L33Five
open E128.L30 E128.L29 E128.L27 Finset
open E128.Eight (permN)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
attribute [local irreducible] blocks products rows220b rowAt blk220b prods

def blocksAt (k : ℕ) : List Bl :=
  blocks.filter fun b => decide (k = (rowAt b.1).2.rkey)
def productsAt (k : ℕ) : List Pr :=
  products.filter fun p => decide (k = (rowAt p.2.1).2.rkey)

def bEntry (s : Sig) (b : Bl) : ℚ :=
  rowSum (rowAt b.1).2 s.2.1 * (2*gram b.2 s.2.2)
def pEntry (s : Sig) (p : Pr) : ℚ :=
  rowSum (rowAt p.2.1).2 s.2.1 * (-p.1 * rowSum (rowAt p.2.2).2 s.2.2)

def filteredVal (s : Sig) : ℚ :=
  ((blocksAt s.1).map (bEntry s)).sum + ((productsAt s.1).map (pEntry s)).sum

def active (k : ℕ) : Bool := !(blocksAt k).isEmpty || !(productsAt k).isEmpty

theorem select_sum {α : Type} (l : List α) (k : ℕ) (rk : α → ℕ) (f : α → ℚ) :
    (l.map fun a => if k = rk a then f a else 0).sum =
      ((l.filter fun a => decide (k = rk a)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : k = rk a <;> simp [h]

theorem val_filtered (s : Sig) : val s = filteredVal s := by
  exact congrArg₂ (· + ·)
    (select_sum blocks s.1 (fun b => (rowAt b.1).2.rkey) (bEntry s))
    (select_sum products s.1 (fun p => (rowAt p.2.1).2.rkey) (pEntry s))

theorem inactive (s : Sig) (h : active s.1 = false) : val s = 0 := by
  rw [val_filtered]
  unfold active at h
  unfold filteredVal
  cases a : blocksAt s.1 <;> cases b : productsAt s.1 <;> simp [a,b] at h ⊢

def activeNat (k : ℕ) : Bool := active (unpack k).1
def fastLookup (k : ℕ) : ℚ := filteredVal (unpack k)

theorem packed_iff (x : Row) : FiveBound x ↔
    (x.c : ℚ) ≤ scale * ∑ σ : P with
      (σ 5 < σ 6 ∧ σ 7 < σ 8) ∧ activeNat (keyNat (permN 9 x.mask (σ : P))) = true,
      fastLookup (keyNat (permN 9 x.mask σ)) := by
  rw [fiveNat_iff]
  have eq (k : ℕ) : fastLookup k = lookup k := (val_filtered (unpack k)).symm
  simp_rw [eq]
  have h : (∑ σ : P with
      (σ 5 < σ 6 ∧ σ 7 < σ 8) ∧ activeNat (keyNat (permN 9 x.mask (σ : P))) = true,
      lookup (keyNat (permN 9 x.mask σ))) =
      ∑ σ : P with σ 5 < σ 6 ∧ σ 7 < σ 8,
        lookup (keyNat (permN 9 x.mask σ)) := by
    apply sum_subset
    · intro σ hs
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩
    intro σ hs hn
    have hu : activeNat (keyNat (permN 9 x.mask σ)) = false := by
      cases ha : activeNat (keyNat (permN 9 x.mask σ))
      · rfl
      · exact (hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,ha⟩)).elim
    exact inactive (unpack (keyNat (permN 9 x.mask σ))) hu
  rw [h]

#print axioms val_filtered
#print axioms inactive
#print axioms packed_iff
end
end E128.L33Five
