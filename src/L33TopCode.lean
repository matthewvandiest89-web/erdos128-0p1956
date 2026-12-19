import L33Top
/-! Packed pair code and exact removal of inactive seven-root keys. -/
namespace E128.L33Top
open E128.L30 E128.L29 E128.Seven Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
attribute [local irreducible] cuts blocks sq220b cutRows

/-- The arithmetic layout of incidence.cpp, family 7. -/
def pack (a b : ℕ) (e : Bool) := a + 128*b + (if e then 16384 else 0)
def unpack (k z : ℕ) : Sig := (k,z % 128,z / 128 % 128,decide (16384 ≤ z))
def paircode (r : ℕ) (σ : P) :=
  pack (min (cell r σ 7) (cell r σ 8)) (max (cell r σ 7) (cell r σ 8)) (adjC r (σ 7) (σ 8))

theorem cell_lt (r : ℕ) (σ : P) (a : Fin 9) : cell r σ a < 128 := by
  unfold cell
  refine lt_of_lt_of_eq (E128.Six.bitsToNat_lt _) ?_
  rw [List.length_map,List.length_finRange]
  rfl

theorem unpack_pack {a b : ℕ} (ha : a < 128) (hb : b < 128) (k : ℕ) (e : Bool) :
    unpack k (pack a b e) = (k,a,b,e) := by
  cases e <;> simp [unpack,pack] <;> omega

theorem paircode_lt (r : ℕ) (σ : P) : paircode r σ < 32768 := by
  have ha := cell_lt r σ 7
  have hb := cell_lt r σ 8
  unfold paircode pack
  split <;> omega

theorem unpack_paircode (r : ℕ) (σ : P) :
    unpack (root r σ) (paircode r σ) = signature r σ := by
  have ha := cell_lt r σ 7
  have hb := cell_lt r σ 8
  unfold paircode signature
  apply unpack_pack <;> omega

def active (k : ℕ) : Bool := !(cuts k).isEmpty || !(blocks k).isEmpty

theorem inactive (s : Sig) (h : active s.1 = false) : value s = 0 := by
  unfold active at h
  unfold value
  cases a : cuts s.1 <;> cases b : blocks s.1 <;> simp [a,b] at h ⊢

theorem packed_iff (x : Row) : TopBound x ↔
    (x.a : ℚ) ≤ scale * ∑ σ : P with σ 7 < σ 8 ∧ active (root x.mask σ) = true,
      value (unpack (root x.mask σ) (paircode x.mask σ)) := by
  rw [top_iff]
  simp_rw [unpack_paircode]
  have h : (∑ σ : P with σ 7 < σ 8 ∧ active (root x.mask σ) = true,
      value (signature x.mask σ)) = ∑ σ : P with σ 7 < σ 8, value (signature x.mask σ) := by
    refine sum_subset (fun σ hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩) ?_
    intro σ hs hn
    apply inactive
    change active (root x.mask σ) = false
    cases ha : active (root x.mask σ)
    · rfl
    · exact (hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,ha⟩)).elim
  rw [h]

#print axioms paircode_lt
#print axioms packed_iff
end
end E128.L33Top
