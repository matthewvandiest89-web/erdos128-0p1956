import L46BaseProject

/- A six-point flag consists of six root bits, two four-bit cells
   and the edge between the two cells. -/
namespace E128.L46Base
open E128.L27 E128.L28 E128.L29 E128.Seven E128.Eight E128.L38Cubes
open E128.Six (bitsToNat)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def flag (k : ℕ) (p : Test) := k + 64*p.1 + 1024*(p.2.1 + 16*p.2.2.toNat)

theorem one_bit (b : Bool) : bitsToNat [b] = b.toNat := by cases b <;> rfl

theorem append_cell (m x y : ℕ) :
    bitsToNat (((List.finRange 4).map fun i => adjC m i.val y) ++ [adjC m x y]) =
      cellM 4 y m + 16*(adjC m x y).toNat := by
  rw [bitsToNat_append,List.length_map,List.length_finRange,one_bit]
  rfl

attribute [local irreducible] owner8 genD
theorem first_mask {m : ℕ} (hm : m ∈ genD 8) :
    subMask 4 (fun i => i.val) m = first4 m := by
  obtain ⟨_,σ,he⟩ := locate hm
  have hn : permN 8 m (fun i => i) = m := by
    rw [← he]
    exact permN_id_permN _ _
  calc
    _ = permN 8 m (fun i => i) % 2^cC 4 := by
      unfold subMask permN
      rw [maskC_mod 8 4 (by decide)] <;> rfl
    _ = first4 m := by rw [hn] <;> rfl

theorem first_half {m : ℕ} (hm : m ∈ genD 8) :
    subMask (4+2) (fun i => i.val) m = flag (first4 m) (pair m 4 5) := by
  unfold subMask
  rw [maskC_succ 5,maskC_succ 4]
  change subMask 4 (fun i => i.val) m + 64*cellM 4 4 m +
    1024*bitsToNat (((List.finRange 4).map fun i => adjC m i.val 5) ++ [adjC m 4 5]) = _
  rw [append_cell,first_mask hm] <;> rfl

theorem second_half {m : ℕ} (hm : m ∈ genD 8) :
    subMask (4+2) (half2 4 2) m = flag (first4 m) (pair m 6 7) := by
  have keep (i : Fin 4) : half2 4 2 i.castSucc.castSucc = i.val := by
    unfold half2
    exact ite_eq_left i.isLt
  have last : half2 4 2 (Fin.last 4).castSucc = 6 := by decide
  unfold subMask
  rw [maskC_succ 5,maskC_succ 4]
  simp only [keep,last]
  change subMask 4 (fun i => i.val) m + 64*cellM 4 6 m +
    1024*bitsToNat (((List.finRange 4).map fun i => adjC m i.val 7) ++ [adjC m 6 7]) = _
  rw [append_cell,first_mask hm] <;> rfl

#print axioms first_mask
#print axioms first_half
#print axioms second_half
end
end E128.L46Base
