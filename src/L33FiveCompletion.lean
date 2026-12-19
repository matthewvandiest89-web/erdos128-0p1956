import L33FiveFibre
/-! There are only four omitted edge bits per raw signature. -/
namespace E128.L33Five
open E128.L30 E128.L29 E128.L28 E128.Eight E128.Seven Finset
open E128.Six (bitsToNat)
noncomputable section
set_option maxHeartbeats 230000

abbrev Missing := Bool × Bool × Bool × Bool

def missing (m : ℕ) : Missing := (adjC m 5 7,adjC m 6 7,adjC m 5 8,adjC m 6 8)

def rebuild (s : Sig) (b : Missing) : ℕ :=
  s.1 +
  2^10 * s.2.1.1 +
  2^15 * (s.2.1.2.1 + 32*bitsToNat [s.2.1.2.2]) +
  2^21 * (s.2.2.1 + 32*bitsToNat [b.1] + 64*bitsToNat [b.2.1]) +
  2^28 * (s.2.2.2.1 + 32*bitsToNat [b.2.2.1] + 64*bitsToNat [b.2.2.2] +
    128*bitsToNat [s.2.2.2.2])

theorem sub_step (n m : ℕ) :
    subMask (n+1) (fun i => i.val) m =
      subMask n (fun i => i.val) m + 2^cC n * cellM n n m := by
  unfold subMask
  rw [maskC_succ n]
  rfl

theorem cell_step (n m a : ℕ)
    (hl : List.finRange (n+1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n]) :
    cellM (n+1) a m = cellM n a m + 2^n * bitsToNat [adjC m n a] := by
  unfold cellM
  rw [hl,List.map_append,List.map_map,bitsToNat_append,List.length_map,
    List.length_finRange]
  rfl

theorem rebuild_eq (r : ℕ) (σ : P) :
    rebuild (raw (action σ r)) (missing (action σ r)) = action σ r := by
  let m := action σ r
  have hm : subMask 9 (fun i => i.val) m = m := permN_id_permN r σ
  have hr : subMask 5 (fun i => i.val) m = m % 2^cC 5 := by
    conv_rhs => lhs; rw [← hm]
    unfold subMask
    rw [maskC_mod 9 5 (by decide)]
    rfl
  change rebuild (raw m) (missing m) = m
  conv_rhs => rw [← hm]
  rw [sub_step 8,sub_step 7,sub_step 6,sub_step 5,hr,
    cell_step 7 m 8 (by decide),cell_step 6 m 8 (by decide),cell_step 5 m 8 (by decide),
    cell_step 6 m 7 (by decide),cell_step 5 m 7 (by decide),cell_step 5 m 6 (by decide)]
  rfl

theorem from_completion {r m : ℕ} {s : Sig} (h : m ∈ completions r s) :
    rebuild s (missing m) = m := by
  obtain ⟨ho,hs⟩ := mem_filter.mp h
  obtain ⟨σ,_,rfl⟩ := mem_image.mp ho
  rw [← hs]
  exact rebuild_eq r σ

theorem completion_bound (r : ℕ) (s : Sig) : (completions r s).card ≤ 16 := by
  have hinj : Set.InjOn missing (↑(completions r s) : Set ℕ) := by
    intro m hm n hn he
    exact (from_completion (r := r) (s := s) hm).symm.trans
      ((congrArg (rebuild s) he).trans (from_completion (r := r) (s := s) hn))
  have h : ((completions r s).image missing).card ≤ (univ : Finset Missing).card :=
    card_le_card (subset_univ _)
  rw [card_image_of_injOn hinj,card_univ] at h
  exact h.trans_eq (by decide)

theorem fibre_le (r : ℕ) (hr : permN 9 r (fun i => i) = r) (s : Sig) :
    ((domain.filter fun (σ : P) => key (permN 9 r σ) = sorted s).card) * mult s ≤
      (stabF action r).card * 16 := by
  rw [fibre r hr s]
  exact Nat.mul_le_mul_left _ (completion_bound r s)

#print axioms rebuild_eq
#print axioms completion_bound
#print axioms fibre_le
end
end E128.L33Five
