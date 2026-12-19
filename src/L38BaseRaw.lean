import L38BaseCells
import L38BaseScores

namespace E128.L38Project
open E128.L27 E128.L38Base E128.L38Join
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem absent (s : List ℕ) (hs : s.Nodup) (idx : ℕ → ℕ) (L : IntFamily)
    {a b : ℕ} (h : ¬(a ∈ s ∧ b ∈ s)) :
    zval (decode s idx mDen vDen L) a b = 0 := by
  induction L with
  | nil => simp [decode,zval]
  | cons q L ih =>
    simp only [decode,zval,List.map_cons,List.sum_cons] at ih ⊢
    rw [expand_eq _ _ _ hs,expand_eq _ _ _ hs,ih]
    by_cases ha : a ∈ s
    · have hb : b ∉ s := fun hb => h ⟨ha,hb⟩
      simp [hb]
    · simp [ha]

theorem raw_bound : RawBound := by
  intro m
  have ha := allCells ⟨lMask m,sub_lt _ _⟩
  have hb := allCells ⟨rMask m,sub_lt _ _⟩
  change validCell (lMask m) at ha
  change validCell (rMask m) at hb
  have hL : lMask m % 2 = m%2 := arm_root m false
  have hR : rMask m % 2 = m%2 := arm_root m true
  unfold rule sideScore
  rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with hm|hm
  · obtain ⟨a,ca⟩ := ha.1 (hL.trans hm)
    obtain ⟨b,cb⟩ := hb.1 (hR.trans hm)
    rw [if_pos (hL.trans hm),a,b]
    split
    · rename_i h
      exact bound0 m hm (ca.mp h.1) (cb.mp h.2) h.1 h.2
    · rename_i h
      have he : ¬(lMask m ∈ support0 ∧ rMask m ∈ support0) :=
        fun e => h ⟨ca.mpr e.1,cb.mpr e.2⟩
      rw [scaled,combine,hm,recover0,absent support0 support0_nodup index0 ints0 he]
      norm_num
  · obtain ⟨a,ca⟩ := ha.2 (hL.trans hm)
    obtain ⟨b,cb⟩ := hb.2 (hR.trans hm)
    rw [if_neg (show ¬lMask m % 2 = 0 by omega),a,b]
    split
    · rename_i h
      exact bound1 m hm (ca.mp h.1) (cb.mp h.2) h.1 h.2
    · rename_i h
      have he : ¬(lMask m ∈ support1 ∧ rMask m ∈ support1) :=
        fun e => h ⟨ca.mpr e.1,cb.mpr e.2⟩
      rw [scaled,combine,hm,recover1,absent support1 support1_nodup index1 ints1 he]
      norm_num

theorem need_of_totals (e : Totals rule) : Need table2 twoTerm := need_of_raw raw_bound e

#print axioms raw_bound
#print axioms need_of_totals
end
end E128.L38Project
