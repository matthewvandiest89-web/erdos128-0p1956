import E128.L29Keys

/-! Phase 29 (note 216L): kernel check of the block side condition on `lowKeys`, chunk by chunk
of `blk220b` (`blk00`..`blk29`). -/

namespace E128.L29

open E128.L27 (D2Row rows220b blk220b prods)

set_option linter.style.longLine false

/-- The block side condition, cheap form. -/
def blkP (b : ℕ × List (ℚ × List (ℕ × ℚ))) : Bool :=
  decide (10200 ≤ b.1) && decide (b.1 - 10200 < lowKeys.length) &&
    decide ((lowKeys.getD (b.1 - 10200) (0, 0)).1 ≤ 5)

theorem blkP00 : E128.L27.blk00.all blkP = true := by decide +kernel
theorem blkP01 : E128.L27.blk01.all blkP = true := by decide +kernel
theorem blkP02 : E128.L27.blk02.all blkP = true := by decide +kernel
theorem blkP03 : E128.L27.blk03.all blkP = true := by decide +kernel
theorem blkP04 : E128.L27.blk04.all blkP = true := by decide +kernel
theorem blkP05 : E128.L27.blk05.all blkP = true := by decide +kernel
theorem blkP06 : E128.L27.blk06.all blkP = true := by decide +kernel
theorem blkP07 : E128.L27.blk07.all blkP = true := by decide +kernel
theorem blkP08 : E128.L27.blk08.all blkP = true := by decide +kernel
theorem blkP09 : E128.L27.blk09.all blkP = true := by decide +kernel
theorem blkP10 : E128.L27.blk10.all blkP = true := by decide +kernel
theorem blkP11 : E128.L27.blk11.all blkP = true := by decide +kernel
theorem blkP12 : E128.L27.blk12.all blkP = true := by decide +kernel
theorem blkP13 : E128.L27.blk13.all blkP = true := by decide +kernel
theorem blkP14 : E128.L27.blk14.all blkP = true := by decide +kernel
theorem blkP15 : E128.L27.blk15.all blkP = true := by decide +kernel
theorem blkP16 : E128.L27.blk16.all blkP = true := by decide +kernel
theorem blkP17 : E128.L27.blk17.all blkP = true := by decide +kernel
theorem blkP18 : E128.L27.blk18.all blkP = true := by decide +kernel
theorem blkP19 : E128.L27.blk19.all blkP = true := by decide +kernel
theorem blkP20 : E128.L27.blk20.all blkP = true := by decide +kernel
theorem blkP21 : E128.L27.blk21.all blkP = true := by decide +kernel
theorem blkP22 : E128.L27.blk22.all blkP = true := by decide +kernel
theorem blkP23 : E128.L27.blk23.all blkP = true := by decide +kernel
theorem blkP24 : E128.L27.blk24.all blkP = true := by decide +kernel
theorem blkP25 : E128.L27.blk25.all blkP = true := by decide +kernel
theorem blkP26 : E128.L27.blk26.all blkP = true := by decide +kernel
theorem blkP27 : E128.L27.blk27.all blkP = true := by decide +kernel
theorem blkP28 : E128.L27.blk28.all blkP = true := by decide +kernel
theorem blkP29 : E128.L27.blk29.all blkP = true := by decide +kernel

theorem blkOK2_true : blk220b.all blkP = true := by
  unfold blk220b
  simp only [List.all_append, blkP00, blkP01, blkP02, blkP03, blkP04, blkP05, blkP06, blkP07, blkP08, blkP09, blkP10, blkP11, blkP12, blkP13, blkP14, blkP15, blkP16, blkP17, blkP18, blkP19, blkP20, blkP21, blkP22, blkP23, blkP24, blkP25, blkP26, blkP27, blkP28, blkP29, Bool.and_self]

end E128.L29
