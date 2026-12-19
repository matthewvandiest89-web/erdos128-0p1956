import E128.SRDefs
import E128.Cert01933Par

/-! Validity chains of the row parameters `P01933` (note 218b), checked by the kernel. -/

namespace E128.Eight

theorem val01933_0 : (P01933_0).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_1 : (P01933_1).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_2 : (P01933_2).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_3 : (P01933_3).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_4 : (P01933_4).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_5 : (P01933_5).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_6 : (P01933_6).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_7 : (P01933_7).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_8 : (P01933_8).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_9 : (P01933_9).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_10 : (P01933_10).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_11 : (P01933_11).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_12 : (P01933_12).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_13 : (P01933_13).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_14 : (P01933_14).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_15 : (P01933_15).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_16 : (P01933_16).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_17 : (P01933_17).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_18 : (P01933_18).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_19 : (P01933_19).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_20 : (P01933_20).all (validOK (1933 / 10000)) = true := by decide +kernel
theorem val01933_21 : (P01933_21).all (validOK (1933 / 10000)) = true := by decide +kernel

theorem valid01933 : validAll (1933 / 10000) P01933 = true := by
  simp only [validAll, P01933, List.all_append, Bool.and_true, val01933_0, val01933_1, val01933_2, val01933_3, val01933_4, val01933_5, val01933_6, val01933_7, val01933_8, val01933_9, val01933_10, val01933_11, val01933_12, val01933_13, val01933_14, val01933_15, val01933_16, val01933_17, val01933_18, val01933_19, val01933_20, val01933_21]

end E128.Eight
