import E128.SRDefs
import E128.Cert01933Data
import E128.Cert01933Par
import E128.Cert01925Tab

/-! Checks of the certificate `C01933` (squares, rows of note 218b) and transfer of the orbit-table
checks of phase 6 (`T01933` differs from `T01925` only in the accumulator width `WA` and the bound `B`). -/

namespace E128.Eight

theorem d0_01933 : C01933.d0 = 1933 / 10000 := rfl

theorem dat_01933 : datOK C01933 = true := by decide +kernel
theorem glob_01933 : globSR C01933 = true := by decide +kernel
theorem rows_01933 : rowsSR C01933.d0 C01933.Q C01933.rows P01933 = true := by decide +kernel

theorem e6_tr (T : Tab8) (a b k : ℕ) : e6OK { T with WA := a, B := b } k = e6OK T k := rfl
theorem e7_tr (T : Tab8) (a b k : ℕ) : e7OK { T with WA := a, B := b } k = e7OK T k := rfl

theorem r6_01933 : repsOK 6 T01933.R6 = true := r6_01925
theorem r7_01933 : repsOK 7 T01933.R7 = true := r7_01925
theorem r8_01933 : repsOK 8 T01933.R8 = true := r8_01925
theorem e6all_01933 : ∀ k6 < T01933.R6.length, e6OK T01933 k6 = true :=
  fun k hk => (e6_tr T01925 168 1393796574908163946345982392040522594123776 k).trans (e6all_01925 k hk)
theorem e7all_01933 : ∀ k7 < T01933.R7.length, e7OK T01933 k7 = true :=
  fun k hk => (e7_tr T01925 168 1393796574908163946345982392040522594123776 k).trans (e7all_01925 k hk)

end E128.Eight
