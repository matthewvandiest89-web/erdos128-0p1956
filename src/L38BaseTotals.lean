import L38BaseBlock0
import L38BaseBlock1
import L38BaseBlock2
import L38BaseBlock3
import L38BaseRaw
namespace E128.L38Project
open E128.L38Join E128.L36Base E128.L38Base E128.L30
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option linter.style.longLine false

theorem every : checked.all fastOK = true := by
  simp only [checked,List.all_append,Bool.and_self,row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40]

attribute [local irreducible] checked table2 sumProj rule quick
theorem totals : Totals rule := by
  intro m hm
  rw [← cover] at hm
  have he : table2.read m = sumProj quick m :=
    of_decide_eq_true (List.all_eq_true.mp every m hm)
  rw [← quick_sum]
  exact he.le

theorem two_complete : Need table2 twoTerm := need_of_totals totals

theorem bounds_of_two (h4 : Need table4 fourTerm) (h6 : Need table6 sixTerm) : Bounds8 :=
  bounds_of_three two_complete h4 h6

#print axioms totals
#print axioms two_complete
#print axioms bounds_of_two
end E128.L38Project
