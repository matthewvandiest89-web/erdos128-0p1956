import L91TopRows00
import L91TopRows01
import L91TopRows02
import L91TopRows03
import L91TopRows04
import L91TopRows05
import L91TopRows06
import L91TopRows07
import L91TopRows08
import L91TopRows09
import L91TopRows10
import L91TopRows11
import L91TopRows12
import L91TopRows13
import L91TopRows14
import L91TopRows15
import L91TopRows16
import L91TopRows17
import L91TopRows18
import L91TopRows19
import L91TopRows20
import L91TopRows21
import L91TopRows22
import L91TopRows23
import L91TopRows24
import L91TopRows25
import L91TopRows26
import L91TopRows27
import L91TopRows28
import L91TopRows29

namespace E128.L68Top
open E128.L30 E128.L46Odd E128.L36Top E128.L38Final
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def items := items00 ++ items01 ++ items02 ++ items03 ++ items04 ++ items05 ++ items06 ++ items07 ++ items08 ++ items09 ++ items10 ++ items11 ++ items12 ++ items13 ++ items14 ++ items15 ++ items16 ++ items17 ++ items18 ++ items19 ++ items20 ++ items21 ++ items22 ++ items23 ++ items24 ++ items25 ++ items26 ++ items27 ++ items28 ++ items29
theorem aligned : items.map Item.row = table := by
  simp only [items,table,List.map_append,items00_rows,items01_rows,items02_rows,items03_rows,items04_rows,items05_rows,items06_rows,items07_rows,items08_rows,items09_rows,items10_rows,items11_rows,items12_rows,items13_rows,items14_rows,items15_rows,items16_rows,items17_rows,items18_rows,items19_rows,items20_rows,items21_rows,items22_rows,items23_rows,items24_rows,items25_rows,items26_rows,items27_rows,items28_rows,items29_rows]
theorem accepted : items.all (check scores) = true := by
  simp only [items,List.all_append,Bool.and_self,items00_ok,items01_ok,items02_ok,items03_ok,items04_ok,items05_ok,items06_ok,items07_ok,items08_ok,items09_ok,items10_ok,items11_ok,items12_ok,items13_ok,items14_ok,items15_ok,items16_ok,items17_ok,items18_ok,items19_ok,items20_ok,items21_ok,items22_ok,items23_ok,items24_ok,items25_ok,items26_ok,items27_ok,items28_ok,items29_ok]
theorem numeric : Pass scores := passed scores items aligned accepted
#print axioms numeric
end
end E128.L68Top
