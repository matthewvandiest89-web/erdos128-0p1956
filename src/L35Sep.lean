import L35Run0
import L35Run1
import L35Run2
namespace E128.L35
open E128.L29 E128.L30
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000
set_option linter.style.longLine false

theorem separated : Separated := by
  apply sep_of_found
  simp only [table,List.all_append,Bool.and_self,found00, found01, found02, found03, found04, found05, found06, found07, found08, found09, found10, found11, found12, found13, found14, found15, found16, found17, found18, found19, found20, found21, found22, found23, found24, found25, found26, found27, found28, found29]

#print axioms separated
#check separated
end E128.L35
