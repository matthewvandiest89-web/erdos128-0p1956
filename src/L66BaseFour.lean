import L66BaseEnd1
import L65BaseFour

namespace E128.L56Base
open E128.L52Base
open E128.L38Join (Need table4 fourTerm)
noncomputable section

theorem h4_one_remaining (h0 : Done 0 target0) : Need table4 fourTerm :=
  h4_two_remaining h0 K1.done_key

#print axioms h4_one_remaining
end
end E128.L56Base
