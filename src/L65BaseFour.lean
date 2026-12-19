import L65BaseEnd3
import L63BaseFour

namespace E128.L56Base
open E128.L52Base
open E128.L38Join (Need table4 fourTerm)
noncomputable section

theorem h4_two_remaining
    (h0 : Done 0 target0) (h1 : Done 1 target1) : Need table4 fourTerm :=
  h4_three_remaining h0 h1 K3.done_key

#print axioms h4_two_remaining
end
end E128.L56Base
