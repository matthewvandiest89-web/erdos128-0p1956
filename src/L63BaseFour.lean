import L63BaseEnd11
import L61BaseFour

namespace E128.L56Base
open E128.L52Base
open E128.L38Join (Need table4 fourTerm)
noncomputable section

theorem h4_three_remaining
    (h0 : Done 0 target0) (h1 : Done 1 target1)
    (h3 : Done 3 target3) : Need table4 fourTerm :=
  h4_four_remaining h0 h1 h3 K11.done_key

#print axioms h4_three_remaining
end
end E128.L56Base
