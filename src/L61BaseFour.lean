import L61BaseEnd13
import L61BaseEnd12

namespace E128.L56Base
open E128.L52Base
open E128.L38Join (Need table4 fourTerm)
noncomputable section

/- K30 is internal to h4_conditional. The other two pure keys are
   discharged by their exact forest sums and the packed Gram readers. -/
theorem h4_four_remaining
    (h0 : Done 0 target0) (h1 : Done 1 target1)
    (h3 : Done 3 target3) (h11 : Done 11 target11) :
    Need table4 fourTerm :=
  h4_conditional h0 h1 h3 h11 K12.done_key K13.done_key

#print axioms h4_four_remaining
end
end E128.L56Base
