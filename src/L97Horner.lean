import L78Global

/- Every 96-bit limb contains a gap of at most 11 bits and an
   integer coefficient centred at 2^84. Goal will be proved for the
   actual decoded pair, so no injectivity lemma is needed. -/
namespace E128.L97
open E128.L78Top (base104)
noncomputable section

def unroll97 : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, w =>
    ((((w / 2048 % 2^85 : ℕ) : ℤ) - 2^84) + unroll97 n (w / 2^96)) *
      base104^(w % 2048)

theorem two_digits :
    unroll97 2 ((2^84+1)*2048 + ((2^84-1)*2048+1)*2^96) = 1-base104 := by
  decide +kernel

#print axioms two_digits
end
end E128.L97
