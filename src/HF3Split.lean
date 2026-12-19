import HF3Sum

namespace E128.HF3
noncomputable section

theorem outer_append (φ : ℕ → ℤ) (k : ℕ) : ∀ a b : List Blk,
    outer φ k (a ++ b) = outer φ k a + outer φ k b
  | [], b => (zero_add (outer φ k b)).symm
  | x :: a, b => by
    have ih := outer_append φ k a b
    show mid φ (coef k x.1 x.2.1) x.2.2 + outer φ k (a ++ b) =
      (mid φ (coef k x.1 x.2.1) x.2.2 + outer φ k a) + outer φ k b
    rw [ih]
    ring

#print axioms outer_append
end
end E128.HF3
