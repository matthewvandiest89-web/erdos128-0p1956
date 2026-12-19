import L56FiveInteger

/- The two lists are compared in segments. Reattaching them uses no
   evaluation and permits the two final segments to have any length. -/
namespace E128.L56Five.Z

theorem reattach {α : Type} (n : ℕ) (x y : List α)
    (p : x.take n = y.take n) (q : x.drop n = y.drop n) : x = y := by
  calc
    x = x.take n ++ x.drop n := (List.take_append_drop n x).symm
    _ = y.take n ++ y.drop n := congrArg₂ List.append p q
    _ = y := List.take_append_drop n y

#print axioms reattach
end E128.L56Five.Z
