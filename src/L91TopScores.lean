import L81ChartPass

/- In a separate build directory stage this file as L68TopScores.
   Recheck L68TopRows00 through L68TopRows29 and then L68TopRows.
   Their theorem numeric is definitionally a proof of Pass lifted.
   The 448-bit totals use the original L68TopScores in a separate build. -/
namespace E128.L68Top
noncomputable section
def scores (i : ℕ) : ℤ := E128.L81Chart.lifted i
theorem convert_pass (h : Pass scores) : Pass E128.L81Chart.lifted := h
#print axioms convert_pass
end
end E128.L68Top
