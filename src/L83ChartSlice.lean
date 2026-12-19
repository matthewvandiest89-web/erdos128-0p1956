import L81ChartRoute

/- Split a legal routed line into consecutive pieces. Every step
   accounts for exactly a take and the matching drop. -/
namespace E128.L83Chart
open E128.L33Top (Sig)
open E128.L46Odd (Totals7)
open E128.L68Route (Line)
open E128.L81Chart (Fast token)
noncomputable section
set_option maxHeartbeats 320000

def piece (r : Fast) (l : Line) (s : List Sig) : Totals7 :=
  (s.map (token r l)).sum

theorem merge {r : Fast} {l : Line} {s : List Sig} {a b : Totals7}
    (n : ℕ) (ha : piece r l (s.take n) = a) (hb : piece r l (s.drop n) = b) :
    piece r l s = a + b := by
  calc
    piece r l s = piece r l (s.take n ++ s.drop n) :=
      congrArg (piece r l) (List.take_append_drop n s).symm
    _ = _ := by
      rw [← ha,← hb]
      simp only [piece,List.map_append,List.sum_append]

#print axioms merge
end
end E128.L83Chart
