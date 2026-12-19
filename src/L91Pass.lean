import L91TopRows

/- Bundle 91 (ours). The 30 row modules of the original 448-bit check, recompiled against
   L91TopScores (= Codex's L81ChartScores: scores := L81Chart.lifted), give Pass lifted. -/
namespace E128.L91
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

theorem pass_lifted : E128.L68Top.Pass E128.L81Chart.lifted :=
  E128.L68Top.convert_pass E128.L68Top.numeric

#print axioms pass_lifted
end
end E128.L91
