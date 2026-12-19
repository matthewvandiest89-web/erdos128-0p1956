import L38BaseFast
namespace E128.L38Project
open E128.L38Join
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

noncomputable def fastOK (m : ℕ) := decide (table2.read m = sumProj quick m)
def sample : List ℕ := [0,2097152,4227072,6291456,6324224,6389760,8455168,44436480]

theorem metric_fast : sample.all fastOK = true := by decide +kernel

#print axioms metric_fast
end E128.L38Project
