import L69BasePack
import L63BaseDouble

namespace E128.L69Base
open E128.L63Base (Factors packedD doubleD)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def rightCodes (n : ℕ) (l : Factors) :=
  l.map fun q => scan n q.2

def oneWay (i : ℕ) (l : Factors) (ws : List ℤ) :=
  productSum (fun q : List ℤ × List ℤ => q.1.getD i 0) l ws

def twoWays (i : ℕ) (l : Factors) (ws vs : List ℤ) :=
  oneWay i l ws + oneWay i (l.map Prod.swap) vs

theorem oneWay_eq {n : ℕ} {l : Factors} {ws : List ℤ}
    (h : ws = rightCodes n l) (i : ℕ) : oneWay i l ws = packedD n i l := by
  rw [h,oneWay,rightCodes,productSum_map,packedD]
  simp only [scan_eq]

theorem twoWays_eq {n : ℕ} {l : Factors} {ws vs : List ℤ}
    (h : ws = rightCodes n l) (h' : vs = rightCodes n (l.map Prod.swap))
    (i : ℕ) : twoWays i l ws vs = doubleD n i l := by
  rw [twoWays,oneWay_eq h,oneWay_eq h',doubleD]

theorem pairCheck {n : ℕ} {l : Factors} {ws vs words : List ℤ} {ix : List ℕ}
    (h : ws = rightCodes n l) (h' : vs = rightCodes n (l.map Prod.swap))
    (hc : ix.all (fun i => decide (words.getD i 0 = twoWays i l ws vs)) = true) :
    ix.all (fun i => decide (words.getD i 0 = doubleD n i l)) = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have he : words.getD i 0 = twoWays i l ws vs :=
    of_decide_eq_true (List.all_eq_true.mp hc i hi)
  exact decide_eq_true (he.trans (twoWays_eq h h' i))

#print axioms pairCheck
end
end E128.L69Base
