import L78TopUniform

/- Use the same literal coordinates to restore the original family and
   to validate the short vectors. A simultaneous scan covers every
   coordinate, including the default zero beyond either list. -/
namespace E128.L79Chart
open E128.L78Top (Near divisor atPoint)
open E128.L38Base (Family decode)
open E128.L38Top (F7 V7)
open E128.L46Odd (support7)
noncomputable section
set_option maxHeartbeats 550000

abbrev PairVec := E128.L78Top.Vector

def scan (f : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: xs, t :: ts =>
    decide (0 ≤ x*t ∧ divisor*t^2 ≤ f*x^2 ∧ f*x^2 ≤ divisor*(|t|+1)^2) &&
      scan f xs ts
  | _, _ => false

def check (q : PairVec) := decide (0 ≤ q.1.1) && scan q.1.1 q.1.2 q.2

private theorem zero (f : ℤ) : Near divisor f 0 0 := by
  constructor
  · simp
  · simp
  · simpa using E128.L78Top.pos.le

theorem scan_sound {f : ℤ} {xs ts : List ℤ} (h : scan f xs ts = true) (i : ℕ) :
    Near divisor f (xs.getD i 0) (ts.getD i 0) := by
  induction xs generalizing ts i with
  | nil =>
    cases ts with
    | nil => simpa [List.getD_eq_getElem?_getD] using zero f
    | cons t ts => simp [scan] at h
  | cons x xs ih =>
    cases ts with
    | nil => simp [scan] at h
    | cons t ts =>
      rw [scan,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero =>
        rw [List.getD_cons_zero,List.getD_cons_zero]
        exact ⟨h.1.1,h.1.2.1,h.1.2.2⟩
      | succ i =>
        rw [List.getD_cons_succ,List.getD_cons_succ]
        exact ih (ts := ts) (i := i) h.2

theorem checked {l : List PairVec} (h : l.all check = true)
    (q : PairVec) (hq : q ∈ l) (i : ℕ) : atPoint q i := by
  have hc := List.all_eq_true.mp h q hq
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1,scan_sound hc.2 i⟩

def restore (k : ℕ) (idx : ℕ → ℕ) (l : List PairVec) :=
  decode (support7 k) idx F7 V7 (l.map Prod.fst)

theorem restore_join {s : Family} {k : ℕ} {idx : ℕ → ℕ}
    {l r : List PairVec} (n : ℕ) (hl : s.take n = restore k idx l)
    (hr : s.drop n = restore k idx r) : s = restore k idx (l ++ r) := by
  calc
    s = s.take n ++ s.drop n := (List.take_append_drop n s).symm
    _ = _ := by rw [hl,hr]; simp only [restore,decode,List.map_append]

theorem check_join {l r : List PairVec} (hl : l.all check = true)
    (hr : r.all check = true) : (l ++ r).all check = true := by
  rw [List.all_append,hl,hr] <;> rfl

#print axioms scan_sound
#print axioms checked
#print axioms restore_join
end
end E128.L79Chart
