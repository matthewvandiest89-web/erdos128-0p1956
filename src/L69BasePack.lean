import L46OddGram

/- A linear scan of the coefficient vector replaces repeated indexed
   access. Precompute the signed right factor once, before reading rows.
   The entry bound is still established on the normalized coefficients. -/
namespace E128.L69Base
open E128.L38Base (IntFamily)
open E128.L41Base.Pack (packVec packRow radix encode row_identity)
open E128.L38Outer (code)
open E128.L46Odd (row7 same_dot)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

theorem split_list {α : Type} {x y : List α} {n : ℕ}
    (ht : x.take n = y.take n) (hd : x.drop n = y.drop n) : x = y := by
  calc
    x = x.take n ++ x.drop n := (List.take_append_drop n x).symm
    _ = y.take n ++ y.drop n := by rw [ht,hd]
    _ = y := List.take_append_drop n y

def scan : ℕ → List ℤ → ℤ
  | 0, _ => 0
  | n+1, v => v.getD 0 0 + radix * scan n v.tail

private theorem tail_get (v : List ℤ) (i : ℕ) :
    v.tail.getD i 0 = v.getD (i+1) 0 := by
  cases v with
  | nil => simp [List.getD]
  | cons a xs => simp only [List.tail_cons,List.getD_cons_succ]

theorem scan_eq (n : ℕ) (v : List ℤ) : scan n v = packVec n v := by
  unfold packVec encode
  induction n generalizing v with
  | zero => simp [scan,E128.L38Outer.code]
  | succ n ih =>
    rw [scan,ih,E128.L38Outer.code]
    simp only [tail_get]

def productSum {α : Type} (f : α → ℤ) : List α → List ℤ → ℤ
  | a :: xs, b :: ys => f a * b + productSum f xs ys
  | _, _ => 0

theorem productSum_map {α : Type} (f g : α → ℤ) (l : List α) :
    productSum f l (l.map g) = (l.map fun x => f x * g x).sum := by
  induction l with
  | nil => simp [productSum]
  | cons a xs ih => simp only [List.map_cons,productSum,List.sum_cons,ih]

def factors (n : ℕ) (l : IntFamily) :=
  l.map fun q => (-2*q.1) * scan n q.2

def cached (i : ℕ) (l : IntFamily) (ws : List ℤ) :=
  productSum (fun q : ℤ × List ℤ => q.2.getD i 0) l ws

theorem cached_eq {n : ℕ} {l : IntFamily} {ws : List ℤ}
    (h : ws = factors n l) (i : ℕ) : cached i l ws = row7 n i l := by
  have hr : row7 n i l = packRow n i l := by
    rw [row7,row_identity,row_identity]
    simp only [same_dot]
  rw [hr,h,cached,factors,productSum_map,packRow]
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  rw [scan_eq]
  ring

theorem certify {n : ℕ} {l : IntFamily} {ws words : List ℤ} {ix : List ℕ}
    (h : ws = factors n l)
    (hc : ix.all (fun i => decide (words.getD i 0 = cached i l ws)) = true) :
    ix.all (fun i => decide (words.getD i 0 = row7 n i l)) = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have he : words.getD i 0 = cached i l ws :=
    of_decide_eq_true (List.all_eq_true.mp hc i hi)
  exact decide_eq_true (he.trans (cached_eq h i))

#print axioms scan_eq
#print axioms certify
end
end E128.L69Base
