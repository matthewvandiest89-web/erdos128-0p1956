import L78TopRow

/- One constant correction per root. There are no per-column error terms
   in the table. The chart validator must check the common norm cap. -/
namespace E128.L78Top
open E128.L27 E128.L33Top E128.L46Odd
open E128.L30 (Row table)
open E128.L33 (TopCert)
open E128.L42Cut (Entry restore)
open E128.L38Top (weighted weight H7 filed)
open E128.L38Final (mass)
open E128.Eight (I7)
noncomputable section
set_option maxHeartbeats 550000

def column (d : Chart) (k a : ℕ) := d.idx (k + 2^21*a)
def Capped (d : Chart) (k : ℕ) (N : ℤ) : Prop :=
  ∀ a ∈ I7 k, columnMass d.l (column d k a) ≤ N

def charge (l : List Vector) (N : ℤ) := 2 * (2*N + l.length)
def uniform (d : Chart) (N : ℤ) (k a b : ℕ) (e : Bool) :=
  lowerCut d.cuts a b e - 2*smallDot d.l (column d k a) (column d k b) - charge d.l N

theorem uniform_le {d : Chart} {k a b : ℕ} {N : ℤ}
    (hc : Capped d k N) (ha : a ∈ I7 k) (hb : b ∈ I7 k) (e : Bool) :
    uniform d N k a b e ≤ rounded d k a b e := by
  have hh := add_le_add (hc a ha) (hc b hb)
  change lowerCut d.cuts a b e - 2*smallDot d.l (column d k a) (column d k b) -
    2*(2*N + d.l.length) ≤ lowerCut d.cuts a b e +
      lowerGram d.l (column d k a) (column d k b)
  rw [lowerGram]
  linarith only [hh]

theorem uniform_bound {z : List Entry} (hz : project7 rows220b = z.map restore)
    {k a b : ℕ} {d : Chart} {N : ℤ} (hd : Valid z k d)
    (hc : Capped d k N) (ha : a ∈ I7 k) (hb : b ∈ I7 k) (e : Bool) :
    (uniform d N k a b e : ℚ) ≤ (scale : ℚ)*value (k,a,b,e) :=
  (show (uniform d N k a b e : ℚ) ≤ (rounded d k a b e : ℚ)
    by exact_mod_cast uniform_le hc ha hb e).trans (rounded_le hz hd ha hb e)

def radius : List ℤ → ℤ
  | [] => 0
  | v :: vs => max |v| (radius vs)

theorem radius_le (v : List ℤ) (i : ℕ) : |v.getD i 0| ≤ radius v := by
  induction v generalizing i with
  | nil => simp [radius,List.getD_eq_getElem?_getD]
  | cons a v ih =>
    cases i with
    | zero =>
      rw [List.getD_cons_zero,radius]
      exact le_max_left _ _
    | succ i =>
      rw [List.getD_cons_succ,radius]
      exact (ih i).trans (le_max_right _ _)

def vectorCap (l : List Vector) := (l.map fun q => radius q.2).sum

theorem norm_le (l : List Vector) (i : ℕ) : columnMass l i ≤ vectorCap l := by
  induction l with
  | nil => simp [columnMass,vectorCap]
  | cons q l ih =>
    simp only [columnMass,vectorCap,List.map_cons,List.sum_cons]
    exact add_le_add (radius_le _ _) ih

theorem vector_capped (d : Chart) (k : ℕ) : Capped d k (vectorCap d.l) :=
  fun _ _ => norm_le _ _

/-- A safe total computed with any smaller per-entry scores suffices.
    The original witness function need not be evaluated in the row sum. -/
def relaxed {z : List Entry} (hz : project7 rows220b = z.map restore)
    (x : Row) (hx : x ∈ table) (lo v : Sig → ℤ)
    (hv : ∀ s ∈ filed x.mask, Supplied z s (v s))
    (hl : ∀ s ∈ filed x.mask, lo s ≤ v s)
    (hnum : x.a * mass x.mask * (targetScale : ℤ) ≤
        50000000 * weighted (filed x.mask) lo) : TopCert x := by
  refine row_cert hz x hx v hv (hnum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  unfold weighted
  exact Finset.sum_le_sum (fun s hs =>
    mul_le_mul_of_nonneg_left (hl s hs) (Int.ofNat_nonneg _))

#print axioms uniform_le
#print axioms uniform_bound
#print axioms vector_capped
#print axioms relaxed
end
end E128.L78Top
