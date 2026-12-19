import L30Split

/- Exact two-root pilot against the actual 220b list. -/
namespace E128.L38Base
open E128.L30 E128.L29 E128.L28 E128.L27 E128.Seven E128.Eight
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

abbrev Vec := List (ℕ × ℚ)
abbrev Family := List (ℚ × Vec)

/-- Skip rational zero additions. Repeated keys are still allowed. -/
def lookup (x : ℕ) : Vec → ℚ
  | [] => 0
  | (a,v)::l => if a = x then v + lookup x l else lookup x l

theorem lookup_eq (x : ℕ) (v : Vec) : lookup x v = pval v x := by
  induction v with
  | nil => simp [lookup,pval]
  | cons av v ih =>
    rcases av with ⟨a,t⟩
    by_cases h : a = x <;> simp [lookup,h,ih,pval]

def gram (L : Family) (a b : ℕ) : ℚ :=
  (L.map fun q => q.1 * (lookup a q.2 * lookup b q.2)).sum

theorem gram_eq (L : Family) (a b : ℕ) : gram L a b = zval L a b := by
  simp only [gram,lookup_eq,zval]

def fastEv (s : Sq) (m : ℕ) : ℚ :=
  if m % 2 ^ cC s.1 = s.2.2.1 then
    -gram s.2.2.2 (subMask (s.1+s.2.1) (fun a => a.val) m)
      (subMask (s.1+s.2.1) (half2 s.1 s.2.1) m)
  else 0

theorem fastEv_eq (s : Sq) (m : ℕ) : fastEv s m = evSq s m := by
  simp only [fastEv,gram_eq,evSq,sqT]

def remaining : List Sq :=
  (sq220b.filter fun s => !(s.1 == 7)).filter fun s => !(s.1 == 0)
def twoRows := remaining.filter fun s => s.1 == 2

theorem two_info :
    (twoRows.map fun s => (s.2.1,s.2.2.1,s.2.2.2.length)) =
      [(3,0,19),(3,0,19),(3,0,18),(3,1,33),(3,1,1)] := by decide +kernel

def twoTerm := part remaining (fun s => s.1 == 2) evSq
def scaled (m : ℕ) : ℚ := 36*100000000000000 * twoTerm m
def fast (m : ℕ) : ℚ := 36*100000000000000 * (twoRows.map fun s => fastEv s m).sum

theorem fast_eq (m : ℕ) : fast m = scaled m := by
  simp only [fast,twoRows,fastEv_eq,scaled,twoTerm,part]

def pilot : List (ℕ × ℤ) := [(0,-295562044234598),(1,-192760454676864),
  (2,250160057782417),(4,250159650436735),(3,449894890623360),(5,449894631752678)]

def ok (p : ℕ × ℤ) : Bool :=
  decide ((p.2 : ℚ) ≤ fast p.1 ∧ fast p.1 < (p.2 : ℚ) + 1)

theorem pilot_ok : pilot.all ok = true := by decide +kernel

attribute [local irreducible] fast scaled sq220b
theorem pilot_bounds {m : ℕ} {u : ℤ} (h : (m,u) ∈ pilot) :
    (u : ℚ) ≤ scaled m ∧ scaled m < (u : ℚ)+1 := by
  rw [← fast_eq]
  exact of_decide_eq_true (List.all_eq_true.mp pilot_ok (m,u) h)

theorem swapped_roots : scaled 4 < scaled 2 ∧ scaled 5 < scaled 3 := by
  have h2 := pilot_bounds (m:=2) (u:=250160057782417) (by decide)
  have h4 := pilot_bounds (m:=4) (u:=250159650436735) (by decide)
  have h3 := pilot_bounds (m:=3) (u:=449894890623360) (by decide)
  have h5 := pilot_bounds (m:=5) (u:=449894631752678) (by decide)
  exact ⟨lt_of_lt_of_le h4.2 (le_trans (by norm_num) h2.1),
    lt_of_lt_of_le h5.2 (le_trans (by norm_num) h3.1)⟩

#print axioms lookup_eq
#print axioms two_info
#print axioms pilot_ok
#print axioms pilot_bounds
#print axioms swapped_roots
end
end E128.L38Base
