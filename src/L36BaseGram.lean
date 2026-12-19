import L30Lift

/- Exact floors for the entire zero-root family in the 220b eight-point contribution.
Class 64 collects the masks containing triangles. No triangle-free hypothesis is needed. -/
namespace E128.L36Base
open E128.L30 E128.L29 E128.L28 E128.L27 E128.Seven
noncomputable section
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

def zeros : List Sq := (sq220b.filter fun s => !(s.1 == 7)).filter fun s => s.1 == 0
def vectors := (zeros.headD (0,0,0,[])).2.2.2

theorem zeros_info : zeros.length = 1 ∧
    (zeros.headD (0,0,0,[])).1 = 0 ∧
    (zeros.headD (0,0,0,[])).2.1 = 4 ∧
    (zeros.headD (0,0,0,[])).2.2.1 = 0 := by decide +kernel

theorem zero_only :
    ((sq220b.filter fun s => !(s.1 == 7)).filter fun s => s.1 == 0) =
      [(0,4,0,vectors)] := by
  change zeros = _
  have h := zeros_info
  unfold vectors
  cases e : zeros with
  | nil => rw [e] at h; simp at h
  | cons s l =>
    rw [e] at h
    rcases s with ⟨r,k,u,v⟩
    change (l.length+1 = 1 ∧ r=0 ∧ k=4 ∧ u=0) at h
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hl,h.2.1,h.2.2.1,h.2.2.2]
    rfl

attribute [local irreducible] sq220b vectors

def masks : List ℕ := [0,1,3,11,12,13,30,64]
def classOf (m : ℕ) : ℕ := ([0,1,1,3,1,3,3,64,1,3,3,11,12,13,13,64,1,3,12,13,3,11,13,64,3,64,13,64,13,64,30,64,1,12,3,13,3,13,11,64,3,13,64,64,13,30,64,64,3,13,13,30,64,64,64,64,11,64,64,64,64,64,64,64] : List ℕ).getD m 64
def idx (m : ℕ) : ℕ := masks.idxOf m
def lower (a b : ℕ) : ℤ :=
  ([-8075092370622,14702274127078,-14629191692397,40764821816672,-8269031874580,-18074649387735,67884529446861,0,14702274127078,-49376144315004,119010565324933,-78692016749774,-109086516326623,-29675914569065,-579829487092771,0,-14629191692397,119010565324933,-414455579749532,143328554645734,531569756576241,217185666886168,1927256735591116,0,40764821816672,-78692016749774,143328554645734,-837165169514301,-232270565490002,250207049211046,546749626308499,0,-8269031874580,-109086516326623,531569756576241,-232270565490002,-853916818185978,-316578187440403,-2082187532784293,0,-18074649387735,-29675914569065,217185666886168,250207049211046,-316578187440403,-271288017950416,-1409092105603604,0,67884529446861,-579829487092771,1927256735591116,546749626308499,-2082187532784293,-1409092105603604,-11441306929093009,0,0,0,0,0,0,0,0,0] : List ℤ).getD (8*idx a + idx b) 0

def good (m : ℕ) := decide (classOf m ∈ masks) &&
  vectors.all fun q => decide (pval q.2 m = pval q.2 (classOf m))

theorem all_good : (List.range 64).all good = true := by decide +kernel

def gramOK (a b : ℕ) := decide (
  (lower a b : ℚ) ≤ -(1152*100000000000000)*zval vectors a b ∧
  -(1152*100000000000000)*zval vectors a b < (lower a b : ℚ)+1)

theorem all_gram : masks.all (fun a => masks.all (gramOK a)) = true := by decide +kernel

theorem class_ok {m : ℕ} (hm : m < 64) :
    classOf m ∈ masks ∧ ∀ q ∈ vectors, pval q.2 m = pval q.2 (classOf m) := by
  have h := List.all_eq_true.mp all_good m (List.mem_range.mpr hm)
  rw [good,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun q hq => of_decide_eq_true (List.all_eq_true.mp h.2 q hq)⟩

theorem exact_floor {a b : ℕ} (ha : a < 64) (hb : b < 64) :
    let l := lower (classOf a) (classOf b)
    (l : ℚ) ≤ -(1152*100000000000000)*zval vectors a b ∧
      -(1152*100000000000000)*zval vectors a b < (l : ℚ)+1 := by
  have eq : zval vectors a b = zval vectors (classOf a) (classOf b) := by
    unfold zval
    apply congrArg List.sum
    refine List.map_congr_left fun q hq => ?_
    rw [(class_ok ha).2 q hq,(class_ok hb).2 q hq]
  rw [eq]
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp all_gram _ (class_ok ha).1) _ (class_ok hb).1)

def first (m : ℕ) := subMask 4 (fun i => i.val) m
def last4 (m : ℕ) := subMask 4 (half2 0 4) m
def zeroTerm (m : ℕ) :=
  part (sq220b.filter fun s => !(s.1 == 7)) (fun s => s.1 == 0) evSq m

theorem zero_eq (m : ℕ) : zeroTerm m = -zval vectors (first m) (last4 m) := by
  unfold zeroTerm part
  rw [zero_only]
  have h : m % 2 ^ cC 0 = 0 := Nat.mod_one m
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,evSq,sqT,h,ite_true]
  rfl

theorem mask4_lt (f : Fin 4 → ℕ) (m : ℕ) : subMask 4 f m < 64 := by
  have h := E128.Six.bitsToNat_lt ((pairsC 4).map fun p => adjC m (f p.1) (f p.2))
  rw [List.length_map,length_pairsC] at h
  exact h

theorem zero_bound (m : ℕ) :
    (lower (classOf (first m)) (classOf (last4 m)) : ℚ) ≤
      1152*100000000000000 * zeroTerm m := by
  rw [zero_eq,mul_neg,← neg_mul]
  exact (exact_floor (a:=first m) (b:=last4 m) (mask4_lt _ _) (mask4_lt _ _)).1

#print axioms zero_only
#print axioms all_good
#print axioms all_gram
#print axioms exact_floor
#print axioms zero_bound
end
end E128.L36Base
