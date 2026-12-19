import L41BaseScale

/- Project the cut data once, discarding the unused SRP witness fields.
   Verification can be divided along the original 98 source chunks. -/
namespace E128.L42Cut
open E128.L27 E128.L29 E128.L38Six E128.L41Base
open E128.L38Top (Scaled CutZ cutZ cut_scaled sum_scaled)
open E128.L33Top (cutPair)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

abbrev Item := ℕ × D2Row
abbrev Snapshot := ℕ × ℕ × ℤ × ℚ × ℚ × ℚ × ℚ

structure Entry where
  key : ℕ
  cells : ℕ
  s : ℤ
  al : ℤ
  be : ℤ
  ga : ℤ
  lam : ℤ

def strip (q : Item) : Snapshot :=
  (q.2.rkey,q.2.cells,q.2.p.s,q.2.p.al,q.2.p.be,q.2.p.ga,q.2.p.lam)

def project (l : List Item) :=
  ((l.filter (fun q => decide (6 ≤ q.1))).filter (fun q => !(q.1 == 7))).map strip

theorem append (l r : List Item) : project (l ++ r) = project l ++ project r := by
  simp only [project,List.filter_append,List.map_append]

def lift (x : Snapshot) : Item :=
  let t := x.2.2.2
  (6,⟨x.1,x.2.1,⟨x.2.2.1,t.1,t.2.1,t.2.2.1,t.2.2.2,[],[],[],[],[],[]⟩⟩)

def restore (v : Entry) : Snapshot :=
  (v.key,v.cells,v.s,(v.al : ℚ)/L6,(v.be : ℚ)/L6,(v.ga : ℚ)/L6,(v.lam : ℚ)/W6)

def coeffs (v : Entry) : CutZ := ⟨v.al,v.be,v.ga,v.lam⟩

theorem correct_scale (v : Entry) : Scaled L6 W6 (lift (restore v)) (coeffs v) := by
  have hl : (L6 : ℚ) ≠ 0 := by norm_num [L6]
  have hw : (W6 : ℚ) ≠ 0 := by norm_num [W6]
  constructor <;> simp only [coeffs,lift,restore] <;> field_simp

def evalQ (k a b : ℕ) (e : Bool) (x : Snapshot) :=
  if k == x.1 then cutPair a b e (lift x) else 0
def evalZ (a b : ℕ) (e : Bool) (v : Entry) :=
  cutZ L6 K6 D6 (coeffs v) a b e (lift (restore v))

theorem eval_scaled (a b : ℕ) (e : Bool) (v : Entry) :
    (evalZ a b e v : ℚ) = (H6 : ℚ)*cutPair a b e (lift (restore v)) :=
  cut_scaled scales.2.1 scales.2.2.2 (correct_scale v) a b e

theorem stripped (l : List Item) (k a b : ℕ) (e : Bool) :
    ((l.map strip).map (evalQ k a b e)).sum =
      ((l.filter fun q => k == q.2.rkey).map (cutPair a b e)).sum := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have he : evalQ k a b e (strip q) =
        if k == q.2.rkey then cutPair a b e q else 0 := by rfl
    rw [List.map_cons,List.map_cons,List.sum_cons,he,ih,List.filter_cons]
    split <;> simp

def selected (k : ℕ) (z : List Entry) := z.filter fun v => k == v.key

theorem projected (z : List Entry) (k a b : ℕ) (e : Bool) :
    (((selected k z).map (evalZ a b e)).sum : ℚ) =
      (H6 : ℚ) * ((z.map restore).map (evalQ k a b e)).sum := by
  unfold selected
  induction z with
  | nil => simp
  | cons v z ih =>
    have he : evalQ k a b e (restore v) =
        if k == v.key then cutPair a b e (lift (restore v)) else 0 := by rfl
    rw [List.map_cons,List.map_cons,List.sum_cons,he,List.filter_cons]
    split
    · rw [List.map_cons,List.sum_cons,Int.cast_add,ih,eval_scaled,mul_add]
    · rw [ih,zero_add]

attribute [local irreducible] rows220b cutRows cutList cuts blocks channels gram
theorem project_all : project rows220b = cutList.map strip := by
  unfold project cutList cutRows
  rfl

theorem channel (z : List Entry) (hz : project rows220b = z.map restore)
    (k a b : ℕ) (e : Bool) (g : ℤ) (hg : (g : ℚ) = (H6 : ℚ) * gram k a b) :
    ((((selected k z).map (evalZ a b e)).sum + g : ℤ) : ℚ) =
      (H6 : ℚ) * channels (k,a,b,e) := by
  rw [Int.cast_add,projected,← hz,project_all,stripped,hg,← mul_add,channels_eq]
  unfold gram value cuts
  rfl

#print axioms correct_scale
#print axioms projected
#print axioms channel
end
end E128.L42Cut
