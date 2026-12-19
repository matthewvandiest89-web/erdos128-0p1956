import L110FiveIndex
import L75FiveMix

/- HF3, part 1: scores.  One literal table per root key holds, for every test pair x,
     * the generator word of x            (K<k>.steps x)
     * the images of x under the two inverse generators   ((motion a0).back x, (motion a1).back x)
     * the left vector   [rowZ (u i) x | i in keys]
     * the right vector  merge (atoms .. x)   (all Gram and product work of the key, once per pair)
   A matrix entry is then a dot product of two literal lists and the position
   ((D k).choose p).back b is a chain of at most eight table look-ups.  Nothing about
   "all pairs" is assumed: every look-up is guarded (`live`).

   External names are fully qualified on purpose (see B91/README.md on name resolution).
   NOT YET COMPILED.  Every proof mirrors a pattern that compiled in L106FiveBatch,
   L110FiveIndex or L75FiveMix; alternatives for the fragile steps are in HF3/README.md. -/
namespace E128.HF3
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

abbrev Pr := E128.L33Five.Pair
abbrev Atom := E128.L75Five.Atom

/-- The unmerged right atoms of column `y`. -/
def atoms (u : ℕ → E128.L56Five.Z.Linear) (bs : List E128.L56Five.Z.IBlock)
    (rs : List E128.L56Five.Z.IProd) (y : Pr) : List Atom :=
  (bs.map fun t : E128.L56Five.Z.IBlock =>
      ((t.1, 2 * E128.L56Five.Z.K * E128.L38Base.dotZ t.2 y.1 y.2.1) : Atom)) ++
  (rs.map fun t : E128.L56Five.Z.IProd =>
      ((t.2.1, -t.1 * E128.L56Five.Z.rowZ (u t.2.2) y) : Atom))

theorem atoms_eq (u : ℕ → E128.L56Five.Z.Linear) (bs : List E128.L56Five.Z.IBlock)
    (rs : List E128.L56Five.Z.IProd) (x y : Pr) :
    E128.L75Five.mix u x (atoms u bs rs y) = E128.L56Five.Z.entry u bs rs x y := by
  unfold atoms E128.L75Five.mix E128.L56Five.Z.entry
  rw [List.map_append, List.sum_append, List.map_map, List.map_map] <;> rfl

/-- Dot product of a literal left vector with a literal column. -/
def dotl : List ℤ → List Atom → ℤ
  | a :: as, q :: qs => a * q.2 + dotl as qs
  | _, _ => 0

theorem dotl_eq (u : ℕ → E128.L56Five.Z.Linear) (x : Pr) :
    ∀ c : List Atom,
      dotl (c.map fun t => E128.L56Five.Z.rowZ (u t.1) x) c = E128.L75Five.mix u x c
  | [] => rfl
  | q :: qs => by
    have ih := dotl_eq u x qs
    have e : dotl ((q :: qs).map fun t => E128.L56Five.Z.rowZ (u t.1) x) (q :: qs) =
        E128.L56Five.Z.rowZ (u q.1) x * q.2 +
          dotl (qs.map fun t => E128.L56Five.Z.rowZ (u t.1) x) qs := rfl
    rw [e, ih] <;> rfl

theorem entry_fast {u : ℕ → E128.L56Five.Z.Linear} {bs : List E128.L56Five.Z.IBlock}
    {rs : List E128.L56Five.Z.IProd} {x y : Pr}
    {c : List Atom} {keys : List ℕ} {rx : List ℤ}
    (hc : E128.L75Five.merge (atoms u bs rs y) = c)
    (hk : c.map Prod.fst = keys)
    (hr : keys.map (fun i => E128.L56Five.Z.rowZ (u i) x) = rx) :
    E128.L56Five.Z.entry u bs rs x y = dotl rx c := by
  subst hr
  subst hk
  rw [← atoms_eq u bs rs x y, ← E128.L75Five.merge_eq, hc, ← dotl_eq u x c, List.map_map] <;> rfl

/-! Generator words. -/

def chainBack (b0 b1 : Pr → Pr) : List Bool → Pr → Pr
  | [], b => b
  | a :: w, b => (if a then b1 else b0) (chainBack b0 b1 w b)

theorem chain_back (u v : E128.L55Five.Move) : ∀ (w : List Bool) (b : Pr),
    (E128.L55Five.chain u v w).back b = chainBack u.back v.back w b
  | [], _ => rfl
  | a :: w, b => by
    have ih := chain_back u v w b
    cases a
    · exact congrArg u.back ih
    · exact congrArg v.back ih

/-! Two-level table: outer index `y.2.1 + 32*[y.2.2]`, inner index `y.1`. -/

def nth {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n+1 => nth d l n

theorem nth_all {α : Type} (P : α → Bool) (d : α) (hd : P d = true) :
    ∀ (l : List α) (n : ℕ), l.all P = true → P (nth d l n) = true
  | [], n, _ => by cases n <;> exact hd
  | a :: l, 0, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact h.1
  | a :: l, n+1, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact nth_all P d hd l n h.2

/-- pair, (word, back0, back1), (left vector, right vector) -/
abbrev Cell := Pr × (List Bool × Pr × Pr) × (List ℤ × List Atom)
def emptyCell : Cell := ((0, 0, false), ([], (0, 0, false), (0, 0, false)), ([], []))

def slot (y : Pr) : ℕ := y.2.1 + 32 * (if y.2.2 then 1 else 0)
def cellAt (tab : List (List Cell)) (x : Pr) : Cell :=
  nth emptyCell (nth [] tab (slot x)) x.1

/-- Everything that depends on the root key. -/
structure Ctx where
  k : ℕ
  u : ℕ → E128.L56Five.Z.Linear
  bs : List E128.L56Five.Z.IBlock
  rs : List E128.L56Five.Z.IProd
  keys : List ℕ
  st : Pr → List Bool
  m0 : E128.L55Five.Move
  m1 : E128.L55Five.Move

def goodCell (c : Ctx) (x : Cell) : Bool :=
  x.2.2.1.isEmpty ||
    (decide (c.st x.1 = x.2.1.1) && decide (c.m0.back x.1 = x.2.1.2.1) &&
     decide (c.m1.back x.1 = x.2.1.2.2) &&
     decide (c.keys.map (fun i => E128.L56Five.Z.rowZ (c.u i) x.1) = x.2.2.1) &&
     decide (E128.L75Five.merge (atoms c.u c.bs c.rs x.1) = x.2.2.2) &&
     decide (x.2.2.2.map Prod.fst = c.keys))

def TabOK (c : Ctx) (tab : List (List Cell)) : Prop :=
  (tab.all fun r => r.all (goodCell c)) = true

theorem tab_nil (c : Ctx) : TabOK c [] := rfl

theorem tab_cons {c : Ctx} {r : List Cell} {t : List (List Cell)}
    (h : r.all (goodCell c) = true) (ht : TabOK c t) : TabOK c (r :: t) := by
  show ((r :: t).all fun r => r.all (goodCell c)) = true
  rw [List.all_cons, Bool.and_eq_true]
  exact ⟨h, ht⟩

/-- A row of the table given in pieces (the pieces are checked in separate theorems). -/
theorem all_append {α : Type} {f : α → Bool} {l₁ l₂ : List α}
    (h₁ : l₁.all f = true) (h₂ : l₂.all f = true) : (l₁ ++ l₂).all f = true := by
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨h₁, h₂⟩

theorem cellAt_good {c : Ctx} {tab : List (List Cell)} (h : TabOK c tab) (x : Pr) :
    goodCell c (cellAt tab x) = true :=
  nth_all (goodCell c) emptyCell rfl (nth [] tab (slot x)) x.1
    (nth_all (fun r : List Cell => r.all (goodCell c)) [] rfl tab (slot x) h)

def live (tab : List (List Cell)) (x : Pr) : Bool :=
  decide ((cellAt tab x).1 = x) && decide ((cellAt tab x).2.2.1.isEmpty = false)

structure Spec (c : Ctx) (x : Pr) (cl : Cell) : Prop where
  word : c.st x = cl.2.1.1
  b0 : c.m0.back x = cl.2.1.2.1
  b1 : c.m1.back x = cl.2.1.2.2
  row : c.keys.map (fun i => E128.L56Five.Z.rowZ (c.u i) x) = cl.2.2.1
  col : E128.L75Five.merge (atoms c.u c.bs c.rs x) = cl.2.2.2
  ids : cl.2.2.2.map Prod.fst = c.keys

theorem spec_of {c : Ctx} {tab : List (List Cell)} (hT : TabOK c tab) {x : Pr}
    (hl : live tab x = true) : Spec c x (cellAt tab x) := by
  have g := cellAt_good hT x
  rw [live, Bool.and_eq_true] at hl
  have e : (cellAt tab x).1 = x := of_decide_eq_true hl.1
  have hn : (cellAt tab x).2.2.1.isEmpty = false := of_decide_eq_true hl.2
  rw [goodCell, hn, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := g
  have h1 := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  have h3 := of_decide_eq_true h3
  have h4 := of_decide_eq_true h4
  have h5 := of_decide_eq_true h5
  have h6 := of_decide_eq_true h6
  rw [e] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The table version of the inverse word. -/
def bk (tab : List (List Cell)) : List Bool → Pr → Pr :=
  chainBack (fun q => (cellAt tab q).2.1.2.1) (fun q => (cellAt tab q).2.1.2.2)

def bkOK (tab : List (List Cell)) : List Bool → Pr → Bool
  | [], _ => true
  | _ :: w, b => bkOK tab w b && live tab (bk tab w b)

theorem bk_eq {c : Ctx} {tab : List (List Cell)} (hT : TabOK c tab) :
    ∀ (w : List Bool) (b : Pr), bkOK tab w b = true →
      chainBack c.m0.back c.m1.back w b = bk tab w b
  | [], _, _ => rfl
  | a :: w, b, h => by
    have h2 : (bkOK tab w b && live tab (bk tab w b)) = true := h
    rw [Bool.and_eq_true] at h2
    have ih := bk_eq hT w b h2.1
    have sp := spec_of hT h2.2
    cases a
    · show c.m0.back (chainBack c.m0.back c.m1.back w b) = (cellAt tab (bk tab w b)).2.1.2.1
      rw [ih]
      exact sp.b0
    · show c.m1.back (chainBack c.m0.back c.m1.back w b) = (cellAt tab (bk tab w b)).2.1.2.2
      rw [ih]
      exact sp.b1

def qOf (tab : List (List Cell)) (p b : Pr) : Pr := bk tab (cellAt tab p).2.1.1 b

def posOK (tab : List (List Cell)) (p b : Pr) : Bool :=
  live tab p && bkOK tab (cellAt tab p).2.1.1 b && live tab (qOf tab p b)

def fe (tab : List (List Cell)) (x y : Pr) : ℤ :=
  dotl (cellAt tab x).2.2.1 (cellAt tab y).2.2.2

theorem fe_eq {c : Ctx} {tab : List (List Cell)} (hT : TabOK c tab) {x y : Pr}
    (hx : live tab x = true) (hy : live tab y = true) :
    E128.L56Five.Z.entry c.u c.bs c.rs x y = fe tab x y :=
  entry_fast (spec_of hT hy).col (spec_of hT hy).ids (spec_of hT hx).row

/-- `hD` is `fun _ => rfl` for every key (World.data k = build position (motion a0) (motion a1) steps). -/
theorem pos_eq {c : Ctx} {tab : List (List Cell)}
    (hD : ∀ p, (E128.L106Five.D c.k).choose p = E128.L55Five.chain c.m0 c.m1 (c.st p))
    (hT : TabOK c tab) {p b : Pr} (h : posOK tab p b = true) :
    ((E128.L106Five.D c.k).choose p).back b = qOf tab p b ∧
      live tab p = true ∧ live tab (qOf tab p b) = true := by
  rw [posOK, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h1, h3⟩
  rw [hD p, chain_back, (spec_of hT h1).word]
  exact bk_eq hT _ _ h2

theorem front_eq {c : Ctx} {v : E128.L68Five.Matrices} {tab : List (List Cell)}
    (hv : v c.k = E128.L56Five.Z.entry c.u c.bs c.rs)
    (hD : ∀ p, (E128.L106Five.D c.k).choose p = E128.L55Five.chain c.m0 c.m1 (c.st p))
    (hT : TabOK c tab) {ps : List Pr} {b : Pr}
    (h : ps.all (fun p => posOK tab p b) = true) :
    E128.L106Five.front v c.k ps b = (ps.map fun p => fe tab p (qOf tab p b)).sum := by
  unfold E128.L106Five.front
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨e, l1, l2⟩ := pos_eq hD hT (List.all_eq_true.mp h p hp)
  show v c.k p (((E128.L106Five.D c.k).choose p).back b) = fe tab p (qOf tab p b)
  rw [hv, e]
  exact fe_eq hT l1 l2

theorem back_lt {c : Ctx} {v : E128.L68Five.Matrices} {tab : List (List Cell)}
    (hv : v c.k = E128.L56Five.Z.entry c.u c.bs c.rs)
    (hD : ∀ p, (E128.L106Five.D c.k).choose p = E128.L55Five.chain c.m0 c.m1 (c.st p))
    (hT : TabOK c tab) {a : Pr} {ps : List Pr} {b : Pr}
    (hr : (E128.L106Five.D c.k).rank a < (E128.L106Five.D c.k).rank b)
    (h : ps.all (fun p => posOK tab p b) = true) :
    E128.L106Five.reversePart v c.k a ps b =
      (ps.map fun p => fe tab (qOf tab p b) p).sum := by
  unfold E128.L106Five.reversePart
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨e, l1, l2⟩ := pos_eq hD hT (List.all_eq_true.mp h p hp)
  show (if (E128.L106Five.D c.k).rank a < (E128.L106Five.D c.k).rank b
      then v c.k (((E128.L106Five.D c.k).choose p).back b) p else 0) = fe tab (qOf tab p b) p
  rw [if_pos hr, hv, e]
  exact fe_eq hT l2 l1

theorem zero_sum : ∀ l : List Pr, (l.map fun _ => (0 : ℤ)).sum = 0
  | [] => rfl
  | _ :: l => by
    show (0 : ℤ) + (l.map fun _ => (0 : ℤ)).sum = 0
    rw [zero_sum l, add_zero]

theorem back_ge {v : E128.L68Five.Matrices} {k : ℕ} {a : Pr} {ps : List Pr} {b : Pr}
    (hr : ¬ (E128.L106Five.D k).rank a < (E128.L106Five.D k).rank b) :
    E128.L106Five.reversePart v k a ps b = 0 := by
  have e : (fun p : Pr => if (E128.L106Five.D k).rank a < (E128.L106Five.D k).rank b
      then v k (((E128.L106Five.D k).choose p).back b) p else 0) = fun _ => (0 : ℤ) := by
    funext p
    exact if_neg hr
  exact (congrArg (fun f : Pr → ℤ => (ps.map f).sum) e).trans (zero_sum ps)

/-- The two score fields of `E128.L106Five.Agrees` for one group. -/
def scoreOK (k : ℕ) (tab : List (List Cell)) (a : Pr) (ps : List Pr) (b : Pr) (f r : ℤ) : Bool :=
  ps.all (fun p => posOK tab p b) &&
  decide ((ps.map fun p => fe tab p (qOf tab p b)).sum = f) &&
  (if (E128.L106Five.D k).rank a < (E128.L106Five.D k).rank b
    then decide ((ps.map fun p => fe tab (qOf tab p b) p).sum = r) else decide (r = 0))

theorem score_of {c : Ctx} {v : E128.L68Five.Matrices} {tab : List (List Cell)}
    (hv : v c.k = E128.L56Five.Z.entry c.u c.bs c.rs)
    (hD : ∀ p, (E128.L106Five.D c.k).choose p = E128.L55Five.chain c.m0 c.m1 (c.st p))
    (hT : TabOK c tab) {a : Pr} {ps : List Pr} {b : Pr} {f r : ℤ}
    (h : scoreOK c.k tab a ps b f r = true) :
    E128.L106Five.front v c.k ps b = f ∧ E128.L106Five.reversePart v c.k a ps b = r := by
  rw [scoreOK, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨(front_eq hv hD hT h1).trans (of_decide_eq_true h2), ?_⟩
  by_cases hr : (E128.L106Five.D c.k).rank a < (E128.L106Five.D c.k).rank b
  · rw [if_pos hr] at h3
    exact (back_lt hv hD hT hr h1).trans (of_decide_eq_true h3)
  · rw [if_neg hr] at h3
    rw [of_decide_eq_true h3]
    exact back_ge hr

#print axioms entry_fast
#print axioms chain_back
#print axioms spec_of
#print axioms bk_eq
#print axioms score_of
end
end E128.HF3
