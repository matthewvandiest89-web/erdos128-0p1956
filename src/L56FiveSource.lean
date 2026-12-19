import L54FiveBridge

/- A short root-specific predicate on row numbers is checked against the
   actual 1548 metadata entries once. Product and block filters thereafter
   require neither traversal of the 11748 rows nor repeated metadata access. -/
namespace E128.L56Five
open E128.L27 E128.L29 E128.L30 E128.L33Five
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def late (i : ℕ) := rowsB.getD (i-10200) dflt
def keptBl (g : ℕ → Bool) := blk220b.filter fun b => g b.1
def keptPr (g : ℕ → Bool) := prods.filter fun p => g p.2.1
def marks (k : ℕ) := lowKeys.map fun q => decide (q = (5,k))
def flags (g : ℕ → Bool) := (List.range lowKeys.length).map fun i => g (10200+i)

attribute [local irreducible] lowKeys rowsB rowsA rows220b prods blk220b
theorem late_eq {i : ℕ} (h : 10200 ≤ i) : rowAt i = late i := by
  unfold rowAt late
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,rows220b_split,
    List.getElem?_append_right (by rw [rowsA_length]; omega),rowsA_length]

attribute [local irreducible] rowAt
variable {k : ℕ} {g : ℕ → Bool}

theorem gate_eq (h : marks k = flags g) {i : ℕ}
    (h1 : 10200 ≤ i) (h2 : i-10200 < lowKeys.length) :
    (((rowAt i).1 == 5) && decide (k = (rowAt i).2.rkey)) = g i := by
  have a : i-10200 < (marks k).length := by simpa [marks] using h2
  have b : i-10200 < (flags g).length := by simpa [flags] using h2
  have e := congrArg (fun l : List Bool => l.getD (i-10200) false) h
  change (marks k).getD (i-10200) false = (flags g).getD (i-10200) false at e
  unfold marks at a
  unfold flags at b
  unfold marks flags at e
  rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b] at e
  simp only [List.getElem_map,List.getElem_range,show 10200+(i-10200) = i by omega] at e
  have hr := (rowAt_low h1 h2).2
  rw [List.getD_eq_getElem _ _ h2] at hr
  rw [← hr] at e
  rw [← e]
  change _ = decide (((rowAt i).1,(rowAt i).2.rkey) = (5,k))
  by_cases hx : (rowAt i).1 = 5
  · simp [hx, eq_comm]
  · have hb : ((rowAt i).1 == 5) = false := by
      cases he : ((rowAt i).1 == 5) with
      | false => rfl
      | true => exact (hx (eq_of_beq he)).elim
    have hp : ((rowAt i).1, (rowAt i).2.rkey) ≠ (5, k) :=
      fun hpair => hx (congrArg Prod.fst hpair)
    simp only [hb, decide_eq_false hp, Bool.false_and]

private theorem filtered {α : Type} (l : List α) (a b c : α → Bool)
    (h : ∀ x ∈ l, (a x && b x) = c x) : (l.filter a).filter b = l.filter c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have he := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases ha : a x <;> cases hb : b x <;>
      simp [← he,ha,hb,ht]

theorem blocks_eq (h : marks k = flags g) : blocksAt k = keptBl g := by
  unfold blocksAt blocks keptBl
  refine filtered _ _ _ _ fun b hb => ?_
  have ht := List.all_eq_true.mp blkOK2_true b hb
  simp only [blkP,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact gate_eq h ht.1.1 ht.1.2

theorem products_eq (h : marks k = flags g) : productsAt k = keptPr g := by
  unfold productsAt products keptPr
  refine filtered _ _ _ _ fun p hp => ?_
  have ht := List.all_eq_true.mp prodOK2_true p hp
  simp only [prodP,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,_⟩,_⟩ := ht
  exact gate_eq h h1 h2

def bVal (x y : Pair) (b : Bl) :=
  rowSum (late b.1).2 x * (2*gram b.2 y)
def pVal (x y : Pair) (p : Pr) :=
  rowSum (late p.2.1).2 x * (-p.1 * rowSum (late p.2.2).2 y)
def actual (g : ℕ → Bool) (x y : Pair) :=
  ((keptBl g).map (bVal x y)).sum + ((keptPr g).map (pVal x y)).sum

attribute [local irreducible] keptBl keptPr
theorem actual_eq (h : marks k = flags g) (x y : Pair) :
    E128.L33Five.val (k,x,y) = actual g x y := by
  rw [val_filtered]
  change ((blocksAt k).map (bEntry (k,x,y))).sum +
    ((productsAt k).map (pEntry (k,x,y))).sum = _
  rw [blocks_eq h,products_eq h,actual]
  apply congrArg₂ (· + ·)
  · apply congrArg List.sum
    refine List.map_congr_left fun b hb => ?_
    unfold keptBl at hb
    have ht := List.all_eq_true.mp blkOK2_true b (List.mem_filter.mp hb).1
    simp only [blkP,Bool.and_eq_true,decide_eq_true_eq] at ht
    rw [bEntry,late_eq ht.1.1] <;> rfl
  · apply congrArg List.sum
    refine List.map_congr_left fun p hp => ?_
    unfold keptPr at hp
    have ht := List.all_eq_true.mp prodOK2_true p (List.mem_filter.mp hp).1
    simp only [prodP,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨h1,_⟩,h3⟩,_⟩,_⟩,_⟩ := ht
    rw [pEntry,late_eq h1,late_eq h3] <;> rfl

#print axioms gate_eq
#print axioms actual_eq
end
end E128.L56Five
