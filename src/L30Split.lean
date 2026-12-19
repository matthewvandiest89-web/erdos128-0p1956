import E128.L29Main

/-! Erdős 128. Exact order reduction for the 220b orbit sums.
    This file does not depend on generated numerical data. -/
namespace E128.L30
open E128.L29 E128.L27 E128.Eight Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
attribute [local irreducible] R9 E128.Eight.genD sq220b rows220b blk220b prods cutRows

abbrev P := Equiv.Perm (Fin 9)

/-- Fold the two possible orientations of one pair without assuming symmetry. -/
theorem sum_pair (a b : Fin 9) (hab : a ≠ b) (f : P → ℚ) :
    ∑ σ, f σ = ∑ σ : P, if σ a < σ b then f σ + f (σ * Equiv.swap a b) else 0 := by
  let g : P → ℚ := fun σ => if σ a < σ b then f (σ * Equiv.swap a b) else 0
  have h : ∑ σ, g σ = ∑ σ : P, if σ b < σ a then f σ else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) g]
    apply Finset.sum_congr rfl
    intro σ _
    change g (σ * Equiv.swap a b) = _
    simp [g, Equiv.Perm.mul_apply, mul_assoc]
  calc
    _ = ∑ σ : P, ((if σ a < σ b then f σ else 0) +
           (if σ b < σ a then f σ else 0)) := by
      apply Finset.sum_congr rfl
      intro σ _
      rcases lt_or_gt_of_ne (σ.injective.ne hab) with hl | hl
      · simp [hl,not_lt.mpr hl.le]
      · simp [hl,not_lt.mpr hl.le]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← h, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hl : σ a < σ b <;> simp [g,hl]

def six (f : P → ℚ) : ℚ :=
  ∑ σ : P with σ 5 < σ 6 ∧ σ 7 < σ 8,
    (f σ + f (σ * Equiv.swap 5 6) +
    (f (σ * Equiv.swap 7 8) + f (σ * Equiv.swap 7 8 * Equiv.swap 5 6)))

theorem sum_six (f : P → ℚ) : ∑ σ, f σ = six f := by
  rw [sum_pair 5 6 (by decide),sum_pair 7 8 (by decide)]
  unfold six
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  have s5 : Equiv.swap (7 : Fin 9) 8 5 = 5 := by decide
  have s6 : Equiv.swap (7 : Fin 9) 8 6 = 6 := by decide
  by_cases a : σ 5 < σ 6 <;> by_cases b : σ 7 < σ 8 <;>
    simp [Equiv.Perm.mul_apply,s5,s6,a,b]

abbrev Sq := ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ))
abbrev Bl := ℕ × List (ℚ × List (ℕ × ℚ))
abbrev Pr := ℚ × ℕ × ℕ
def evSq (s : Sq) (m : ℕ) := sqT s.1 s.2.1 s.2.2.1 s.2.2.2 m
def evBl (b : Bl) (m : ℕ) := locT (rowAt b.1) b.2 m
def evPr (p : Pr) (m : ℕ) :=
  prodT (rowAt p.2.1).1 (rowAt p.2.1).2 (rowAt p.2.2).2 p.1 m

def part {α : Type} (l : List α) (key : α → Bool) (ev : α → ℕ → ℚ) (m : ℕ) : ℚ :=
  ((l.filter key).map fun x => ev x m).sum

theorem part_split {α : Type} (l : List α) (key : α → Bool) (ev : α → ℕ → ℚ) (m : ℕ) :
    (l.map fun x => ev x m).sum =
      part l key ev m + part l (fun x => !(key x)) ev m := by
  unfold part
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : key a <;> simp [h,ih] <;> ring

def top (m : ℕ) : ℚ :=
  part cutRows (fun x => x.1 == 7) cutT m + part sq220b (fun x => x.1 == 7) evSq m
def q5 (m : ℕ) : ℚ :=
  part blk220b (fun x => (rowAt x.1).1 == 5) evBl m +
  part prods (fun x => (rowAt x.2.1).1 == 5) evPr m
def base (m : ℕ) : ℚ :=
  part cutRows (fun x => !(x.1 == 7)) cutT m +
  part blk220b (fun x => !((rowAt x.1).1 == 5)) evBl m +
  part prods (fun x => !((rowAt x.2.1).1 == 5)) evPr m +
  part sq220b (fun x => !(x.1 == 7)) evSq m
def dens (m : ℕ) := e01T tt220b m

theorem split_Fq (m : ℕ) : Fq m = top m + base m + q5 m + dens m := by
  unfold Fq FqOf top base q5 dens
  change (cutRows.map (fun x => cutT x m)).sum + (blk220b.map (fun x => evBl x m)).sum +
    (prods.map (fun x => evPr x m)).sum + (sq220b.map (fun x => evSq x m)).sum + _ = _
  rw [part_split cutRows (fun x => x.1 == 7) cutT,
      part_split blk220b (fun x => (rowAt x.1).1 == 5) evBl,
      part_split prods (fun x => (rowAt x.2.1).1 == 5) evPr,
      part_split sq220b (fun x => x.1 == 7) evSq]
  ring

def run (r : ℕ) (f : ℕ → ℚ) (σ : P) := f (permN 9 r σ)
def total (r : ℕ) (f : ℕ → ℚ) := ∑ σ, run r f σ
def two (f : P → ℚ) :=
  ∑ σ : P with σ 7 < σ 8, (f σ + f (σ * Equiv.swap 7 8))

theorem orbit_split (r : ℕ) : orbitQ r =
    two (run r top) + total r base + six (run r q5) + total r dens := by
  have h : total r top = two (run r top) := by
    unfold total two
    rw [Finset.sum_filter,sum_pair 7 8 (by decide)]
  rw [← h, ← sum_six]
  unfold total orbitQ run
  simp only [split_Fq,Finset.sum_add_distrib]

#print axioms orbit_split
end
end E128.L30
