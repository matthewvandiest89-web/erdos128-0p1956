import L68TopRoute

/- Certify each line once and assemble complete roots from a list of lines. -/
namespace E128.L68Route
open E128.L46Odd
open E128.Eight (I7)
noncomputable section
set_option maxHeartbeats 650000

structure Line where
  col : ℕ
  perm : ℕ
  page : {p : Page // valid p = true}

def fits (k : ℕ) (l : Line) := matchesLine l.page.val l.perm k l.col
def lined (k : ℕ) (l : List Line) :=
  decide (l.map Line.col = I7 k) && l.all (fits k)
def entry (B : ℤ) (d : Block7) (k : ℕ) (l : Line) :=
  routed B d l.page.val l.perm k l.col
def collect (B : ℤ) (d : Block7) (k : ℕ) (l : List Line) :=
  (l.map (entry B d k)).sum

private theorem cells (l : List Line) :
    (l.map (fun x => [x.col])).flatten = l.map Line.col := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.flatten_cons,ih,List.cons_append,List.nil_append]

attribute [local irreducible] portion7 line7 score7 chunk7 I7

theorem collect_eq (B : ℤ) (d : Block7) {k : ℕ} {l : List Line}
    (h : lined k l = true) :
    collect B d k l = portion7 B d k := by
  rw [lined,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : I7 k = (l.map (fun x => [x.col])).flatten := h.1.symm.trans (cells l).symm
  rw [collect,portion7_chunks B d k _ he,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => ?_
  exact routed_eq B d x.page.property (c := x.perm) (k := k) (a := x.col) (List.all_eq_true.mp h.2 x hx)

theorem goal_of_collect {d : Block7} {k : ℕ} {l : List Line} {t : Totals7}
    (hd : Active7 k d) (hl : lined k l = true)
    (ht : collect E128.L68Top.base d k l = t) :
    E128.L68Top.Goal k t :=
  ⟨d,hd,(collect_eq E128.L68Top.base d hl).symm.trans ht⟩

#print axioms collect_eq
#print axioms goal_of_collect
end
end E128.L68Route
