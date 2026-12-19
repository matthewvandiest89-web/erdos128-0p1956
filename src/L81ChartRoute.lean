import L81Chart
import L68TopLines

/- Avoid doubly indexed list access in each scalar product. A single
   transpose is certified at legal cells. Routing reuses the L68 atlas. -/
namespace E128.L81Chart
open E128.L33Top E128.L36Top
open E128.L46Odd E128.L46Odd.Data
open E128.Eight (I7)
open E128.L38Top (contribution lastCell)
open E128.L78Top (Chart Valid Vector smallDot lowerCut vectorCap charge column uniform base104)
open E128.L68Route (Line fits lined matchesLine fetch byte slot_line)
noncomputable section
set_option maxHeartbeats 650000

def extract (l : List Vector) (i : ℕ) := l.map fun q => q.2.getD i 0
def inner : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x*y + inner xs ys
  | _, _ => 0

theorem inner_eq (l : List Vector) (i j : ℕ) :
    inner (extract l i) (extract l j) = smallDot l i j := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [extract,smallDot,List.map_cons,List.sum_cons,inner] at ih ⊢
    rw [ih]

structure Fast where
  cols : List (List ℤ)
  fee : ℤ
  cuts : List E128.L42Cut.Entry

def colOK (d : Chart) (k : ℕ) (r : Fast) (a : ℕ) : Prop :=
  r.cols.getD a [] = extract d.l (column d k a)

structure Prepared (d : Chart) (k : ℕ) (r : Fast) : Prop where
  cols : ∀ a ∈ I7 k, colOK d k r a
  fee : r.fee = charge d.l (vectorCap d.l)
  cuts : r.cuts = d.cuts

def rate (r : Fast) (s : Sig) :=
  lowerCut r.cuts s.2.1 s.2.2.1 s.2.2.2 -
    2*inner (r.cols.getD s.2.1 []) (r.cols.getD s.2.2.1 []) - r.fee

def token (r : Fast) (l : Line) (s : Sig) : Totals7 :=
  let v := contribution (rate r) s
  (|v|,v * base104^(fetch l.page.val (byte l.perm (lastCell s.2.2.1 s.2.2.2))))

def run (r : Fast) (k : ℕ) (l : Line) :=
  ((line7 k l.col).map (token r l)).sum

def collect (r : Fast) (k : ℕ) (lines : List Line) := (lines.map (run r k)).sum

attribute [local irreducible] owner slot9 scoreOf smallDot lowerCut
  rate token charge fetch byte vectorCap

theorem rate_eq {d : Chart} {r : Fast} {k : ℕ} (h : Prepared d k r)
    {s : Sig} (hs : s ∈ walk7 k) : rate r s = scoreOf d s := by
  obtain ⟨hk,ha,hb⟩ := origin_walk hs
  have ha' := h.cols _ ha
  have hb' := h.cols _ hb
  unfold colOK at ha' hb'
  rw [rate,scoreOf,uniform,hk,ha',hb',inner_eq,h.fee,h.cuts]

theorem run_eq {d : Chart} {r : Fast} {k : ℕ} (h : Prepared d k r) {l : Line}
    (hc : l.col ∈ I7 k) (hl : fits k l = true) :
    run r k l = ((line7 k l.col).map (token7 base104 (scoreOf d))).sum := by
  unfold run
  apply congrArg List.sum
  refine List.map_congr_left fun s hs => ?_
  have hi : s ∈ walk7 k := List.mem_flatMap.mpr ⟨l.col,hc,hs⟩
  have hv : contribution (rate r) s = contribution (scoreOf d) s := by
    rw [contribution,contribution,rate_eq h hi]
  have he : fetch l.page.val (byte l.perm (lastCell s.2.2.1 s.2.2.2)) =
      slot9 (owner s) := by
    obtain ⟨h0,h1,_⟩ := origin_line hs
    rcases s with ⟨u,v,b,e⟩
    change u = k at h0
    change v = l.col at h1
    subst u
    subst v
    exact slot_line l.page.property (c:=l.perm) (k:=k) (a:=l.col) hl b e
  simp only [token,token7,hv,he]

private theorem regroup (d : Chart) (k : ℕ) (l : List Line) :
    (((l.map Line.col).flatMap (line7 k)).map (token7 base104 (scoreOf d))).sum =
    (l.map fun x => ((line7 k x.col).map (token7 base104 (scoreOf d))).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem collect_eq {d : Chart} {r : Fast} {k : ℕ} (h : Prepared d k r)
    {l : List Line} (hl : lined k l = true) :
    collect r k l = portion d k := by
  rw [lined,Bool.and_eq_true,decide_eq_true_eq] at hl
  rw [portion,walk7,← hl.1,regroup,collect]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => run_eq h ?_ (List.all_eq_true.mp hl.2 x hx)
  rw [← hl.1]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

theorem finish {k : ℕ} {d : Chart} {r : Fast} {l : List Line} {t : Totals7}
    (hd : Valid entries7 k d) (hr : Prepared d k r) (hl : lined k l = true)
    (ht : collect r k l = t) : Goal k t :=
  ⟨d,hd,(collect_eq hr hl).symm.trans ht⟩

#print axioms inner_eq
#print axioms rate_eq
#print axioms collect_eq
#print axioms finish
end
end E128.L81Chart
