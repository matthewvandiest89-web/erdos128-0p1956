import L75FiveGram
import L70FiveEnvelope

/- Compress a strip of directed matrix columns. The right factors
   are independent of the left pair. Merge equal left row indices,
   then precompute six multiples per remaining row. -/
namespace E128.L75Five
open E128.L33Five (Pair)
open E128.L38Base (dotZ)
open E128.L56Five.Z (IBlock IProd Linear K L base bitZ rowZ blTerm prTerm entry)
open E128.L41Base.Pack (encode encode_zero encode_mul encode_plus
  pad readRow digit_encode radix half)
open E128.L66Base (jump jump_eq)
open E128.L70Five (envelope ceiling bounded)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

abbrev Atom := ℕ × ℤ
def mix (u : ℕ → Linear) (x : Pair) (r : List Atom) : ℤ :=
  (r.map fun q => rowZ (u q.1) x * q.2).sum

def storeOne (a : Atom) : List Atom → List Atom
  | [] => [a]
  | b::bs => if a.1 = b.1 then (b.1,a.2+b.2)::bs else b::storeOne a bs

def merge (r : List Atom) := r.foldr storeOne []

private theorem mix_cons (u : ℕ → Linear) (x : Pair) (a : Atom) (r : List Atom) :
    mix u x (a::r) = rowZ (u a.1) x * a.2 + mix u x r := by
  simp only [mix,List.map_cons,List.sum_cons]

private theorem stored (u : ℕ → Linear) (x : Pair) (a : Atom) (r : List Atom) :
    mix u x (storeOne a r) = rowZ (u a.1) x * a.2 + mix u x r := by
  induction r with
  | nil => exact mix_cons u x a []
  | cons b r ih =>
    rw [storeOne]
    split
    · rename_i h
      simp only [mix_cons,h,mul_add,add_assoc]
    · rw [mix_cons,ih,mix_cons,add_left_comm]

theorem merge_eq (u : ℕ → Linear) (x : Pair) (r : List Atom) :
    mix u x (merge r) = mix u x r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change mix u x (storeOne a (merge r)) = _
    rw [stored,ih,mix_cons]

def value3 (u : Linear) (i e : ℤ) :=
  L*(i-i*(i-1))*e + u.s*(base-L*e)*i -
    2*(u.al+u.be*(i-1)+u.ga*(1-2*i+2*i*(i-1)))

private theorem reduce3 (u : Linear) (a b e : Bool) :
    let i := bitZ a
    let j := bitZ b
    let t := bitZ e
    value3 u (i+j) t = L*(i+j-2*i*j)*t + u.s*(base-L*t)*(i+j) -
      2*(u.al+u.be*(i+j-1)+u.ga*(2*i-1)*(2*j-1)) := by
  dsimp only
  cases a <;> cases b <;> simp [value3,bitZ] <;> ring

def six (u : Linear) (w : ℤ) : List ℤ :=
  [value3 u 0 0*w,value3 u 1 0*w,value3 u 2 0*w,
   value3 u 0 1*w,value3 u 1 1*w,value3 u 2 1*w]

def pick (a b e : Bool) := a.toNat+b.toNat+3*e.toNat

private theorem six_pick (u : Linear) (w : ℤ) (a b e : Bool) :
    (six u w).getD (pick a b e) 0 = value3 u (bitZ a + bitZ b) (bitZ e) * w := by
  cases a <;> cases b <;> cases e <;> rfl

abbrev Choice := ℕ × List ℤ
def prepare (u : ℕ → Linear) (r : List Atom) : List Choice :=
  r.map fun q => ((u q.1).cells,six (u q.1) q.2)

def select (x : Pair) (l : List Choice) : ℤ :=
  (l.map fun q => q.2.getD
    (pick (q.1.testBit x.1) (q.1.testBit x.2.1) x.2.2) 0).sum

theorem select_eq (u : ℕ → Linear) (x : Pair) (r : List Atom) :
    select x (prepare u r) = mix u x r := by
  unfold select prepare mix
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply,six_pick,reduce3,rowZ]

def packTerms {α : Type} (n : ℕ) (key : α → ℕ) (f : α → ℕ → ℤ)
    (l : List α) : List Atom := l.map fun a => (key a,encode n (f a))

private theorem packed {α : Type} (n : ℕ) (key : α → ℕ) (f : α → ℕ → ℤ)
    (l : List α) (u : ℕ → Linear) (x : Pair) :
    mix u x (packTerms n key f l) =
      encode n (fun j => (l.map fun a => rowZ (u (key a)) x * f a j).sum) := by
  induction l with
  | nil => simp [mix,packTerms,encode_zero]
  | cons a l ih =>
    change mix u x ((key a,encode n (f a)) :: packTerms n key f l) = _
    rw [mix_cons,ih]
    simp only [encode_mul,encode_plus,List.map_cons,List.sum_cons]

def right (n : ℕ) (ys : ℕ → Pair) (u : ℕ → Linear) (bs : List IBlock) (ps : List IProd) :=
  packTerms n (fun b : IBlock => b.1)
    (fun b j => 2*K*dotZ b.2 (ys j).1 (ys j).2.1) bs ++
  packTerms n (fun p : IProd => p.2.1)
    (fun p j => -p.1 * rowZ (u p.2.2) (ys j)) ps

private theorem mix_append (u : ℕ → Linear) (x : Pair) (r s : List Atom) :
    mix u x (r++s) = mix u x r + mix u x s := by
  simp only [mix,List.map_append,List.sum_append]

theorem strip (n : ℕ) (ys : ℕ → Pair) (u : ℕ → Linear)
    (bs : List IBlock) (ps : List IProd) (x : Pair) :
    select x (prepare u (merge (right n ys u bs ps))) =
      encode n (fun j => entry u bs ps x (ys j)) := by
  rw [select_eq,merge_eq,right,mix_append,packed,packed,encode_plus] <;> rfl

private theorem digit_bounds {z : ℤ} (hz : |z| ≤ ceiling) :
    0 ≤ z+half ∧ z+half < radix := by
  have hh : ceiling ≤ half := by decide +kernel
  have hr : ceiling+half < radix := by decide +kernel
  rw [abs_le] at hz
  omega

attribute [local irreducible] prepare merge right select entry
theorem recover {n : ℕ} {ys : ℕ → Pair} {u : ℕ → Linear}
    {bs : List IBlock} {ps : List IProd} {l : List Choice} {z : ℤ}
    (hl : l = prepare u (merge (right n ys u bs ps)))
    (hz : z = pad n) (hb : envelope u bs ps ≤ ceiling)
    (x : Pair) {j : ℕ} (hj : j < n) :
    jump z (select x l) j = entry u bs ps x (ys j) := by
  rw [hl,hz,jump_eq,strip,readRow,pad,encode_plus]
  rw [digit_encode n _ (fun i _ => digit_bounds (bounded hb x (ys i))) j hj,
    add_sub_cancel_right]

#print axioms merge_eq
#print axioms select_eq
#print axioms strip
#print axioms recover
end
end E128.L75Five
