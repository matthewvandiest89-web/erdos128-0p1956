import L52BaseEnd30
import L56BaseGram

/- The signed base-4 contribution is checked only after adding every key.
   Partial keys may have negative digits.  K30 is already discharged. -/
namespace E128.L56Base
open E128.L46Base E128.L52Base
open E128.L38Join (Need table4 fourTerm)
open E128.L38Outer (code)
open E128.L41Base.Pack (half radix)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def Done (k : ℕ) (t : Tot) := ∃ z, ExactAt k z ∧ subtotal k z = t

attribute [local irreducible] subtotal kernel4 table4 K30.target

theorem done30 : Done 30 K30.target := ⟨z30,exact30,K30.checked⟩

theorem done11 {g : KeyMatrix} {t : Tot} (hg : GramAt 11 g)
    (ht : subtotal 11 (together K11.direct g) = t) : Done 11 t :=
  ⟨_,exact_eleven hg,ht⟩

def totals (a b c d e f : Tot) : ℕ → Tot
  | 0 => a
  | 1 => b
  | 3 => c
  | 11 => d
  | 12 => e
  | 13 => f
  | _ => K30.target

def allKeys (a b c d e f : Tot) : Tot :=
  a + (b + (c + (d + (e + (f + K30.target)))))

theorem seven (t : ℕ → ℤ) :
    (∑ k ∈ roots4.toFinset, t k) =
    t 0 + (t 1 + (t 3 + (t 11 + (t 12 + (t 13 + t 30))))) := by
  simp [roots4]

def checkTotals (t : Tot) (w : ℕ → ℤ) : Bool :=
  decide (t.1 < half) && decide (t.2 = code radix 410 w) &&
    (List.range 410).all (fun i => decide (0 ≤ w i ∧ w i < half))

theorem h4_of_six {a b c d e f : Tot} {w : ℕ → ℤ}
    (h0 : Done 0 a) (h1 : Done 1 b) (h3 : Done 3 c)
    (h11 : Done 11 d) (h12 : Done 12 e) (h13 : Done 13 f)
    (hw : checkTotals (allKeys a b c d e f) w = true) :
    Need table4 fourTerm := by
  classical
  let t := totals a b c d e f
  have hc : ∀ k ∈ roots4, Done k (t k) := by
    intro k hk
    simp only [roots4,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h3
    · exact h11
    · exact h12
    · exact h13
    · exact done30
  let z : ℕ → KeyMatrix := fun k =>
    if h : k ∈ roots4 then Classical.choose (hc k h) else fun _ _ => 0
  have hz : ∀ k ∈ roots4, ExactAt k (z k) ∧ subtotal k (z k) = t k := by
    intro k hk
    dsimp only [z]
    rw [dif_pos hk]
    exact Classical.choose_spec (hc k hk)
  simp only [checkTotals,Bool.and_eq_true,decide_eq_true_eq] at hw
  refine h4_totals z t w (fun k hk => (hz k hk).1) (fun k hk => (hz k hk).2) ?_ ?_ ?_
  · rw [seven]
    exact hw.1.1
  · rw [seven]
    exact hw.1.2
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hw.2 i (List.mem_range.mpr hi))

#print axioms done30
#print axioms done11
#print axioms seven
#print axioms h4_of_six
end
end E128.L56Base
