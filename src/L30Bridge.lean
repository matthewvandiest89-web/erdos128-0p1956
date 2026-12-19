import L30Split

/-! Scale by 10^8 after averaging over permutations. Every row stores
    three INTEGER LOWER bounds. The density term is bounded uniformly. -/
namespace E128.L30
open E128.L29 Finset
universe u

structure Row where
  mask : ℕ
  a : ℤ
  b : ℤ
  c : ℤ

def ok (x : Row) : Bool := decide (21 < x.a + x.b + x.c)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
attribute [local irreducible] R9 E128.Eight.genD sq220b E128.L27.rows220b
  E128.L27.blk220b E128.L27.prods cutRows

def scale : ℚ := 100000000 / 362880

theorem scale_pos : 0 < scale := by unfold scale; norm_num

theorem density_floor (r : ℕ) : -21 ≤ scale * total r dens := by
  have bound : ∀ m : ℕ, -(21 / 100000000 : ℚ) ≤ dens m := by
    intro m
    unfold dens e01T E128.Six.b2q tt220b
    split <;> norm_num
  have h : (∑ _σ : P, -(21 / 100000000 : ℚ)) ≤ total r dens :=
    Finset.sum_le_sum fun σ _ => bound _
  have card : Fintype.card P = 362880 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h scale_pos.le)
  unfold scale
  norm_num

def TopBound (x : Row) : Prop := (x.a : ℚ) ≤ scale * two (run x.mask top)
def BaseBound (x : Row) : Prop := (x.b : ℚ) ≤ scale * total x.mask base
def FiveBound (x : Row) : Prop := (x.c : ℚ) ≤ scale * six (run x.mask q5)

theorem row_sound (x : Row) (h : ok x = true)
    (ha : TopBound x) (hb : BaseBound x) (hc : FiveBound x) : 0 < orbitQ x.mask := by
  have hint : 21 < x.a + x.b + x.c := of_decide_eq_true h
  have hrat : (21 : ℚ) < x.a + (x.b : ℚ) + x.c := by exact_mod_cast hint
  unfold TopBound at ha
  unfold BaseBound at hb
  unfold FiveBound at hc
  apply pos_of_mul_pos_right _ scale_pos.le
  rw [orbit_split, mul_add, mul_add, mul_add]
  exact lt_of_lt_of_le (by linarith only [hrat] :
    (0 : ℚ) < ↑x.a + ↑x.b + ↑x.c + -21)
    (add_le_add (add_le_add (add_le_add ha hb) hc) (density_floor _))

theorem check_of_bounds (xs : List Row) (hm : xs.map Row.mask = R9)
    (hok : xs.all ok = true)
    (ha : ∀ x ∈ xs, TopBound x) (hb : ∀ x ∈ xs, BaseBound x)
    (hc : ∀ x ∈ xs, FiveBound x) : OrbitCheck := by
  rw [orbitCheck_iff, ← hm]
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact row_sound x (List.all_eq_true.mp hok _ hx) (ha x hx) (hb x hx) (hc x hx)

#print axioms density_floor
#print axioms check_of_bounds
end
end E128.L30
