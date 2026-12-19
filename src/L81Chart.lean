import L78Global
import L46OddProject

/- Collect one 104-bit subtotal per root. Each Goal includes the validity
   proof of the chart actually used in that sum. -/
namespace E128.L81Chart
open E128.L29 E128.L30 E128.L33Top E128.L36Top
open E128.L46Odd E128.L46Odd.Data E128.L38Final
open E128.L38Top (contribution)
open E128.L78Top (Chart Valid base104 half104 uniform vectorCap smallScore ht104)
noncomputable section
set_option maxHeartbeats 650000

def scoreOf (d : Chart) (s : Sig) :=
  uniform d (vectorCap d.l) s.1 s.2.1 s.2.2.1 s.2.2.2

def portion (d : Chart) (k : ℕ) :=
  ((walk7 k).map (token7 base104 (scoreOf d))).sum

def Goal (k : ℕ) (g : Totals7) : Prop :=
  ∃ d : Chart, Valid entries7 k d ∧ portion d k = g

attribute [local irreducible] owner roots slot9 pool walk7 scoreOf smallScore
  value table mass sevenSum entries7

theorem local_token (D : ℕ → Chart) {k : ℕ} {s : Sig} (hs : s ∈ walk7 k) :
    token7 base104 (smallScore D) s = token7 base104 (scoreOf (D k)) s := by
  simp only [token7,contribution,smallScore,scoreOf,(origin_walk hs).1]

theorem split_totals (D : ℕ → Chart) (ks : List ℕ) :
    ((ks.flatMap walk7).map (token7 base104 (smallScore D))).sum =
      (ks.map fun k => portion (D k) k).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have he : (walk7 k).map (token7 base104 (smallScore D)) =
        (walk7 k).map (token7 base104 (scoreOf (D k))) :=
      List.map_congr_left (fun _ hs => local_token D hs)
    rw [List.flatMap_cons,List.map_append,List.sum_append,he,ih,List.map_cons,List.sum_cons]
    rfl

theorem subtotals (D : ℕ → Chart) (t : ℕ → Totals7)
    (ht : ∀ k ∈ roots, portion (D k) k = t k) :
    (roots.map t).sum =
      (∑ s ∈ pool, |contribution (smallScore D) s|,
       ∑ s ∈ pool, contribution (smallScore D) s * base104^(slot9 (owner s))) := by
  have he : roots.map (fun k => portion (D k) k) = roots.map t :=
    List.map_congr_left ht
  rw [← he,← split_totals]
  change (stream7.map (token7 base104 (smallScore D))).sum = _
  rw [tokens7,← List.sum_toFinset _ stream7_nodup,← List.sum_toFinset _ stream7_nodup,
    stream7_pool]

theorem ht_of_goals (t : ℕ → Totals7) (W : ℕ → ℤ)
    (hg : ∀ k ∈ roots, Goal k (t k))
    (hs : (roots.map t).sum.1 < half104)
    (hw : ∀ i < 1897, 0 ≤ W i + half104 ∧ W i + half104 < base104)
    (he : (roots.map t).sum.2 = E128.L38Outer.code base104 1897 W)
    (pass : ∀ x ∈ table, x.a ≠ 0 →
      x.a * mass x.mask * (E128.L78Top.scale : ℤ) ≤ 50000000 * W (slot9 x.mask)) :
    ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask := by
  classical
  let D : ℕ → Chart := fun k =>
    if h : k ∈ roots then Classical.choose (hg k h)
    else ⟨fun _ => 0,[],[]⟩
  have h : ∀ k ∈ roots, Valid entries7 k (D k) ∧ portion (D k) k = t k := by
    intro k hk
    dsimp only [D]
    rw [dif_pos hk]
    exact Classical.choose_spec (hg k hk)
  rw [subtotals D t (fun k hk => (h k hk).2)] at hs he
  exact ht104 project7_all D (fun k hk => (h k hk).1) W hs hw he pass

#print axioms local_token
#print axioms subtotals
#print axioms ht_of_goals
end
end E128.L81Chart
