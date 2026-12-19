import L36TopEmpty
import L38TopRatio
import L38TopWellFormed

/-! Assemble the Top column with no per-key valid9 checks and no
    per-signature histogram. Only nonzero targets need a numerical score. -/
namespace E128.L38Top
open E128.L29 E128.L30 E128.L33 E128.L33Top E128.L35 E128.L36Top Finset
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

attribute [local irreducible] table R9 fingerprint inverse9 signature rebuild raw active value
  E128.Eight.permN valid9 free9 topDomain autCount owner weighted pool filed

theorem row_mem {x : Row} (hx : x ∈ table) : x.mask ∈ R9 := by
  rw [← table_masks]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

def top_row (x : Row) (hx : x ∈ table) (N : ℤ)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hm : x.a ≠ 0 → (autCount x.mask : ℤ) * N = 362880)
    (hl : ∀ s ∈ pool, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (hb : x.a ≠ 0 → x.a * N * (den : ℤ) ≤ 50000000 * weighted (filed x.mask) lo) :
    TopCert x := by
  by_cases hz : x.a = 0
  · exact zero_cert x hx hz
  have hr := row_mem hx
  obtain ⟨ht,hn⟩ := r9_valid hr
  refine ratioCert filed_routing x hr ht hn N (hm hz) lo den hp ?_ (hb hz)
  intro s hs
  unfold filed at hs
  exact hl s (mem_filter.mp hs).1

theorem top_column (N : ℕ → ℤ)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hm : ∀ r ∈ R9, (autCount r : ℤ) * N r = 362880)
    (hl : ∀ s ∈ pool, (lo s : ℚ) ≤ (den : ℚ) * value s)
    (hb : ∀ x ∈ table, x.a ≠ 0 →
      x.a * N x.mask * (den : ℤ) ≤ 50000000 * weighted (filed x.mask) lo) :
    ∀ x ∈ table, TopBound x :=
  fun x hx => fromTop (top_row x hx (N x.mask) lo den hp
    (fun _ => hm _ (row_mem hx)) hl (hb x hx))

#print axioms top_row
#print axioms top_column
end
end E128.L38Top
