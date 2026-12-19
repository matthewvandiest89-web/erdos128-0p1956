import L46OddBuckets
import L46OddSlots

/- The same 1,897 indices serve the grouped five-root contributions,
   the class masses and the seven-root column. The five-root witnesses
   supply the normalization needed in both columns. -/
namespace E128.L46Odd
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L38Five
open E128.L38Top (row_mem r9_valid)
open Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

structure Packed5 (R : Finset Sig) (z : Sig → ℤ) (w : ℕ → ℤ) (B H : ℤ) : Prop where
  positive : 0 < B
  room : H+H ≤ B
  total : (∑ p ∈ domain5 R, |term5 z p|) < H
  bounds : ∀ i < 1897, 0 ≤ w i + H ∧ w i + H < B
  identity : (∑ p ∈ domain5 R, term5 z p * B^(slot9 (dest p))) =
    E128.L38Outer.code B 1897 w

structure Packed7 (z : E128.L33Top.Sig → ℤ) (w : ℕ → ℤ) (B H : ℤ) : Prop where
  positive : 0 < B
  room : H+H ≤ B
  total : (∑ p ∈ E128.L36Top.pool, |E128.L38Top.contribution z p|) < H
  bounds : ∀ i < 1897, 0 ≤ w i + H ∧ w i + H < B
  identity : (∑ p ∈ E128.L36Top.pool,
    E128.L38Top.contribution z p * B^(slot9 (E128.L36Top.owner p))) =
    E128.L38Outer.code B 1897 w

structure Grouping (R : Finset Sig) (rep : Sig → Sig) (lo totals rates : Sig → ℤ) : Prop where
  belongs : ∀ s ∈ sourceKeys, rep s ∈ R
  related : ∀ s ∈ sourceKeys, Related s (rep s)
  sum_scores : ∀ t ∈ R, totals t = ∑ s ∈ sourceKeys, if rep s = t then lo s else 0
  sum_rates : ∀ t ∈ R, rates t = ∑ s ∈ sourceKeys, if rep s = t then fee s.1 else 0

def scale5 : ℤ := 5 * 10^91
def scale7 : ℕ := 25 * 10^120

attribute [local irreducible] R9 table byRow weighted fee sourceKeys bits domain5
  E128.L36Top.pool E128.L33Top.value E128.L33Top.autCount E128.L33Five.val slot9

theorem packed5_eq {R : Finset Sig} {z : Sig → ℤ} {w : ℕ → ℤ} {B H : ℤ}
    (h : Packed5 R z w B H) (r : ℕ) (hr : r ∈ R9) :
    weighted r R z = w (slot9 r) :=
  packed_five h.positive h.room slot9 (fun i hi => (indexed9 i hi).1)
    unique9 R z w h.total h.bounds h.identity r hr

theorem shared_mass {R : Finset Sig} {rep : Sig → Sig} {lo totals rates : Sig → ℤ}
    {N : ℕ → ℤ} {B H : ℤ}
    (g : Grouping R rep lo totals rates) (h : Packed5 R rates N B H)
    (r : ℕ) (hr : r ∈ R9) : (E128.L33Top.autCount r : ℤ) * N (slot9 r) = 362880 := by
  obtain ⟨ht,hn⟩ := r9_valid hr
  have hm := normalized_total routed hr ht hn (fee_total ht) support
  rw [row_grouped hr R rep (fun s => fee s.1) rates g.belongs g.related g.sum_rates,
    packed5_eq h r hr] at hm
  exact hm

theorem odd_columns {R : Finset Sig} {rep : Sig → Sig} {lo totals rates : Sig → ℤ}
    {top : E128.L33Top.Sig → ℤ} {N W5 W7 : ℕ → ℤ} {B H B5 H5 B7 H7 : ℤ}
    (g : Grouping R rep lo totals rates)
    (hm : Packed5 R rates N B H) (h5 : Packed5 R totals W5 B5 H5)
    (h7 : Packed7 top W7 B7 H7)
    (v5 : ∀ s ∈ sourceKeys, (lo s : ℚ) = (scale5 : ℚ) * E128.L33Five.val s)
    (v7 : ∀ s ∈ E128.L36Top.pool, (top s : ℚ) ≤ (scale7 : ℚ) * E128.L33Top.value s)
    (ok5 : ∀ x ∈ table, x.c * N (slot9 x.mask) * scale5 ≤ 25000000 * W5 (slot9 x.mask))
    (ok7 : ∀ x ∈ table, x.a ≠ 0 →
      x.a * N (slot9 x.mask) * (scale7 : ℤ) ≤ 50000000 * W7 (slot9 x.mask)) :
    (∀ x ∈ table, FiveBound x) ∧ (∀ x ∈ table, TopBound x) := by
  constructor
  · refine exact_column scale5 (by norm_num [scale5]) R rep lo totals rates
      g.belongs g.related v5 g.sum_scores g.sum_rates ?_
    intro x hx
    rw [packed5_eq hm x.mask (row_mem hx),packed5_eq h5 x.mask (row_mem hx)]
    exact ok5 x hx
  · exact E128.L38Top.packed_column h7.positive h7.room slot9
      (fun r hr => (indexed9 r hr).1) unique9 (fun r => N (slot9 r))
      (shared_mass g hm) top scale7 (by norm_num [scale7]) v7 W7
      h7.total h7.bounds h7.identity ok7

#print axioms packed5_eq
#print axioms shared_mass
#print axioms odd_columns
end
end E128.L46Odd
