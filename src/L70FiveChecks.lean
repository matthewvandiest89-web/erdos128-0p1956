import L70FiveCount
import L68FiveBank

/- These tests read the coefficients only. The block and product
   checks are independent. None evaluates even one graph completion. -/
namespace E128.L70Five
open E128.L33Five (Pair)
open E128.L56Five.Z
open E128.L55Five (labels)
open E128.L68Five (bank)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

private theorem pieces (u : ℕ → Linear) (b : List IBlock) (p : List IProd)
    (hb : (b.map (boundBl u)).sum ≤ 2^339)
    (hp : (p.map (boundPr u)).sum ≤ 2^339) :
    ∀ x y, |entry u b p x y| ≤ ceiling := by
  intro x y
  have hm : envelope u b p ≤ ceiling :=
    (add_le_add hb hp).trans (by decide +kernel)
  exact bounded hm x y

private theorem gram0 :
    (Batch0.bl.map (boundBl Batch0.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod0 :
    (Batch0.pr.map (boundPr Batch0.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram1 :
    (Batch1.bl.map (boundBl Batch1.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod1 :
    (Batch1.pr.map (boundPr Batch1.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram3 :
    (Batch3.bl.map (boundBl Batch3.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod3 :
    (Batch3.pr.map (boundPr Batch3.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram11 :
    (Batch11.bl.map (boundBl Batch11.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod11 :
    (Batch11.pr.map (boundPr Batch11.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram12 :
    (Batch12.bl.map (boundBl Batch12.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod12 :
    (Batch12.pr.map (boundPr Batch12.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram13 :
    (Batch13.bl.map (boundBl Batch13.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod13 :
    (Batch13.pr.map (boundPr Batch13.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram30 :
    (Batch30.bl.map (boundBl Batch30.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod30 :
    (Batch30.pr.map (boundPr Batch30.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram75 :
    (Batch75.bl.map (boundBl Batch75.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod75 :
    (Batch75.pr.map (boundPr Batch75.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram76 :
    (Batch76.bl.map (boundBl Batch76.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod76 :
    (Batch76.pr.map (boundPr Batch76.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram77 :
    (Batch77.bl.map (boundBl Batch77.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod77 :
    (Batch77.pr.map (boundPr Batch77.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram86 :
    (Batch86.bl.map (boundBl Batch86.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod86 :
    (Batch86.pr.map (boundPr Batch86.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram94 :
    (Batch94.bl.map (boundBl Batch94.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod94 :
    (Batch94.pr.map (boundPr Batch94.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram222 :
    (Batch222.bl.map (boundBl Batch222.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod222 :
    (Batch222.pr.map (boundPr Batch222.data)).sum ≤ 2^339 := by decide +kernel

private theorem gram236 :
    (Batch236.bl.map (boundBl Batch236.data)).sum ≤ 2^339 := by decide +kernel
private theorem prod236 :
    (Batch236.pr.map (boundPr Batch236.data)).sum ≤ 2^339 := by decide +kernel

attribute [local irreducible] entry boundBl boundPr

theorem bank_small : Small bank := by
  intro k hk
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pieces Batch0.data Batch0.bl Batch0.pr gram0 prod0
  · exact pieces Batch1.data Batch1.bl Batch1.pr gram1 prod1
  · exact pieces Batch3.data Batch3.bl Batch3.pr gram3 prod3
  · exact pieces Batch11.data Batch11.bl Batch11.pr gram11 prod11
  · exact pieces Batch12.data Batch12.bl Batch12.pr gram12 prod12
  · exact pieces Batch13.data Batch13.bl Batch13.pr gram13 prod13
  · exact pieces Batch30.data Batch30.bl Batch30.pr gram30 prod30
  · exact pieces Batch75.data Batch75.bl Batch75.pr gram75 prod75
  · exact pieces Batch76.data Batch76.bl Batch76.pr gram76 prod76
  · exact pieces Batch77.data Batch77.bl Batch77.pr gram77 prod77
  · exact pieces Batch86.data Batch86.bl Batch86.pr gram86 prod86
  · exact pieces Batch94.data Batch94.bl Batch94.pr gram94 prod94
  · exact pieces Batch222.data Batch222.bl Batch222.pr gram222 prod222
  · exact pieces Batch236.data Batch236.bl Batch236.pr gram236 prod236

#print axioms bank_small
end
end E128.L70Five
