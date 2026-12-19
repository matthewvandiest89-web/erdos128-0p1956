import L37Packed
import L35Apply

/-! Triangle-free and normalized masks on the actual orbit table.
    For each edge b c, compare all smaller neighbours in one bit operation. -/
namespace E128.L38Top
open E128.L37 E128.L35 E128.L30 E128.L29 E128.Seven
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

def noTriangles (m : ℕ) : Bool :=
  scanLabels 9 fun c => scanLabels c fun b =>
    if adjC m b c then
      (((m / 2^cC b) &&& (m / 2^cC c)) % 2^b == 0)
    else true

attribute [local irreducible] adjC permN table R9

theorem ordered {m : ℕ} (h : noTriangles m = true)
    {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c < 9)
    (hab : adjC m a b = true) (hbc : adjC m b c = true) (hac : adjC m a c = true) :
    False := by
  rcases h₁.eq_or_lt with rfl | h₁
  · simp [adjC] at hab
  rcases h₂.eq_or_lt with rfl | h₂
  · simp [adjC] at hbc
  unfold noTriangles at h
  have hb := scan_sound (scan_sound h c h₃) b h₂
  rw [ite_eq_left hbc] at hb
  have he := congrArg (fun z : ℕ => z.testBit a) (eq_of_beq hb)
  rw [adjC,ite_eq_left h₁] at hab
  rw [adjC,ite_eq_left (lt_trans h₁ h₂)] at hac
  have hb' : m.testBit (a + cC b) = true := by rw [Nat.add_comm]; exact hab
  have hc' : m.testBit (a + cC c) = true := by rw [Nat.add_comm]; exact hac
  simp [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_div_two_pow,h₁,
    hb',hc'] at he

theorem unordered {m : ℕ} (h : noTriangles m = true)
    {a b c : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (hab : adjC m a b = true) (hbc : adjC m b c = true) (hac : adjC m a c = true) :
    False := by
  have hba := (adjC_comm m b a).trans hab
  have hcb := (adjC_comm m c b).trans hbc
  have hca := (adjC_comm m c a).trans hac
  rcases le_total a b with h₁ | h₁
  · rcases le_total b c with h₂ | h₂
    · exact ordered h h₁ h₂ hc hab hbc hac
    rcases le_total a c with h₃ | h₃
    · exact ordered h h₃ h₂ hb hac hcb hab
    · exact ordered h h₃ h₁ hb hca hab hcb
  · rcases le_total a c with h₂ | h₂
    · exact ordered h h₁ h₂ hc hba hac hbc
    rcases le_total b c with h₃ | h₃
    · exact ordered h h₃ h₂ ha hbc hca hba
    · exact ordered h h₃ h₁ ha hcb hba hca

theorem free_of_noTriangles {m : ℕ} (h : noTriangles m = true) : free9 m = true := by
  unfold free9
  apply decide_eq_true
  intro a b c
  exact unordered h a.isLt b.isLt c.isLt

def clean (x : Row) : Bool :=
  noTriangles x.mask && (permN 9 x.mask (fun i => i) == x.mask)

theorem clean_sound {x : Row} (h : clean x = true) : valid9 x.mask = true := by
  rw [clean,Bool.and_eq_true] at h
  rw [valid9,Bool.and_eq_true]
  exact ⟨free_of_noTriangles h.1,h.2⟩

set_option maxHeartbeats 1300000
private theorem clean00 : part00.all clean = true := by decide +kernel
private theorem clean01 : part01.all clean = true := by decide +kernel
private theorem clean02 : part02.all clean = true := by decide +kernel
private theorem clean03 : part03.all clean = true := by decide +kernel
private theorem clean04 : part04.all clean = true := by decide +kernel
private theorem clean05 : part05.all clean = true := by decide +kernel
private theorem clean06 : part06.all clean = true := by decide +kernel
private theorem clean07 : part07.all clean = true := by decide +kernel
private theorem clean08 : part08.all clean = true := by decide +kernel
private theorem clean09 : part09.all clean = true := by decide +kernel
private theorem clean10 : part10.all clean = true := by decide +kernel
private theorem clean11 : part11.all clean = true := by decide +kernel
private theorem clean12 : part12.all clean = true := by decide +kernel
private theorem clean13 : part13.all clean = true := by decide +kernel
private theorem clean14 : part14.all clean = true := by decide +kernel
private theorem clean15 : part15.all clean = true := by decide +kernel
private theorem clean16 : part16.all clean = true := by decide +kernel
private theorem clean17 : part17.all clean = true := by decide +kernel
private theorem clean18 : part18.all clean = true := by decide +kernel
private theorem clean19 : part19.all clean = true := by decide +kernel
private theorem clean20 : part20.all clean = true := by decide +kernel
private theorem clean21 : part21.all clean = true := by decide +kernel
private theorem clean22 : part22.all clean = true := by decide +kernel
private theorem clean23 : part23.all clean = true := by decide +kernel
private theorem clean24 : part24.all clean = true := by decide +kernel
private theorem clean25 : part25.all clean = true := by decide +kernel
private theorem clean26 : part26.all clean = true := by decide +kernel
private theorem clean27 : part27.all clean = true := by decide +kernel
private theorem clean28 : part28.all clean = true := by decide +kernel
private theorem clean29 : part29.all clean = true := by decide +kernel

theorem all_clean : table.all clean = true := by
  simp only [table,List.all_append,Bool.and_self,
    clean00, clean01, clean02, clean03, clean04, clean05,
    clean06, clean07, clean08, clean09, clean10, clean11,
    clean12, clean13, clean14, clean15, clean16, clean17,
    clean18, clean19, clean20, clean21, clean22, clean23,
    clean24, clean25, clean26, clean27, clean28, clean29]

theorem table_valid {x : Row} (h : x ∈ table) : valid9 x.mask = true :=
  clean_sound (List.all_eq_true.mp all_clean x h)

theorem r9_valid {r : ℕ} (h : r ∈ R9) :
    free9 r = true ∧ permN 9 r (fun i => i) = r := by
  rw [← table_masks] at h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have hv := table_valid hx
  rw [valid9,Bool.and_eq_true] at hv
  exact ⟨hv.1,eq_of_beq hv.2⟩

#print axioms ordered
#print axioms all_clean
#print axioms table_valid
#print axioms r9_valid
end
end E128.L38Top
