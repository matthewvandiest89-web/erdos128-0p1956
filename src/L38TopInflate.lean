import L36TopCover

/-! Shape of every canonical two-vertex extension. Only the 91 base
    masks require a normalization test. Both added columns are recovered
    by the two adjC_ext lemmas from EightSound. -/
namespace E128.L38Top
open E128.L29 E128.L33Top E128.L35 E128.L36Top E128.Seven
open E128.Eight (ext permN hat ext_perm ext_lt adjC_ext_lo adjC_ext_hi
  bitsToNat_finRange mem_I7 I7)
open E128.Six (bitsToNat)
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

def lastCell (b : ℕ) (e : Bool) := 2^7 * e.toNat + b

theorem last_lt {b : ℕ} (h : b < 128) (e : Bool) : lastCell b e < 2^8 := by
  cases e <;> simp [lastCell] <;> omega

theorem last_lo {b i : ℕ} (h : b < 128) (hi : i < 7) (e : Bool) :
    (lastCell b e).testBit i = b.testBit i := by
  unfold lastCell
  rw [Nat.testBit_two_pow_mul_add _ (show b < 2^7 from h),ite_eq_left hi]

theorem last_hi {b : ℕ} (h : b < 128) (e : Bool) :
    (lastCell b e).testBit 7 = e := by
  unfold lastCell
  rw [Nat.testBit_two_pow_mul_add _ (show b < 2^7 from h),ite_eq_right (by decide : ¬7 < 7)]
  cases e <;> decide

theorem rebuild_ext (k a b : ℕ) (e : Bool) :
    rebuild (k,a,b,e) = ext 8 (ext 7 k a) (lastCell b e) := by
  change k + 2^21 * a + 2^28 * (b + 128 * bitsToNat [e]) =
    k + 2^21 * a + 2^28 * (128 * e.toNat + b)
  rw [Nat.add_comm b]
  cases e <;> rfl

theorem hat_id (n : ℕ) : hat (fun i : Fin n => i) = (fun i => i) := by
  funext i
  unfold hat
  split
  · rfl
  · apply Fin.ext
    simp only [Fin.val_last]
    omega

theorem norm_ext {n m t : ℕ} (hm : m < 2^cC n) (ht : t < 2^n)
    (hn : permN n m (fun i => i) = m) :
    permN (n+1) (ext n m t) (fun i => i) = ext n m t := by
  have he := ext_perm (S := t) hm ht (fun i => i) (fun _ => rfl)
  rw [hn,hat_id] at he
  exact he.symm

def shape (k : ℕ) : Bool := decide (k < 2^cC 7) && (permN 7 k (fun i => i) == k)
theorem all_shapes : roots.all shape = true := by decide +kernel

attribute [local irreducible] roots permN ext lastCell cellM adjC

theorem norm_rebuild {k a b : ℕ} (hk : k ∈ roots) (ha : a < 128) (hb : b < 128)
    (e : Bool) :
    permN 9 (rebuild (k,a,b,e)) (fun i => i) = rebuild (k,a,b,e) := by
  have h := List.all_eq_true.mp all_shapes k hk
  rw [shape,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [rebuild_ext]
  have ha' : a < 2^7 := ha
  exact norm_ext (ext_lt h.1 ha') (last_lt hb e) (norm_ext h.1 ha' h.2)

theorem cell_of_bits {a m t : ℕ} (ha : a < 128)
    (h : ∀ i : Fin 7, adjC m i.val t = a.testBit i.val) : cellM 7 t m = a := by
  unfold cellM
  have he : (fun i : Fin 7 => adjC m i.val t) = (fun i : Fin 7 => a.testBit i.val) :=
    funext h
  rw [he]
  exact bitsToNat_finRange (show a < 2^7 from ha)

theorem raw_rebuild {k a b : ℕ} (hk : k < 2^cC 7) (ha : a < 128) (hb : b < 128)
    (e : Bool) : raw (rebuild (k,a,b,e)) = (k,a,b,e) := by
  rw [rebuild_ext,raw]
  have h8 : ext 7 k a < 2^cC 8 := ext_lt hk ha
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · unfold ext
    change (k + 2097152 * a + 268435456 * lastCell b e) % 2097152 = k
    change k < 2097152 at hk
    omega
  · refine cell_of_bits ha fun i => ?_
    rw [adjC_ext_lo h8 (by omega) (by decide),adjC_ext_hi hk i.isLt]
  · refine cell_of_bits hb fun i => ?_
    rw [adjC_ext_hi h8 (by omega),last_lo hb i.isLt]
  · exact (adjC_ext_hi h8 (by decide : 7 < 8)).trans (last_hi hb e)

#print axioms norm_rebuild
#print axioms raw_rebuild
end
end E128.L38Top
