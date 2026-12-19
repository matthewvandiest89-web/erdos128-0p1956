import L81Chart

/- One unsigned, centred word provides the signed digits. The code check
   is a single integer identity, without evaluating code on 1897 inputs. -/
namespace E128.L81Chart
open E128.L30 E128.L36Top E128.L38Final E128.L46Odd
open E128.L78Top (base104 half104)
open E128.L38Outer (code_add)
noncomputable section
set_option maxHeartbeats 650000

def radix : ℕ := 2^104
def rawDigit (z i : ℕ) : ℤ := ((z / radix^i % radix : ℕ) : ℤ)
def read104 (z i : ℕ) := rawDigit z i - half104

theorem positive : 0 < radix := by decide +kernel
theorem cast_radix : (radix : ℤ) = base104 := by decide +kernel

theorem read_bound (z i : ℕ) :
    0 ≤ read104 z i + half104 ∧ read104 z i + half104 < base104 := by
  rw [read104,sub_add_cancel,rawDigit,← cast_radix]
  exact ⟨Int.ofNat_nonneg _,by exact_mod_cast Nat.mod_lt (z / radix^i) positive⟩

theorem reconstruct (n z : ℕ) (hz : z < radix^n) :
    E128.L38Outer.code base104 n (rawDigit z) = (z : ℤ) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero] at hz
    have h : z = 0 := by omega
    rw [h,E128.L38Outer.code,Nat.cast_zero]
  | succ n ih =>
    have h : z / radix < radix^n :=
      (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [← pow_succ])
    have hs : (fun i => rawDigit z (i+1)) = rawDigit (z / radix) := by
      funext i
      rw [rawDigit,rawDigit,pow_succ',Nat.div_div_eq_div_mul]
    have h0 : rawDigit z 0 = ((z % radix : ℕ) : ℤ) := by simp [rawDigit]
    rw [E128.L38Outer.code,h0,hs,ih _ h,← cast_radix]
    exact_mod_cast Nat.mod_add_div z radix

private theorem offset (B H : ℤ) (n : ℕ) :
    (B-1) * E128.L38Outer.code B n (fun _ => H) = (B^n-1)*H := by
  induction n with
  | zero => simp [E128.L38Outer.code]
  | succ n ih =>
    rw [E128.L38Outer.code,pow_succ,mul_add,mul_left_comm (B-1) B,ih]
    ring

theorem shifted {n z : ℕ} (hz : z < radix^n) {u : ℤ}
    (hu : (base104-1)*((z : ℤ)-u) = (base104^n-1)*half104) :
    u = E128.L38Outer.code base104 n (read104 z) := by
  have hc := code_add base104 n (read104 z) (fun _ => half104)
  have he : (fun i => read104 z i + half104) = rawDigit z := by
    funext i
    exact sub_add_cancel _ _
  rw [he,reconstruct n z hz] at hc
  have h : (z : ℤ)-u = E128.L38Outer.code base104 n (fun _ => half104) :=
    mul_left_cancel₀ (by decide +kernel : base104-1 ≠ 0)
      (hu.trans (offset base104 half104 n).symm)
  exact add_right_cancel ((sub_eq_iff_eq_add'.mp h).symm.trans hc)

def limit104 : ℤ := 2^96
private theorem bound_sum (t : ℕ → Totals7) (ks : List ℕ)
    (h : ∀ k ∈ ks, (t k).1 ≤ limit104) :
    (ks.map t).sum.1 ≤ (ks.length : ℤ) * limit104 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk := h k (List.mem_cons_self)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem k hj))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm ((ks.length : ℤ) * limit104)]
    exact add_le_add hk ht

theorem ht_of_word (t : ℕ → Totals7) (z : ℕ)
    (hg : ∀ k ∈ roots, Goal k (t k) ∧ (t k).1 ≤ limit104)
    (hz : z < radix^1897)
    (hu : (base104-1)*((z : ℤ)-(roots.map t).sum.2) = (base104^1897-1)*half104)
    (pass : ∀ x ∈ table, x.a ≠ 0 →
      x.a * mass x.mask * (E128.L78Top.scale : ℤ) ≤ 50000000 * read104 z (slot9 x.mask)) :
    ∀ x ∈ table, x.a ≠ 0 → (x.a : ℚ) * mass x.mask ≤ 50000000 * sevenSum x.mask := by
  have hs := bound_sum t roots (fun k hk => (hg k hk).2)
  exact ht_of_goals t (read104 z) (fun k hk => (hg k hk).1)
    (hs.trans_lt (by decide +kernel)) (fun i _ => read_bound z i) (shifted hz hu) pass

#print axioms reconstruct
#print axioms shifted
#print axioms ht_of_word
end
end E128.L81Chart
