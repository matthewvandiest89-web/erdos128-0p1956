import L54FiveBridge

/- The first five root labels and the two ordered test pairs do not
   see the four missing edges. Prove this once for every bounded key,
   so that group witnesses need no loop over sixteen completions. -/
namespace E128.L54Five
open E128.L29 E128.L30 E128.L28 E128.Eight E128.Seven E128.L33Five E128.L38Five
open E128.Six (bitsToNat)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 100000

def Bounded (s : Sig) :=
  s.1 < 1024 ∧ s.2.1.1 < 32 ∧ s.2.1.2.1 < 32 ∧ s.2.2.1 < 32 ∧ s.2.2.2.1 < 32

def extract (m : ℕ) : Sig :=
  (m%1024,(m/1024%32,m/32768%32,decide (m/1048576%2 = 1)),
    (m/2097152%32,m/268435456%32,decide (m/34359738368%2 = 1)))

theorem cell_slice (m j : ℕ) (hj : 5 ≤ j) :
    cellM 5 j m = m / 2^cC j % 2^5 := by
  let t := m / 2^cC j % 2^5
  have he := bitsToNat_finRange (show t < 2^5 from Nat.mod_lt _ (by decide))
  change bitsToNat ((List.finRange 5).map fun i => adjC m i.val j) = t
  refine Eq.trans ?_ he
  refine congrArg bitsToNat (List.map_congr_left fun i _ => ?_)
  have h : i.val < j := lt_of_lt_of_le i.isLt hj
  unfold t
  rw [adjC,if_pos h,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,
    Nat.testBit_div_two_pow] <;> simp only [Nat.add_comm (cC j) i.val]

theorem raw_eq (m : ℕ) : raw m = extract m := by
  unfold raw testPair
  rw [cell_slice m 5 (by decide),cell_slice m 6 (by decide),
    cell_slice m 7 (by decide),cell_slice m 8 (by decide)]
  change (m%1024,(m/1024%32,m/32768%32,m.testBit 20),
    (m/2097152%32,m/268435456%32,m.testBit 35)) = _
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq] <;> rfl

private theorem one (b : Bool) : bitsToNat [b] = b.toNat := by cases b <;> rfl
private theorem tiny (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
private theorem bit_eq {n : ℕ} {b : Bool} (h : n = b.toNat) :
    decide (n = 1) = b := by rw [h]; cases b <;> rfl

theorem raw_back {s : Sig} (hs : Bounded s) (b : Missing) : raw (rebuild s b) = s := by
  obtain ⟨k,⟨a,c,e⟩,⟨d,f,g⟩⟩ := s
  change k < 1024 ∧ a < 32 ∧ c < 32 ∧ d < 32 ∧ f < 32 at hs
  have h1 := tiny b.1
  have h2 := tiny b.2.1
  have h3 := tiny b.2.2.1
  have h4 := tiny b.2.2.2
  have he := tiny e
  have hg := tiny g
  rw [raw_eq]
  simp only [extract,rebuild,one,Prod.mk.injEq]
  exact ⟨by omega,⟨by omega,by omega,bit_eq (by omega)⟩,
    by omega,by omega,bit_eq (by omega)⟩

private theorem id5_all : (List.range 1024).all (fun k =>
    decide (permN 5 k (fun i => i) = k)) = true := by decide +kernel
private theorem id5 (k : ℕ) (hk : k < 1024) : permN 5 k (fun i => i) = k :=
  of_decide_eq_true (List.all_eq_true.mp id5_all k (List.mem_range.mpr hk))

def exchange (s : Sig) : Sig := (s.1,s.2.2,s.2.1)
def swap9 : P := Equiv.swap 5 7 * Equiv.swap 6 8

theorem exchange_moves {s : Sig} (hs : Bounded s) : Moves s (exchange s) swap9 := by
  intro b
  let m := rebuild s b
  have h : fixes swap9 := by unfold fixes; decide
  have hr : permN 9 m swap9 % 2^cC 5 = m % 2^cC 5 := by
    rw [permN_mod (by decide : 5 ≤ 9) m swap9 (fun i => i) h]
    change permN 5 (m % 2^cC 5) (fun i => i) = _
    have ht : m % 2^cC 5 < 1024 := Nat.mod_lt _ (by decide)
    exact id5 _ ht
  change raw (permN 9 m swap9) = exchange s
  have h56 : testPair (permN 9 m swap9) 5 6 = testPair m 7 8 :=
    test_perm m swap9 h 5 6 (by decide) (by decide) (by decide)
  have h78 : testPair (permN 9 m swap9) 7 8 = testPair m 5 6 :=
    test_perm m swap9 h 7 8 (by decide) (by decide) (by decide)
  rw [raw,hr,h56,h78]
  change exchange (raw m) = exchange s
  exact congrArg exchange (raw_back hs b)

theorem exchange_related {s : Sig} (hs : Bounded s) : Related s (exchange s) := by
  have hb : Bounded (exchange s) :=
    ⟨hs.1,hs.2.2.2.1,hs.2.2.2.2,hs.2.1,hs.2.2.1⟩
  have hi : swap9⁻¹ = swap9 := by
    apply Equiv.ext
    intro x
    fin_cases x <;> rfl
  refine ⟨?_,swap9,exchange_moves hs,?_⟩
  · simp only [weight,exchange,mul_comm]
  · rw [hi]
    exact exchange_moves hb

#print axioms raw_back
#print axioms exchange_related
end
end E128.L54Five
