import L33Five

/-! Natural-number interface to the sparse incidences of incidence.cpp.
    family 5 uses five-bit cells, a single test-edge bit and 20-bit slots.
    The code never drops a multiplicity, even when the cells coincide. -/
namespace E128.L33Five
open E128.L30 E128.L29 E128.Seven Finset
open E128.Eight (permN)
noncomputable section
set_option maxHeartbeats 600000

def pairCode (p : Pair) : ℕ := p.1 + 32*p.2.1 + (if p.2.2 then 1024 else 0)
def readPair (n : ℕ) : Pair := (n % 32, (n / 32) % 32, decide (1024 ≤ n))

theorem pair_decode {p : Pair} (hu : p.1 < 32) (hv : p.2.1 < 32) :
    pairCode p < 2048 ∧ readPair (pairCode p) = p := by
  rcases p with ⟨u,v,e⟩
  change u < 32 at hu
  change v < 32 at hv
  cases e <;> simp [readPair,pairCode] <;> omega

theorem cell_lt (m a : ℕ) : cellM 5 a m < 32 := by
  unfold cellM
  have h := E128.Six.bitsToNat_lt
    ((List.finRange 5).map fun i => adjC m i.val a)
  rw [List.length_map,List.length_finRange] at h
  exact h

theorem pair_dec (m a b : ℕ) :
    pairCode (sortPair (testPair m a b)) < 2048 ∧
    readPair (pairCode (sortPair (testPair m a b))) = sortPair (testPair m a b) := by
  have ha := cell_lt m a
  have hb := cell_lt m b
  refine pair_decode ?_ ?_
  · exact lt_of_le_of_lt (min_le_left _ _) ha
  · exact max_lt ha hb

def pack (s : Sig) : ℕ := 1099511627776*s.1 + 1048576*pairCode s.2.1 + pairCode s.2.2
def unpack (n : ℕ) : Sig :=
  (n / 1099511627776,readPair ((n / 1048576) % 1048576),readPair (n % 1048576))

theorem pack_decode (k a b : ℕ) (ha : a < 2048) (hb : b < 2048) :
    unpack (1099511627776*k + 1048576*a + b) = (k,readPair a,readPair b) := by
  unfold unpack
  have h1 : (1099511627776*k + 1048576*a + b) / 1099511627776 = k := by omega
  have h2 : (1099511627776*k + 1048576*a + b) / 1048576 % 1048576 = a := by omega
  have h3 : (1099511627776*k + 1048576*a + b) % 1048576 = b := by omega
  rw [h1,h2,h3]

theorem key_decode (m : ℕ) : unpack (pack (key m)) = key m := by
  obtain ⟨ha,ea⟩ := pair_dec m 5 6
  obtain ⟨hb,eb⟩ := pair_dec m 7 8
  change unpack (1099511627776*(m % 2 ^ cC 5) +
    1048576*pairCode (sortPair (testPair m 5 6)) +
    pairCode (sortPair (testPair m 7 8))) = _
  rw [pack_decode _ _ _ ha hb,ea,eb] <;> rfl

theorem key_lt (m : ℕ) : pack (key m) < 1125899906842624 := by
  have ha := (pair_dec m 5 6).1
  have hb := (pair_dec m 7 8).1
  have hk : m % 2 ^ cC 5 < 1024 := Nat.mod_lt _ (show 0 < 2 ^ cC 5 by decide)
  change 1099511627776*(m % 2 ^ cC 5) +
    1048576*pairCode (sortPair (testPair m 5 6)) +
    pairCode (sortPair (testPair m 7 8)) < _
  omega

def keyNat (m : ℕ) := pack (key m)
def lookup (k : ℕ) : ℚ := val (unpack k)

theorem lookup_key (m : ℕ) : lookup (keyNat m) = val (key m) := by
  unfold lookup keyNat
  rw [key_decode]

theorem fiveNat_iff (x : Row) : FiveBound x ↔
    (x.c : ℚ) ≤ scale * ∑ σ : P with σ 5 < σ 6 ∧ σ 7 < σ 8,
        lookup (keyNat (permN 9 x.mask σ)) := by
  simp only [lookup_key,five_iff]

#print axioms key_decode
#print axioms key_lt
#print axioms fiveNat_iff
end
end E128.L33Five
