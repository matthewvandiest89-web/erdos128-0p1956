import L46OddTotals

/- Five shifted copies of a 9-bit word fit in 45 bits. Selecting
   positions 0, 5, ..., 40 includes each source bit exactly once.
   Reduction modulo 31 counts the selected bits. -/
namespace E128.L46Odd
open E128.L29 E128.L30 E128.L33Top E128.L36Top E128.L35
open E128.Six (bitsToNat bitsToNat_lt)
open E128.Seven (adjC bitsToNat_ofFn_testBit)
open E128.L38Top (contribution)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 100000

def pop (x : ℕ) := ((x * 68853957121) &&& 1134979744801) % 31
def checkPop (x : ℕ) := decide (pop x = sum9 fun t => (x.testBit t.val).toNat)
theorem pop_checked : (List.range 512).all checkPop = true := by decide +kernel
theorem pop_eq {x : ℕ} (h : x < 512) : pop x = sum9 fun t => (x.testBit t.val).toNat :=
  of_decide_eq_true (List.all_eq_true.mp pop_checked x (List.mem_range.mpr h))

def neighbours (m : ℕ) (i : Fin 9) :=
  bitsToNat ((List.finRange 9).map fun t => adjC m i t)
theorem neighbours_lt (m : ℕ) (i : Fin 9) : neighbours m i < 512 := by
  have ht := bitsToNat_lt ((List.finRange 9).map fun t : Fin 9 => adjC m i t)
  change neighbours m i < 2 ^ 9 at ht
  exact ht
theorem bit_neighbour (m : ℕ) (i t : Fin 9) :
    (neighbours m i).testBit t.val = adjC m i t :=
  bitsToNat_ofFn_testBit (fun u : Fin 9 => adjC m i u) t

theorem pop_degree (m : ℕ) (j : Fin 9) :
    pop (neighbours m j) = sum9 fun t => bit m j t := by
  rw [pop_eq (neighbours_lt _ _)]
  simp only [bit_neighbour,bit]

theorem pop_common (m : ℕ) (i j : Fin 9) :
    pop (neighbours m i &&& neighbours m j) = sum9 fun t => bit m i t * bit m j t := by
  have ht : (neighbours m i &&& neighbours m j) < 512 :=
    lt_of_le_of_lt (by apply Nat.and_le_left) (neighbours_lt m i)
  rw [pop_eq ht]
  apply congrArg sum9
  funext t
  rw [Nat.testBit_and,bit_neighbour,bit_neighbour]
  unfold bit
  cases adjC m i t <;> cases adjC m j t <;> rfl

def vertex7 (m : ℕ) (i : Fin 9) := sum9 fun j =>
  (81 * bit m i j + pop (neighbours m j) +
    9 * pop (neighbours m i &&& neighbours m j)) ^ 2
def hash7 (m : ℕ) := sum9 fun i => (vertex7 m i)^2
def fastSlot (s : Sig) := slot9 (inverse9.get (hash7 (rebuild s)))

attribute [local irreducible] owner slot9 inverse9 neighbours pop rebuild
theorem hash7_eq (m : ℕ) : hash7 m = fingerprint m := by
  simp only [hash7,vertex7,pop_degree,pop_common,fingerprint,vertex]

theorem fastSlot_eq (s : Sig) : fastSlot s = slot9 (owner s) := by
  rw [fastSlot,hash7_eq,owner]

def put7 (B : ℤ) (d : Block7) (s : Sig) : Totals7 :=
  let v := contribution (score7 d) s
  (|v|,v * B^(fastSlot s))
def quick7 (B : ℤ) (d : Block7) (k : ℕ) (xs : List ℕ) :=
  ((xs.flatMap (line7 k)).map (put7 B d)).sum

theorem quick7_eq (B : ℤ) (d : Block7) (k : ℕ) (xs : List ℕ) :
    quick7 B d k xs = chunk7 B d k xs := by
  unfold quick7 chunk7
  apply congrArg List.sum
  refine List.map_congr_left fun s _ => ?_
  simp only [put7,token7,fastSlot_eq]

#print axioms pop_checked
#print axioms hash7_eq
#print axioms quick7_eq
end
end E128.L46Odd
