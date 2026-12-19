import L68TopBridge
import L46OddPop
import L38TopInflate

/- A reusable slot table for all seven-root lines with the same
   unlabelled eight-vertex prefix. Missing entries use the old hash.
   This changes the owner computation only, never the signed score. -/
namespace E128.L68Route
open E128.L30 E128.L33Top E128.L35 E128.L36Top E128.L46Odd
open E128.Eight (ext permN decodeP permOKN permOKN_inj hat hat_inj ext_perm)
open E128.Seven (cC bitsToNat_ofFn_testBit)
open E128.Six (bitsToNat bitsToNat_lt)
open E128.L38Top (lastCell rebuild_ext contribution)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

structure Page where
  mask : ℕ
  codes : ℕ

def slot (m : ℕ) := slot9 (inverse9.get (hash7 m))

def byte (c x : ℕ) := bitsToNat ((List.finRange 8).map fun i =>
    x.testBit (decodeP 8 c i).val)

theorem byte_lt (c x : ℕ) : byte c x < 2 ^ 8 := by
  have h := bitsToNat_lt ((List.finRange 8).map fun i => x.testBit (decodeP 8 c i).val)
  simpa only [byte,List.length_map,List.length_finRange] using h

theorem byte_bit (c x : ℕ) (i : Fin 8) :
    (byte c x).testBit i = x.testBit (decodeP 8 c i).val :=
  bitsToNat_ofFn_testBit (fun j => x.testBit (decodeP 8 c j).val) i

def digit (p : Page) (y : ℕ) := p.codes / 2^(11*y) % 2048

def valid (p : Page) := (List.range 256).all fun y =>
  if digit p y = 0 then true else decide (digit p y - 1 = slot (ext 8 p.mask y))

def fetch (p : Page) (y : ℕ) :=
  if digit p y = 0 then slot (ext 8 p.mask y) else digit p y - 1

def matchesLine (p : Page) (c k a : ℕ) :=
  decide (ext 7 k a < 2^cC 8) && permOKN 8 c &&
    decide (permN 8 (ext 7 k a) (decodeP 8 c) = p.mask)

attribute [local irreducible] hash7 slot9 inverse9 ext permN digit byte rebuild
  roots score7 line7

theorem fetch_eq {p : Page} (hp : valid p = true) {y : ℕ} (hy : y < 256) :
    fetch p y = slot (ext 8 p.mask y) := by
  unfold fetch
  split
  · rfl
  · rename_i h
    unfold valid at hp
    have hc := List.all_eq_true.mp hp y (List.mem_range.mpr hy)
    simp only [if_neg h,decide_eq_true_eq] at hc
    exact hc

theorem slot_perm (m : ℕ) (σ : P) : slot (permN 9 m σ) = slot m := by
  rw [slot,slot,hash7_eq,hash7_eq,fingerprint_perm]

theorem slot_line {p : Page} (hp : valid p = true) {c k a : ℕ}
    (hm : matchesLine p c k a = true) (b : ℕ) (e : Bool) :
    fetch p (byte c (lastCell b e)) = slot9 (owner (k,a,b,e)) := by
  simp only [matchesLine,Bool.and_eq_true,decide_eq_true_eq] at hm
  let σ : P := Equiv.ofBijective (hat (decodeP 8 c))
    (Finite.injective_iff_bijective.mp (hat_inj (permOKN_inj hm.1.2)))
  have he : ext 8 p.mask (byte c (lastCell b e)) =
      permN 9 (rebuild (k,a,b,e)) σ := by
    rw [← hm.2,rebuild_ext]
    exact ext_perm hm.1.1 (byte_lt c (lastCell b e)) (decodeP 8 c)
      (fun i => (byte_bit c (lastCell b e) i).symm)
  rw [fetch_eq hp (byte_lt _ _),he,slot_perm,slot,hash7_eq,owner]

def cellToken (B : ℤ) (d : Block7) (p : Page) (c : ℕ) (s : Sig) : Totals7 :=
  let v := contribution (score7 d) s
  (|v|,v * B^(fetch p (byte c (lastCell s.2.2.1 s.2.2.2))))

def routed (B : ℤ) (d : Block7) (p : Page) (c k a : ℕ) :=
  ((line7 k a).map (cellToken B d p c)).sum

theorem routed_eq (B : ℤ) (d : Block7) {p : Page} (hp : valid p = true)
    {c k a : ℕ} (hm : matchesLine p c k a = true) :
    routed B d p c k a = chunk7 B d k [a] := by
  simp only [routed,chunk7,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply congrArg List.sum
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨hk,ha,_⟩ := origin_line hs
  rcases s with ⟨u,v,b,e⟩
  change u = k at hk
  change v = a at ha
  subst u
  subst v
  simp only [cellToken,token7,slot_line hp hm]

#print axioms fetch_eq
#print axioms slot_line
#print axioms routed_eq
end
end E128.L68Route
