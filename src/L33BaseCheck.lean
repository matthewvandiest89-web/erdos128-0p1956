import L33BaseIso
namespace E128.L30
open E128.L29 E128.L28 E128.Eight E128.Seven Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
attribute [local irreducible] sq220b E128.L27.rows220b E128.L27.blk220b E128.L27.prods
  cutRows rowAt base total8 BaseBound

inductive Values8 where
  | leaf
  | node (l : Values8) (m : ℕ) (b : ℤ) (r : Values8)

def Values8.read : Values8 → ℕ → ℤ
  | .leaf, _ => 0
  | .node l m b r, n => cond (Nat.beq m n) b
      (cond (Nat.blt n m) (l.read n) (r.read n))

structure Deletions where
  r : ℕ
  b : ℤ
  packed : ℕ

def mask8 (c z : ℕ) := c / 2^(76*z) % 2^28
def code8 (c z : ℕ) := c / 2^(76*z+28) % 2^48

def add8 : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => add8 n f + f n

theorem add8_cast (n : ℕ) (f : ℕ → ℤ) :
    (add8 n f : ℚ) = ∑ z : Fin n, (f z : ℚ) := by
  induction n with
  | zero => simp [add8]
  | succ n ih =>
    rw [add8,Int.cast_add,ih,Fin.sum_univ_castSucc]
    rfl

def deletionsOK (v : Values8) (w : Deletions) : Bool :=
  (scan8 9 fun z => T8.mem (mask8 w.packed z) &&
    iso8 w.r z (mask8 w.packed z) (code8 w.packed z)) &&
  decide (1000000*w.b ≤ add8 9 (fun z => v.read (mask8 w.packed z)))

theorem deletions_sound {v : Values8}
    (hv : ∀ m ∈ T8.toList, (v.read m : ℚ) ≤ 1000000 * scale * total8 m)
    (w : Deletions) (h : deletionsOK v w = true) :
    (w.b : ℚ) ≤ scale * ∑ z : Fin 9, total8 (delete8 w.r z) := by
  rw [deletionsOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hk : 1000000*(w.b : ℚ) ≤ (add8 9 (fun z => v.read (mask8 w.packed z)) : ℚ) := by
    exact_mod_cast h.2
  rw [add8_cast] at hk
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 1000000 by norm_num)
  rw [← mul_assoc,mul_sum]
  apply hk.trans
  refine sum_le_sum fun z _ => ?_
  have hz := scan8_sound h.1 z z.isLt
  simp only [Bool.and_eq_true] at hz
  rw [iso8_sound (z:=z) hz.2]
  exact hv _ (BT.mem_sound _ _ hz.1)

theorem base_of_deletions {v : Values8}
    (hv : ∀ m ∈ T8.toList, (v.read m : ℚ) ≤ 1000000 * scale * total8 m)
    (xs : List Row) (ws : List Deletions)
    (hm : ws.map (fun w => (w.r,w.b)) = xs.map (fun x => (x.mask,x.b)))
    (hs : ws.all (deletionsOK v) = true) :
    ∀ x ∈ xs, BaseBound x := by
  intro x hx
  have he : (x.mask,x.b) ∈ ws.map (fun w => (w.r,w.b)) := by
    rw [hm];exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp he
  have q := deletions_sound hv w (List.all_eq_true.mp hs w hw)
  have heq := Prod.mk.inj eq
  rw [heq.1,heq.2] at q
  exact (base_iff x).mpr q

#print axioms base_of_deletions
end
end E128.L30
