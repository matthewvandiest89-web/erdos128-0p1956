import L38BaseOuter

/- Compute a signed code in consecutive chunks. The start of the
   next block is forced by the length of the previous one. -/
namespace E128.L100Five
open E128.L38Outer (code)
noncomputable section
set_option maxHeartbeats 450000

variable (B : ℤ) (v : ℕ → ℤ)

def window : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, i => v i + B * window n (i+1)

theorem window_code (n i : ℕ) :
    window B v n i = E128.L38Outer.code B n (fun j => v (i+j)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h : (fun j => v (i+1+j)) = (fun j => v (i+(j+1))) := by
      funext j
      rw [show i+1+j = i+(j+1) by omega]
    rw [window,E128.L38Outer.code,ih,h,Nat.add_zero]

theorem window_split (n m i : ℕ) :
    window B v (n+m) i =
      window B v n i + B^n * window B v m (i+n) := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    simp only [Nat.succ_add,window]
    rw [ih,pow_succ]
    rw [show i+1+n = i+n.succ by omega]
    ring

def chain : List ℤ → ℤ → ℤ
  | [], t => t
  | w::ws, t => w + B^64 * chain ws t

def verified : List ℤ → ℤ → ℕ → Prop
  | [], t, i => window B v 41 i = t
  | w::ws, t, i => window B v 64 i = w ∧ verified ws t (i+64)

theorem chain_eq (ws : List ℤ) (t : ℤ) (i : ℕ) (h : verified B v ws t i) :
    window B v (ws.length * 64 + 41) i = chain B ws t := by
  induction ws generalizing i with
  | nil => exact h
  | cons w ws ih =>
    rw [verified] at h
    rw [List.length_cons,show (ws.length+1)*64+41 = 64+(ws.length*64+41) by omega,
      window_split B v 64, h.1, ih (i+64) h.2,chain]

theorem code_chain (ws : List ℤ) (t : ℤ) (h : verified B v ws t 0) :
    E128.L38Outer.code B (ws.length*64+41) v = chain B ws t := by
  have he := chain_eq B v ws t 0 h
  rw [window_code] at he
  simpa only [Nat.zero_add] using he

#print axioms window_code
#print axioms window_split
#print axioms code_chain
end
end E128.L100Five
