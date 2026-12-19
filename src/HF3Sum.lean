import HF3Score
import HF3Route

/- HF3, part 3: from checked groups to `contribution bank k`.

   * a checked row (pair b, front f, reverse r, sixteen certificates) is an
     `E128.L106Five.Agrees` for the mark `toMark row`;
   * `E128.L110Five.indexed_batch` turns the marks of one layer into `leaderValue`;
   * the leaders are exactly the heads of the layers of an `Indexed k 0` book;
   * the total is NOT evaluated as one integer of 760,000 bits per step (the kernel keeps
     every intermediate result of a `decide`): it is split into thirty windows of 64 slots,
     `base ^ i = sum_j 2^(25600 j) * window_j i`, and the evaluation is linear in the window.

   NOT YET COMPILED. -/
namespace E128.HF3
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

abbrev Mk := E128.L106Five.Mark
abbrev Ly := E128.L110Five.Layer
/-- test pair b, front, reverse, certificates of the 16 completions -/
abbrev Row := Pr × ℤ × ℤ × List Cert

def dec (n : ℕ) : Pr := (n % 32, n / 32 % 32, decide (1024 ≤ n))
def blk (a : ℕ) (ps : List ℕ) : Ly := ⟨dec a, ps.map dec⟩

def toMark (x : Row) : Mk := ⟨x.1, x.2.1, x.2.2.1, outs x.2.2.2⟩

def rowOK (c : Ctx) (tab : List (List Cell)) (a : Pr) (ps : List Pr) (x : Row) : Bool :=
  scoreOK c.k tab a ps x.1 x.2.1 x.2.2.1 && routeOK (c.k, a, x.1) x.2.2.2

theorem agrees_all {c : Ctx} {v : E128.L68Five.Matrices} {tab : List (List Cell)}
    (hv : v c.k = E128.L56Five.Z.entry c.u c.bs c.rs)
    (hD : ∀ p, (E128.L106Five.D c.k).choose p = E128.L55Five.chain c.m0 c.m1 (c.st p))
    (hT : TabOK c tab) {a : Pr} {ps : List Pr} {xs : List Row}
    (h : xs.all (rowOK c tab a ps) = true) :
    ∀ m ∈ xs.map toMark, E128.L106Five.Agrees v c.k a ps m := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hx' := List.all_eq_true.mp h x hx
  rw [rowOK, Bool.and_eq_true] at hx'
  obtain ⟨hf, hb⟩ := score_of hv hD hT hx'.1
  exact ⟨hf, hb, goes_of hx'.2⟩

/-! Evaluation that is linear in the "power" function. -/

def pw (i : ℕ) : ℤ := E128.L68Five.Digits.base ^ i

def inner (φ : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | i :: s => φ i + inner φ s

def coef (k : ℕ) (a : Pr) (n : ℕ) (m : Mk) : ℤ :=
  (E128.L38Five.weight (k, a, m.b) : ℤ) *
    (524288 * (m.f + m.r) +
      ((if (E128.L106Five.D k).rank a < (E128.L106Five.D k).rank m.b then 2 * n else n : ℕ) : ℤ) *
        E128.L38Five.fee k)

def mid (φ : ℕ → ℤ) (g : Mk → ℤ) : List Mk → ℤ
  | [] => 0
  | m :: ms => g m * inner φ m.slots + mid φ g ms

/-- per layer: leader, number of positions per group, marks -/
abbrev Blk := Pr × ℕ × List Mk

def outer (φ : ℕ → ℤ) (k : ℕ) : List Blk → ℤ
  | [] => 0
  | x :: xs => mid φ (coef k x.1 x.2.1) x.2.2 + outer φ k xs

theorem slot_inner : ∀ s : List ℕ, E128.L106Five.slotSum s = inner pw s
  | [] => rfl
  | i :: s => by
    have ih := slot_inner s
    show E128.L68Five.Digits.base ^ i + E128.L106Five.slotSum s = pw i + inner pw s
    rw [ih] <;> rfl

theorem cash_eq (k : ℕ) (a : Pr) (n : ℕ) (m : Mk) :
    E128.L106Five.cash k a n m = coef k a n m * inner pw m.slots := by
  simp only [E128.L106Five.cash, coef, slot_inner]

theorem cash_sum (k : ℕ) (a : Pr) (n : ℕ) : ∀ ts : List Mk,
    (ts.map (E128.L106Five.cash k a n)).sum = mid pw (coef k a n) ts
  | [] => rfl
  | m :: ts => by
    have ih := cash_sum k a n ts
    show E128.L106Five.cash k a n m + (ts.map (E128.L106Five.cash k a n)).sum =
      coef k a n m * inner pw m.slots + mid pw (coef k a n) ts
    rw [ih, cash_eq]

theorem layer_val {k i : ℕ} {x : Ly} {xs : List Ly} {v : E128.L68Five.Matrices}
    (hk : k ∈ E128.L55Five.labels) (h : E128.L110Five.Indexed k i (x :: xs)) {ts : List Mk}
    (hb : ts.map E128.L106Five.Mark.b = E128.L110Five.rows (x :: xs))
    (hc : ∀ m ∈ ts, E128.L106Five.Agrees v k x.a x.ps m) :
    E128.L100Five.leaderValue v k x.a = mid pw (coef k x.a x.ps.length) ts :=
  (E128.L110Five.indexed_batch hk h hb hc).trans (cash_sum k x.a x.ps.length ts)

theorem step {f : Pr → ℤ} {x : Ly} {xs : List Ly} {k : ℕ} {ms : List Mk} {d : List Blk}
    (h : f x.a = mid pw (coef k x.a x.ps.length) ms)
    (ht : ((xs.map E128.L110Five.Layer.a).map f).sum = outer pw k d) :
    (((x :: xs).map E128.L110Five.Layer.a).map f).sum =
      outer pw k ((x.a, x.ps.length, ms) :: d) := by
  show f x.a + ((xs.map E128.L110Five.Layer.a).map f).sum =
    mid pw (coef k x.a x.ps.length) ms + outer pw k d
  rw [h, ht]

theorem step_nil (f : Pr → ℤ) (k : ℕ) :
    ((([] : List Ly).map E128.L110Five.Layer.a).map f).sum = outer pw k [] := rfl

/-! Leaders = heads of the layers. -/

theorem sorted_lead {k : ℕ} : ∀ (xs : List Ly) (i : ℕ),
    E128.L110Five.sortedAt k i xs = true → ∀ p ∈ E128.L110Five.rows xs,
      E128.L55Five.lead (E128.L106Five.D k) p ∈ xs.map E128.L110Five.Layer.a
  | [], _, _, p, hp => by
    have hp' : p ∈ ([] : List Pr) := hp
    exact absurd hp' List.not_mem_nil
  | x :: xs, i, hs, p, hp => by
    have hs' : ((decide (x.a ∈ x.ps) && x.ps.all (fun p =>
        decide ((E128.L106Five.D k).rank p = i ∧ E128.L55Five.lead (E128.L106Five.D k) p = x.a))) &&
        E128.L110Five.sortedAt k (i+1) xs) = true := hs
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs'
    have hp' : p ∈ x.ps ++ E128.L110Five.rows xs := hp
    rcases List.mem_append.mp hp' with h | h
    · have e := of_decide_eq_true (List.all_eq_true.mp hs'.1.2 p h)
      rw [e.2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sorted_lead xs (i+1) hs'.2 p h)

theorem sorted_head {k : ℕ} : ∀ (xs : List Ly) (i : ℕ),
    E128.L110Five.sortedAt k i xs = true → ∀ a ∈ xs.map E128.L110Five.Layer.a,
      a ∈ E128.L110Five.rows xs ∧ E128.L55Five.lead (E128.L106Five.D k) a = a
  | [], _, _, a, ha => by
    have ha' : a ∈ ([] : List Pr) := ha
    exact absurd ha' List.not_mem_nil
  | x :: xs, i, hs, a, ha => by
    have hs' : ((decide (x.a ∈ x.ps) && x.ps.all (fun p =>
        decide ((E128.L106Five.D k).rank p = i ∧ E128.L55Five.lead (E128.L106Five.D k) p = x.a))) &&
        E128.L110Five.sortedAt k (i+1) xs) = true := hs
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs'
    have ha' : a ∈ x.a :: xs.map E128.L110Five.Layer.a := ha
    rcases List.mem_cons.mp ha' with h | h
    · subst h
      have hm : x.a ∈ x.ps := of_decide_eq_true hs'.1.1
      have e := of_decide_eq_true (List.all_eq_true.mp hs'.1.2 x.a hm)
      refine ⟨?_, e.2⟩
      show x.a ∈ x.ps ++ E128.L110Five.rows xs
      exact List.mem_append.mpr (Or.inl hm)
    · obtain ⟨h1, h2⟩ := sorted_head xs (i+1) hs'.2 a h
      refine ⟨?_, h2⟩
      show a ∈ x.ps ++ E128.L110Five.rows xs
      exact List.mem_append.mpr (Or.inr h1)

theorem leaders_eq {k : ℕ} {xs : List Ly} (h : E128.L110Five.Indexed k 0 xs) :
    E128.L55Five.leaders k (E128.L55Five.World.data k) =
      (xs.map E128.L110Five.Layer.a).toFinset := by
  ext a
  rw [List.mem_toFinset]
  unfold E128.L55Five.leaders
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact sorted_lead xs 0 h.sorted p
      ((h.exactRows p).mpr ⟨List.mem_toFinset.mp hp, Nat.zero_le _⟩)
  · intro ha
    obtain ⟨h1, h2⟩ := sorted_head xs 0 h.sorted a ha
    exact ⟨a, List.mem_toFinset.mpr ((h.exactRows a).mp h1).1, h2⟩

theorem key_total {k : ℕ} {xs : List Ly} {v : E128.L68Five.Matrices} {d : List Blk}
    (h : E128.L110Five.Indexed k 0 xs)
    (hn : (xs.map E128.L110Five.Layer.a).Nodup)
    (hs : ((xs.map E128.L110Five.Layer.a).map (E128.L100Five.leaderValue v k)).sum =
      outer pw k d) :
    E128.L100Five.contribution v k = outer pw k d := by
  rw [E128.L100Five.by_leader, leaders_eq h, List.sum_toFinset _ hn]
  exact hs

/-! Linearity. -/

theorem inner_add (f g : ℕ → ℤ) : ∀ s : List ℕ,
    inner (fun i => f i + g i) s = inner f s + inner g s
  | [] => (add_zero (0 : ℤ)).symm
  | i :: s => by
    have ih := inner_add f g s
    show f i + g i + inner (fun i => f i + g i) s = (f i + inner f s) + (g i + inner g s)
    rw [ih]
    ring

theorem inner_mul (c : ℤ) (f : ℕ → ℤ) : ∀ s : List ℕ,
    inner (fun i => c * f i) s = c * inner f s
  | [] => (mul_zero c).symm
  | i :: s => by
    have ih := inner_mul c f s
    show c * f i + inner (fun i => c * f i) s = c * (f i + inner f s)
    rw [ih]
    ring

theorem mid_add (f g : ℕ → ℤ) (w : Mk → ℤ) : ∀ ms : List Mk,
    mid (fun i => f i + g i) w ms = mid f w ms + mid g w ms
  | [] => (add_zero (0 : ℤ)).symm
  | m :: ms => by
    have ih := mid_add f g w ms
    show w m * inner (fun i => f i + g i) m.slots + mid (fun i => f i + g i) w ms =
      (w m * inner f m.slots + mid f w ms) + (w m * inner g m.slots + mid g w ms)
    rw [ih, inner_add f g m.slots]
    ring

theorem mid_mul (c : ℤ) (f : ℕ → ℤ) (w : Mk → ℤ) : ∀ ms : List Mk,
    mid (fun i => c * f i) w ms = c * mid f w ms
  | [] => (mul_zero c).symm
  | m :: ms => by
    have ih := mid_mul c f w ms
    show w m * inner (fun i => c * f i) m.slots + mid (fun i => c * f i) w ms =
      c * (w m * inner f m.slots + mid f w ms)
    rw [ih, inner_mul c f m.slots]
    ring

theorem outer_add (f g : ℕ → ℤ) (k : ℕ) : ∀ d : List Blk,
    outer (fun i => f i + g i) k d = outer f k d + outer g k d
  | [] => (add_zero (0 : ℤ)).symm
  | x :: d => by
    have ih := outer_add f g k d
    show mid (fun i => f i + g i) (coef k x.1 x.2.1) x.2.2 + outer (fun i => f i + g i) k d =
      (mid f (coef k x.1 x.2.1) x.2.2 + outer f k d) +
        (mid g (coef k x.1 x.2.1) x.2.2 + outer g k d)
    rw [ih, mid_add f g (coef k x.1 x.2.1) x.2.2]
    ring

theorem outer_mul (c : ℤ) (f : ℕ → ℤ) (k : ℕ) : ∀ d : List Blk,
    outer (fun i => c * f i) k d = c * outer f k d
  | [] => (mul_zero c).symm
  | x :: d => by
    have ih := outer_mul c f k d
    show mid (fun i => c * f i) (coef k x.1 x.2.1) x.2.2 + outer (fun i => c * f i) k d =
      c * (mid f (coef k x.1 x.2.1) x.2.2 + outer f k d)
    rw [ih, mid_mul c f (coef k x.1 x.2.1) x.2.2]
    ring

theorem inner_zero : ∀ s : List ℕ, inner (fun _ => 0) s = 0
  | [] => rfl
  | i :: s => by
    show (0 : ℤ) + inner (fun _ => 0) s = 0
    rw [inner_zero s, add_zero]

theorem mid_zero (w : Mk → ℤ) : ∀ ms : List Mk, mid (fun _ => 0) w ms = 0
  | [] => rfl
  | m :: ms => by
    show w m * inner (fun _ => 0) m.slots + mid (fun _ => 0) w ms = 0
    rw [mid_zero w ms, inner_zero m.slots, mul_zero, add_zero]

theorem outer_zero (k : ℕ) : ∀ d : List Blk, outer (fun _ => 0) k d = 0
  | [] => rfl
  | x :: d => by
    show mid (fun _ => 0) (coef k x.1 x.2.1) x.2.2 + outer (fun _ => 0) k d = 0
    rw [outer_zero k d, mid_zero (coef k x.1 x.2.1) x.2.2, add_zero]

/-! Windows of 64 slots: 0..28 ordinary, window 29 takes everything from slot 1856 on. -/

theorem base_eq : ((2 ^ 400 : ℕ) : ℤ) = E128.L68Five.Digits.base := by decide +kernel

theorem base_pow (i : ℕ) : pw i = ((2 ^ (400 * i) : ℕ) : ℤ) := by
  show E128.L68Five.Digits.base ^ i = ((2 ^ (400 * i) : ℕ) : ℤ)
  rw [pow_mul, Nat.cast_pow, base_eq]

def cc (j : ℕ) : ℤ := ((2 ^ (25600 * j) : ℕ) : ℤ)
def wf (j i : ℕ) : ℤ := if i / 64 = j then ((2 ^ (400 * (i % 64)) : ℕ) : ℤ) else 0
def wl (i : ℕ) : ℤ := if 29 ≤ i / 64 then ((2 ^ (400 * (i - 1856)) : ℕ) : ℤ) else 0

def comb : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | n+1 => fun i => comb n i + cc n * wf n i

def acc (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => acc g n + g n

theorem comb_eq : ∀ n i : ℕ,
    comb n i = if i / 64 < n then ((2 ^ (400 * i) : ℕ) : ℤ) else 0
  | 0, i => (if_neg (Nat.not_lt_zero _)).symm
  | n+1, i => by
    have ih := comb_eq n i
    show comb n i + ((2 ^ (25600 * n) : ℕ) : ℤ) *
        (if i / 64 = n then ((2 ^ (400 * (i % 64)) : ℕ) : ℤ) else 0) =
      if i / 64 < n + 1 then ((2 ^ (400 * i) : ℕ) : ℤ) else 0
    rw [ih]
    rcases Nat.lt_trichotomy (i / 64) n with h | h | h
    · rw [if_pos h, if_neg (by omega : ¬ i / 64 = n), if_pos (by omega : i / 64 < n + 1),
        mul_zero, add_zero]
    · have e : 25600 * n + 400 * (i % 64) = 400 * i := by omega
      rw [if_neg (by omega : ¬ i / 64 < n), if_pos h, if_pos (by omega : i / 64 < n + 1),
        zero_add, ← Nat.cast_mul, ← pow_add, e]
    · rw [if_neg (by omega : ¬ i / 64 < n), if_neg (by omega : ¬ i / 64 = n),
        if_neg (by omega : ¬ i / 64 < n + 1), mul_zero, add_zero]

theorem pw_point (i : ℕ) : comb 29 i + cc 29 * wl i = pw i := by
  rw [comb_eq 29 i, base_pow]
  show (if i / 64 < 29 then ((2 ^ (400 * i) : ℕ) : ℤ) else 0) +
      ((2 ^ (25600 * 29) : ℕ) : ℤ) *
        (if 29 ≤ i / 64 then ((2 ^ (400 * (i - 1856)) : ℕ) : ℤ) else 0) =
    ((2 ^ (400 * i) : ℕ) : ℤ)
  by_cases h : i / 64 < 29
  · rw [if_pos h, if_neg (by omega : ¬ 29 ≤ i / 64), mul_zero, add_zero]
  · have e : 25600 * 29 + 400 * (i - 1856) = 400 * i := by omega
    rw [if_neg h, if_pos (by omega : 29 ≤ i / 64), zero_add, ← Nat.cast_mul, ← pow_add, e]

theorem outer_comb (k : ℕ) (d : List Blk) : ∀ n : ℕ,
    outer (comb n) k d = acc (fun j => cc j * outer (wf j) k d) n
  | 0 => outer_zero k d
  | n+1 =>
    (outer_add (comb n) (fun i => cc n * wf n i) k d).trans
      (congrArg₂ (fun a b : ℤ => a + b) (outer_comb k d n) (outer_mul (cc n) (wf n) k d))

theorem key_sum (k : ℕ) (d : List Blk) :
    outer pw k d = acc (fun j => cc j * outer (wf j) k d) 29 + cc 29 * outer wl k d := by
  have e : pw = fun i => comb 29 i + cc 29 * wl i := funext fun i => (pw_point i).symm
  rw [e]
  exact (outer_add (comb 29) (fun i => cc 29 * wl i) k d).trans
    (congrArg₂ (fun a b : ℤ => a + b) (outer_comb k d 29) (outer_mul (cc 29) wl k d))

theorem acc_congr {g h : ℕ → ℤ} : ∀ n : ℕ, (∀ j < n, g j = h j) → acc g n = acc h n
  | 0, _ => rfl
  | n+1, e => by
    show acc g n + g n = acc h n + h n
    rw [acc_congr n (fun j hj => e j (Nat.lt_succ_of_lt hj)), e n (Nat.lt_succ_self n)]

theorem below_zero {P : ℕ → Prop} : ∀ j < 0, P j :=
  fun j h => absurd h (Nat.not_lt_zero j)

theorem below_succ {P : ℕ → Prop} {n : ℕ} (h : ∀ j < n, P j) (hn : P n) :
    ∀ j < n + 1, P j := by
  intro j hj
  by_cases e : j = n
  · subst e
    exact hn
  · exact h j (by omega)

/-- The value of a key from its thirty window values. -/
def fromWindows (zs : List ℤ) (z : ℤ) : ℤ :=
  acc (fun j => cc j * nth 0 zs j) 29 + cc 29 * z

theorem key_value {k : ℕ} {v : E128.L68Five.Matrices} {d : List Blk} {zs : List ℤ} {z : ℤ}
    (hc : E128.L100Five.contribution v k = outer pw k d)
    (hw : ∀ j < 29, outer (wf j) k d = nth 0 zs j)
    (hl : outer wl k d = z) :
    E128.L100Five.contribution v k = fromWindows zs z := by
  rw [hc, key_sum, hl]
  show acc (fun j => cc j * outer (wf j) k d) 29 + cc 29 * z =
    acc (fun j => cc j * nth 0 zs j) 29 + cc 29 * z
  exact congrArg (fun t : ℤ => t + cc 29 * z)
    (acc_congr (g := fun j => cc j * outer (wf j) k d) (h := fun j => cc j * nth 0 zs j) 29
      (fun j hj => congrArg (fun t : ℤ => cc j * t) (hw j hj)))

#print axioms agrees_all
#print axioms layer_val
#print axioms leaders_eq
#print axioms key_total
#print axioms key_sum
#print axioms key_value
end
end E128.HF3
