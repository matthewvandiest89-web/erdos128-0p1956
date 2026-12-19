import L106FiveBatch
import L38TopValid

/- HF3, part 2: routes.  `route B t` sums `B ^ slot` over the completions m (16 patterns of
   the four cross edges) with `Good t m`.  The compiled template decided `Good` through
   `valid9` (729 triples of `Fin 9` per completion) and found the owner through `fingerprint`
   (1,458 adjacency products).  Here every completion carries a certificate:

     bad w        : three labels (hex digits of w) that form a triangle of `rebuild t m`
                    => `¬ Good t m`                                   (3 bit tests)
     good s r p q : the slot s, its row r of R9 and a relabelling tau (hex digits of p, inverse q) with
                    `permN 9 r tau = rebuild t m`
                    => `Good t m` and `dest (t,m) = r`                 (36 bit tests)
                    (`valid9` from E128.L35.valid_perm + E128.L38Top.r9_valid, the owner from
                     E128.L35.fingerprint_perm + E128.L36Top.lookup_ok, as in the compiled
                     E128.L46Odd.dest_mem)

   and the powers of the base never appear: `route = slotSum (list of slots)`.
   NOT YET COMPILED. -/
namespace E128.HF3
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

abbrev Sg := E128.L33Five.Sig
abbrev Ms := E128.L33Five.Missing

inductive Cert where
  | bad (w : ℕ)
  | good (s r p q : ℕ)

/-- hex digit i of n -/
def dg (n i : ℕ) : ℕ := n / 16 ^ i % 16

def toFin (n : ℕ) : Fin 9 := ⟨n % 9, Nat.mod_lt n (by decide)⟩
def tau (p : ℕ) (i : Fin 9) : Fin 9 := toFin (dg p i.val)

def invOK (p q : ℕ) : Bool :=
  (List.range 9).all fun i => decide (dg q (dg p i % 9) % 9 = i)

theorem inv_of {p q : ℕ} (h : invOK p q = true) (i : Fin 9) : tau q (tau p i) = i := by
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  exact Fin.ext (of_decide_eq_true hi)

/-! The slot trees: `atIndex` lists R9 in order. -/

theorem at_list : (List.range 1897).map E128.L46Odd.atIndex.get = E128.L29.R9 := by
  decide +kernel

theorem at_mem {s : ℕ} (hs : s < 1897) : E128.L46Odd.atIndex.get s ∈ E128.L29.R9 := by
  rw [← at_list]
  exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩

def goodOK (t : Sg) (m : Ms) (s r p q : ℕ) : Bool :=
  decide (s < 1897) &&
  decide (E128.L46Odd.atIndex.get s = r) &&
  decide (E128.L46Odd.slot9 r = s) &&
  invOK p q &&
  decide (E128.Eight.permN 9 r (tau p) = E128.L33Five.rebuild t m) &&
  decide (E128.L33Five.missing (E128.L33Five.rebuild t m) = m) &&
  decide (E128.L33Five.raw (E128.L33Five.rebuild t m) = t)

theorem good_of {t : Sg} {m : Ms} {s r p q : ℕ} (h : goodOK t m s r p q = true) :
    E128.L38Five.Good t m ∧ E128.L46Odd.slot9 (E128.L46Odd.dest (t, m)) = s := by
  rw [goodOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h0⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hs : E128.L46Odd.slot9 r = s := of_decide_eq_true h0
  have hr : r ∈ E128.L29.R9 := by
    have hm := at_mem (of_decide_eq_true h1)
    rw [of_decide_eq_true h2] at hm
    exact hm
  have hinj : Function.Injective (tau p) :=
    Function.LeftInverse.injective (g := tau q) (inv_of h3)
  let e : Equiv.Perm (Fin 9) :=
    Equiv.ofBijective (tau p) (Finite.injective_iff_bijective.1 hinj)
  have he : E128.Eight.permN 9 r e = E128.L33Five.rebuild t m := of_decide_eq_true h4
  have hv : E128.L35.valid9 (E128.L33Five.rebuild t m) = true := by
    rw [← he]
    exact E128.L35.valid_perm (E128.L38Top.r9_valid hr).1 e
  have hg : E128.L38Five.Good t m := by
    unfold E128.L38Five.Good
    exact ⟨of_decide_eq_true h5, of_decide_eq_true h6, hv⟩
  refine ⟨hg, ?_⟩
  have hd : E128.L38Five.owner (E128.L33Five.rebuild t m) = r := by
    rw [E128.L38Five.owner, ← he, E128.L35.fingerprint_perm r e, E128.L36Top.lookup_ok hr]
  show E128.L46Odd.slot9 (E128.L38Five.owner (E128.L33Five.rebuild t m)) = s
  rw [hd, hs]

def badOK (t : Sg) (m : Ms) (w : ℕ) : Bool :=
  decide (dg w 0 < 9) && decide (dg w 1 < 9) && decide (dg w 2 < 9) &&
  E128.Seven.adjC (E128.L33Five.rebuild t m) (dg w 2) (dg w 1) &&
  E128.Seven.adjC (E128.L33Five.rebuild t m) (dg w 1) (dg w 0) &&
  E128.Seven.adjC (E128.L33Five.rebuild t m) (dg w 2) (dg w 0)

theorem bad_of {t : Sg} {m : Ms} {w : ℕ} (h : badOK t m w = true) :
    ¬ E128.L38Five.Good t m := by
  rw [badOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  intro hg
  have hv : E128.L35.valid9 (E128.L33Five.rebuild t m) = true := hg.2.2
  rw [E128.L35.valid9, Bool.and_eq_true] at hv
  have hf := hv.1
  unfold E128.L35.free9 at hf
  exact (of_decide_eq_true hf) ⟨dg w 2, of_decide_eq_true h3⟩ ⟨dg w 1, of_decide_eq_true h2⟩
    ⟨dg w 0, of_decide_eq_true h1⟩ h4 h5 h6

def certOK (t : Sg) (m : Ms) : Cert → Bool
  | .bad w => badOK t m w
  | .good s r p q => goodOK t m s r p q

def out : Cert → List ℕ
  | .bad _ => []
  | .good s _ _ _ => [s]

def emit (t : Sg) (m : Ms) : List ℕ :=
  if E128.L38Five.Good t m then [E128.L46Odd.slot9 (E128.L46Odd.dest (t, m))] else []

theorem emit_of {t : Sg} {m : Ms} : ∀ (c : Cert), certOK t m c = true → emit t m = out c
  | .bad _, h => by
    show (if E128.L38Five.Good t m then [E128.L46Odd.slot9 (E128.L46Odd.dest (t, m))] else [])
      = []
    exact if_neg (bad_of h)
  | .good s _ _ _, h => by
    obtain ⟨hg, hd⟩ := good_of h
    show (if E128.L38Five.Good t m then [E128.L46Odd.slot9 (E128.L46Odd.dest (t, m))] else [])
      = [s]
    rw [if_pos hg, hd]

/-! The sixteen completions in the order of `Fintype.sum_prod_type` + `E128.L106Five.boolsum`
    (first component most significant, `false` before `true`). -/

def indices (t : Sg) : List ℕ :=
  ((((emit t (false,false,false,false) ++ emit t (false,false,false,true)) ++
      (emit t (false,false,true,false) ++ emit t (false,false,true,true))) ++
    ((emit t (false,true,false,false) ++ emit t (false,true,false,true)) ++
      (emit t (false,true,true,false) ++ emit t (false,true,true,true)))) ++
  (((emit t (true,false,false,false) ++ emit t (true,false,false,true)) ++
      (emit t (true,false,true,false) ++ emit t (true,false,true,true))) ++
    ((emit t (true,true,false,false) ++ emit t (true,true,false,true)) ++
      (emit t (true,true,true,false) ++ emit t (true,true,true,true)))))

theorem emit_sum (t : Sg) (m : Ms) :
    E128.L106Five.slotSum (emit t m) =
      if E128.L38Five.Good t m
        then E128.L68Five.Digits.base ^ E128.L46Odd.slot9 (E128.L46Odd.dest (t, m)) else 0 := by
  by_cases h : E128.L38Five.Good t m <;> simp [emit, E128.L106Five.slotSum, h]

theorem append_sum (l r : List ℕ) :
    E128.L106Five.slotSum (l ++ r) = E128.L106Five.slotSum l + E128.L106Five.slotSum r := by
  simp only [E128.L106Five.slotSum, List.map_append, List.sum_append]

/-- If this `simp only` leaves a goal, the two sides differ only in the association of the
    sixteen summands: append `add_assoc` to the simp set (see HF3/README.md, "repairs"). -/
theorem route_eq (t : Sg) :
    E128.L68Five.route E128.L68Five.Digits.base t = E128.L106Five.slotSum (indices t) := by
  simp only [E128.L68Five.route, Fintype.sum_prod_type, E128.L106Five.boolsum, indices,
    append_sum, emit_sum]

def pick (cs : List Cert) (i : ℕ) : Cert := cs.getD i (.bad 0)

/-- Same shape as `indices`, read from the certificates (index = 8 b1 + 4 b2 + 2 b3 + b4). -/
def outs (cs : List Cert) : List ℕ :=
  ((((out (pick cs 0) ++ out (pick cs 1)) ++ (out (pick cs 2) ++ out (pick cs 3))) ++
    ((out (pick cs 4) ++ out (pick cs 5)) ++ (out (pick cs 6) ++ out (pick cs 7)))) ++
  (((out (pick cs 8) ++ out (pick cs 9)) ++ (out (pick cs 10) ++ out (pick cs 11))) ++
    ((out (pick cs 12) ++ out (pick cs 13)) ++ (out (pick cs 14) ++ out (pick cs 15)))))

def routeOK (t : Sg) (cs : List Cert) : Bool :=
  ((((certOK t (false,false,false,false) (pick cs 0) && certOK t (false,false,false,true) (pick cs 1)) &&
      (certOK t (false,false,true,false) (pick cs 2) && certOK t (false,false,true,true) (pick cs 3))) &&
    ((certOK t (false,true,false,false) (pick cs 4) && certOK t (false,true,false,true) (pick cs 5)) &&
      (certOK t (false,true,true,false) (pick cs 6) && certOK t (false,true,true,true) (pick cs 7)))) &&
  (((certOK t (true,false,false,false) (pick cs 8) && certOK t (true,false,false,true) (pick cs 9)) &&
      (certOK t (true,false,true,false) (pick cs 10) && certOK t (true,false,true,true) (pick cs 11))) &&
    ((certOK t (true,true,false,false) (pick cs 12) && certOK t (true,true,false,true) (pick cs 13)) &&
      (certOK t (true,true,true,false) (pick cs 14) && certOK t (true,true,true,true) (pick cs 15)))))

private theorem two {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rw [Bool.and_eq_true] at h
  exact h

theorem indices_of {t : Sg} {cs : List Cert} (h : routeOK t cs = true) : indices t = outs cs := by
  unfold routeOK at h
  obtain ⟨hA, hB⟩ := two h
  obtain ⟨hA1, hA2⟩ := two hA
  obtain ⟨hB1, hB2⟩ := two hB
  obtain ⟨h01, h23⟩ := two hA1
  obtain ⟨h45, h67⟩ := two hA2
  obtain ⟨h89, hab⟩ := two hB1
  obtain ⟨hcd, hef⟩ := two hB2
  obtain ⟨h0, h1⟩ := two h01
  obtain ⟨h2, h3⟩ := two h23
  obtain ⟨h4, h5⟩ := two h45
  obtain ⟨h6, h7⟩ := two h67
  obtain ⟨h8, h9⟩ := two h89
  obtain ⟨ha, hb⟩ := two hab
  obtain ⟨hc, hd⟩ := two hcd
  obtain ⟨he, hf⟩ := two hef
  unfold indices outs
  rw [emit_of _ h0, emit_of _ h1, emit_of _ h2, emit_of _ h3, emit_of _ h4, emit_of _ h5, emit_of _ h6,
    emit_of _ h7, emit_of _ h8, emit_of _ h9, emit_of _ ha, emit_of _ hb, emit_of _ hc, emit_of _ hd,
    emit_of _ he, emit_of _ hf]

theorem goes_of {t : Sg} {cs : List Cert} (h : routeOK t cs = true) :
    E128.L68Five.route E128.L68Five.Digits.base t = E128.L106Five.slotSum (outs cs) :=
  (route_eq t).trans (congrArg E128.L106Five.slotSum (indices_of h))

#print axioms at_mem
#print axioms good_of
#print axioms bad_of
#print axioms route_eq
#print axioms goes_of
end
end E128.HF3
