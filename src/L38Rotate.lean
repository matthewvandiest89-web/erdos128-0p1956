import L35Apply
import L33Five
/-! Average over five labels by successive swaps. Transfer a small table check
to the exact sum over all nine-label permutations without enumerating them. -/
namespace E128.L38Five
open E128.L29 E128.L30 E128.L28 E128.L33Five E128.L35 E128.Eight E128.Seven Finset
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

abbrev FivePerm := Equiv.Perm (Fin 5)
def emb (a : Fin 5) : Fin 9 := Fin.castLE (by decide : 5 ≤ 9) a
def extendOn (τ : FivePerm) (a : Fin 9) : Fin 9 :=
  if h : a.val < 5 then emb (τ ⟨a.val,h⟩) else a

theorem on_emb (τ : FivePerm) (i : Fin 5) : extendOn τ (emb i) = emb (τ i) := by
  simp [extendOn,emb,i.isLt]

theorem extend_inv (τ : FivePerm) (a : Fin 9) : extendOn τ.symm (extendOn τ a) = a := by
  by_cases h : a.val < 5
  · have eq : a = emb ⟨a.val,h⟩ := rfl
    conv => lhs; arg 2; arg 2; rw [eq]
    rw [on_emb,on_emb,Equiv.symm_apply_apply]
    rfl
  · simp [extendOn,h]

def up (τ : FivePerm) : P where
  toFun := extendOn τ
  invFun := extendOn τ.symm
  left_inv := extend_inv τ
  right_inv := extend_inv τ.symm

def prefix5 (r : ℕ) (σ : P) := permN 9 r σ % 2 ^ cC 5

attribute [local irreducible] permN maskC adjC genD

theorem rotated (r : ℕ) (σ : P) (τ : FivePerm) :
    prefix5 r (σ * up τ) = permN 5 (prefix5 r σ) τ := by
  unfold prefix5
  have he : permN 9 r ⇑(σ*up τ) = permN 9 (permN 9 r σ) (up τ) := by
    rw [permN_permN_all r σ (up τ) (up τ).injective,Equiv.Perm.coe_mul]
  rw [he]
  unfold permN
  rw [maskC_mod 9 5 (by decide)]
  apply congrArg (maskC 5)
  funext a b
  rw [adjC_mod (τ a).isLt (τ b).isLt]
  have e (i : Fin 5) : up τ (Fin.castLE (by decide : 5 ≤ 9) i) = emb (τ i) := on_emb τ i
  rw [e,e]
  rfl

theorem small_mem {r : ℕ} (ht : free9 r = true) (n : ℕ) (x : Fin n → Fin 9) :
    maskC n (fun a b => adjC r (x a) (x b)) ∈ genD n := by
  letI : DecidableRel (graph9 r).Adj := fun i j =>
    inferInstanceAs (Decidable (adjC r i j = true))
  unfold free9 at ht
  have tf : ∀ a b c, (graph9 r).Adj a b → (graph9 r).Adj b c → ¬ (graph9 r).Adj a c :=
    of_decide_eq_true ht
  have he : TmC (graph9 r) n x = maskC n (fun a b => adjC r (x a) (x b)) := by
    unfold TmC
    apply congrArg (maskC n)
    funext a b
    change decide (adjC r (x a) (x b) = true) = adjC r (x a) (x b)
    simp
  exact he ▸ TmC_mem_genD (graph9 r) tf n x

theorem prefix_mem {r : ℕ} (ht : free9 r = true) (σ : P) :
    prefix5 r σ ∈ genD 5 := by
  unfold prefix5 permN
  rw [maskC_mod 9 5 (by decide)]
  exact small_mem ht 5 (fun i => σ (Fin.castLE (by decide : 5 ≤ 9) i))

def total5 (r : ℕ) (f : ℕ → ℤ) := ∑ σ : P, f (prefix5 r σ)
def stage (ts : List FivePerm) (f : ℕ → ℤ) (m : ℕ) :=
  (ts.map fun τ => f (permN 5 m τ)).sum
def checkStage (ts : List FivePerm) (f g : ℕ → ℤ) :=
  (genD 5).all fun m => stage ts f m == g m

theorem stage_sum (r : ℕ) (ts : List FivePerm) (f : ℕ → ℤ) :
    total5 r (stage ts f) = (ts.length : ℤ) * total5 r f := by
  induction ts with
  | nil => simp [stage,total5]
  | cons τ ts ih =>
    have h : ∑ σ : P, f (permN 5 (prefix5 r σ) τ) = total5 r f := by
      simp_rw [← rotated]
      exact Equiv.sum_comp (Equiv.mulRight (up τ)) (fun σ => f (prefix5 r σ))
    change (∑ σ : P, (f (permN 5 (prefix5 r σ) τ) + stage ts f (prefix5 r σ))) = _
    rw [sum_add_distrib,h]
    change total5 r f + total5 r (stage ts f) = _
    rw [ih,List.length_cons,Nat.cast_succ]
    ring

theorem transfer {r : ℕ} (ht : free9 r = true) {ts : List FivePerm} {f g : ℕ → ℤ}
    (h : checkStage ts f g = true) : total5 r g = (ts.length : ℤ) * total5 r f := by
  rw [← stage_sum]
  exact sum_congr rfl fun σ _ => (eq_of_beq (List.all_eq_true.mp h _ (prefix_mem ht σ))).symm

#print axioms rotated
#print axioms prefix_mem
#print axioms transfer
end
end E128.L38Five
