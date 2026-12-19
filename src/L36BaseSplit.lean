import L36BaseGram
/- An explicit, certified decomposition of all 8! orderings into 70 ordered
splits of size (4,4) and two independent permutations of size 4. -/
namespace E128.L36Base
open E128.L30 E128.L29 E128.L28 E128.L27 E128.Seven E128.Eight Finset
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

abbrev Assign := Fin 70 × Fin 24 × Fin 24
abbrev P8 := Equiv.Perm (Fin 8)
def leftPos (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
def rightPos (i : Fin 4) : Fin 8 := Fin.natAdd 4 i
def order4 (p : Fin 24) (i : Fin 4) : Fin 4 :=
  ⟨((([228,180,216,120,156,108,225,177,201,57,141,45,210,114,198,54,78,30,147,99,135,39,75,27] : List ℕ).getD p.val 0) / 4^i.val) % 4, Nat.mod_lt _ (by decide)⟩
def slot (p : Fin 70) (i : Fin 8) : Fin 8 :=
  ⟨((([16434824,16431240,16427208,16423120,16419025,16398984,16394952,16390864,16386769,16362248,16358160,16354065,16325400,16321305,16288538,16137352,16133320,16129232,16125137,16100616,16096528,16092433,16063768,16059673,16026906,15838536,15834448,15830353,15801688,15797593,15764826,15539552,15535457,15502690,15240547,14040712,14036680,14032592,14028497,14003976,13999888,13995793,13967128,13963033,13930266,13741896,13737808,13733713,13705048,13700953,13668186,13442912,13438817,13406050,13143907,11644808,11640720,11636625,11607960,11603865,11571098,11345824,11341729,11308962,11046819,9248680,9244585,9211818,8949675,6852524] : List ℕ).getD p.val 0) / 8^i.val) % 8, Nat.mod_lt _ (by decide)⟩
def mark (p : Fin 70) (i : Fin 8) : Bool :=
  (([15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240] : List ℕ).getD p.val 0).testBit i.val

theorem slot_inj : ∀ p i j, slot p i = slot p j → i=j := by decide +kernel
theorem mark_ok : ∀ p i, mark p (slot p i) = decide (i.val < 4) := by decide +kernel
theorem mark_sep : ∀ p q, (∀ i, mark p i = mark q i) → p=q := by decide +kernel
theorem order_inj : ∀ a i j, order4 a i = order4 a j → i=j := by decide +kernel
theorem order_sep : ∀ a b, (∀ i, order4 a i = order4 b i) → a=b := by decide +kernel
theorem class_perm : ∀ (m : Fin 64) (a : Fin 24),
    classOf (permN 4 m.val (order4 a)) = classOf m.val := by decide +kernel

attribute [local irreducible] mark slot order4 classOf

def mix (a b : Fin 24) (i : Fin 8) : Fin 8 :=
  if h : i.val < 4 then leftPos (order4 a ⟨i.val,h⟩)
  else rightPos (order4 b ⟨i.val - 4,by omega⟩)

theorem mix_left (a b : Fin 24) (i : Fin 4) :
    mix a b (leftPos i) = leftPos (order4 a i) := by
  unfold mix
  rw [dif_pos (show (leftPos i).val < 4 from i.isLt)]
  rfl

theorem mix_right (a b : Fin 24) (i : Fin 4) :
    mix a b (rightPos i) = rightPos (order4 b i) := by
  have he : (rightPos i).val = 4+i.val := rfl
  unfold mix
  rw [dif_neg (show ¬(rightPos i).val < 4 by omega)]
  apply congrArg (fun j => rightPos (order4 b j))
  exact Fin.ext (by simp [he])

-- Each of the two orderings acts on its own half.

theorem mix_mark (a b : Fin 24) (i : Fin 8) :
    decide ((mix a b i).val < 4) = decide (i.val < 4) := by
  unfold mix leftPos rightPos
  split
  · next h => simp [Fin.val_castAdd,h,Fin.isLt]
  · next h => simp [Fin.val_natAdd,h]

theorem mix_inj (a b : Fin 24) : Function.Injective (mix a b) := by
  intro i j h
  unfold mix leftPos rightPos at h
  split at h <;> split at h
  · have h' := order_inj a _ _ (Fin.castAdd_injective 4 4 h)
    have e := congrArg Fin.val h'
    exact Fin.ext e
  · have e := congrArg Fin.val h
    simp only [Fin.coe_castAdd,Fin.coe_natAdd] at e
    omega
  · have e := congrArg Fin.val h
    simp only [Fin.coe_castAdd,Fin.coe_natAdd] at e
    omega
  · have h' := order_inj b _ _ (natAdd_inj 4 4 h)
    have e := congrArg Fin.val h'
    change i.val-4 = j.val-4 at e
    omega

def assemble (u : Assign) : P8 :=
  Equiv.ofBijective (slot u.1 ∘ mix u.2.1 u.2.2)
    (Finite.injective_iff_bijective.1
      ((show Function.Injective (slot u.1) from fun i j h => slot_inj u.1 i j h).comp (mix_inj _ _)))

theorem assemble_inj : Function.Injective assemble := by
  rintro ⟨p,a,b⟩ ⟨q,c,d⟩ h
  have ht (x : Fin 70) (y z : Fin 24) (i : Fin 8) :
      mark x (assemble (x,y,z) i) = decide (i.val < 4) := by
    change mark x (slot x (mix y z i)) = _
    rw [mark_ok,mix_mark]
  have hp : p=q := by
    apply mark_sep
    intro i
    obtain ⟨j,rfl⟩ := (assemble (p,a,b)).surjective i
    exact (ht p a b j).trans (by rw [h,ht])
  subst q
  have he (i : Fin 8) : mix a b i = mix c d i :=
    slot_inj p _ _ (congrArg (fun σ : P8 => σ i) h)
  have he1 : a=c := by
    apply order_sep
    intro i
    have e := he (leftPos i)
    rw [mix_left,mix_left] at e
    exact Fin.castAdd_injective 4 4 e
  have he2 : b=d := by
    apply order_sep
    intro i
    have e := he (rightPos i)
    rw [mix_right,mix_right] at e
    exact natAdd_inj 4 4 e
  rw [he1,he2]

theorem assemble_bij : Function.Bijective assemble := by
  classical
  refine ⟨assemble_inj, ?_⟩
  have he : (univ.image assemble) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injective _ assemble_inj,card_univ,card_univ]
    simp only [Assign,P8,Fintype.card_prod,Fintype.card_fin,Fintype.card_perm]
    decide
  intro σ
  have hm : σ ∈ univ.image assemble := by rw [he]; exact mem_univ _
  obtain ⟨u,_,hu⟩ := mem_image.mp hm
  exact ⟨u,hu⟩

#print axioms class_perm
#print axioms assemble_bij
end
end E128.L36Base
