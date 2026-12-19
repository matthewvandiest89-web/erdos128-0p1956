import L40BasePool

/- A small invariant on six-root graphs, with 38 checked transfer witnesses
   from the project coverage to the actual six-root certificate labels. -/
namespace E128.L40Base
open E128.L29 E128.L28 E128.Eight E128.Seven E128.L36Base E128.L38Join E128.L38Six
open Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000
set_option linter.style.longLine false

abbrev P6 := Equiv.Perm (Fin 6)
def fold6 (f : Fin 6 → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def edge6 (m : ℕ) (i j : Fin 6) := (adjC m i j).toNat
def degree6 (m : ℕ) (i : Fin 6) := fold6 fun j => edge6 m i j
def load6 (m : ℕ) (i : Fin 6) := fold6 fun j => edge6 m i j * degree6 m j
def key6 (m : ℕ) := fold6 fun i => (degree6 m i + 3 * load6 m i)^2
def inverse6 : E128.L38Cubes.Lookup := (.fork (.fork (.fork (.fork (.fork (.fork .leaf 0 0 .leaf) 32 1 .leaf) 64 12 (.fork .leaf 96 1184 .leaf)) 162 3 (.fork (.fork (.fork .leaf 194 76 .leaf) 324 1108 .leaf) 340 13 (.fork .leaf 372 1185 .leaf))) 444 11 (.fork (.fork (.fork (.fork .leaf 476 1100 .leaf) 536 86 .leaf) 670 77 (.fork .leaf 732 1196 .leaf)) 784 30 (.fork (.fork (.fork .leaf 816 3296 .leaf) 884 1110 .leaf) 914 1187 (.fork .leaf 932 75 .leaf)))) 980 236 (.fork (.fork (.fork (.fork (.fork .leaf 1048 1109 .leaf) 1176 3440 .leaf) 1198 94 (.fork .leaf 1206 1101 .leaf)) 1394 1260 (.fork (.fork (.fork .leaf 1460 3298 .leaf) 1648 1182 .leaf) 1660 1197 (.fork .leaf 1680 1099 .leaf))) 1818 1118 (.fork (.fork (.fork (.fork .leaf 2082 222 .leaf) 2260 3308 .leaf) 2308 3448 (.fork .leaf 2628 3302 .leaf)) 2822 1246 (.fork (.fork .leaf 3716 3576 .leaf) 4272 3294 (.fork .leaf 5400 7672 .leaf)))))
def owner6 (m : ℕ) := inverse6.get (key6 m)

def transport6 : List (ℕ × ℕ) := [(0,44790),(1024,15240),(2112,20670),(3072,7465),(3136,12900),(3264,27150),(4232,29670),(5256,12900),(5312,2540),(6208,3835),(6344,12900),(6488,29670),(6536,44750),(7168,7465),(7232,3835),(7304,4945),(7360,2540),(7368,12900),(7512,29670),(7560,2150),(7616,9020),(7624,8630),(7640,36150),(7672,44790),(10440,21570),(11712,2540),(12480,2540),(13504,2540),(14400,3835),(14536,3655),(14792,2150),(15360,7465),(15424,3835),(15552,2540),(15808,2540),(16320,9020),(28864,2540),(31744,7465)]
def moves (p : ℕ × ℕ) : Bool :=
  roots6.contains (owner6 p.1) && permOKN 6 p.2 &&
  (permN 6 (owner6 p.1) (decodeP 6 p.2) == p.1)

theorem covered6 : transport6.map Prod.fst = T6.toList := by decide +kernel
theorem checked6 : transport6.all moves = true := by decide +kernel
theorem active6 : roots6.all (fun k => owner6 k == k) = true := by decide +kernel

theorem fold6_eq (f : Fin 6 → ℕ) : fold6 f = ∑ i, f i := by
  simp [fold6,Fin.sum_univ_succ,Nat.add_assoc]

theorem fold6_perm (σ : P6) {f g : Fin 6 → ℕ} (h : ∀ i, f i = g (σ i)) :
    fold6 f = fold6 g := by
  rw [fold6_eq,fold6_eq]
  exact (sum_congr rfl fun i _ => h i).trans (Equiv.sum_comp σ g)

attribute [local irreducible] genD T6 transport6 roots6 permN adjC fold6
theorem edge6_perm (m : ℕ) (σ : P6) (i j : Fin 6) :
    edge6 (permN 6 m σ) i j = edge6 m (σ i) (σ j) := by
  unfold edge6
  by_cases h : i = j
  · subst j
    simp [adjC_self]
  · rw [adjC_permN m σ h]

theorem degree6_perm (m : ℕ) (σ : P6) (i : Fin 6) :
    degree6 (permN 6 m σ) i = degree6 m (σ i) := by
  unfold degree6
  exact fold6_perm σ (edge6_perm m σ i)

theorem load6_perm (m : ℕ) (σ : P6) (i : Fin 6) :
    load6 (permN 6 m σ) i = load6 m (σ i) := by
  unfold load6
  exact fold6_perm σ fun j => congrArg₂ (· * ·) (edge6_perm m σ i j) (degree6_perm m σ j)

theorem key6_perm (m : ℕ) (σ : P6) : key6 (permN 6 m σ) = key6 m := by
  unfold key6
  apply fold6_perm σ
  intro i
  rw [degree6_perm,load6_perm]

attribute [local irreducible] inverse6 key6

theorem route6 {m : ℕ} (hm : m ∈ genD 6) :
    owner6 m ∈ roots6 ∧ ∃ α : P6, permN 6 (owner6 m) α = m := by
  obtain ⟨r,hr,τ,hτ,he⟩ := covL6 m hm
  let e : P6 := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have he' : permN 6 r e = m := he
  have ho : owner6 m = owner6 r := by
    unfold owner6
    rw [← he',key6_perm]
  rw [ho]
  rw [← T6_eq,← covered6] at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have h := List.all_eq_true.mp checked6 p hp
  simp only [moves,Bool.and_eq_true] at h
  let u : P6 := Equiv.ofBijective (decodeP 6 p.2)
    (Finite.injective_iff_bijective.1 (permOKN_inj h.1.2))
  have hu : permN 6 (owner6 p.1) u = p.1 := eq_of_beq h.2
  refine ⟨List.contains_iff_mem.mp h.1.1,u*e,?_⟩
  have hcomp : permN 6 (permN 6 (owner6 p.1) u) e = permN 6 (owner6 p.1) (u*e : P6) :=
    permN_permN_all _ u e e.injective
  rw [← hcomp,hu]
  exact he'

#print axioms covered6
#print axioms checked6
#print axioms active6
#print axioms route6
end
end E128.L40Base
