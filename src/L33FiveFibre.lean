import L33Five
import E128.L28Aut
/-! Multiplicities for five-root signatures. A signature omits the four
cross edges between its two test pairs. Different orbit masks can therefore
have the same raw signature, and their number must be retained. -/
namespace E128.L33Five
open E128.L30 E128.L28 E128.Eight Finset
noncomputable section
set_option maxHeartbeats 230000

def pairMult (t : Pair) : ℕ := if t.1 = t.2.1 then 2 else 1
def mult (t : Sig) : ℕ := pairMult t.2.1 * pairMult t.2.2

def ind {α : Type} [DecidableEq α] (s t : α) : ℚ := if s = t then 1 else 0

theorem pair_hits (s t : Pair) :
    ind s t + ind (rev s) t =
      if sortPair s = sortPair t then (pairMult t : ℚ) else 0 := by
  rcases s with ⟨a,b,e⟩
  rcases t with ⟨c,d,f⟩
  by_cases h : e = f
  · subst f
    simp only [ind,rev,sortPair,pairMult,Prod.mk.injEq,and_true]
    split_ifs <;> first | omega | norm_num
  · simp [ind,rev,sortPair,h]

theorem ind_parts (s t : Sig) :
    ind s t = ind s.1 t.1 * (ind s.2.1 t.2.1 * ind s.2.2 t.2.2) := by
  rcases s with ⟨k,a,b⟩
  rcases t with ⟨l,c,d⟩
  by_cases h1 : k = l <;> by_cases h2 : a = c <;> by_cases h3 : b = d <;>
    simp [ind,h1,h2,h3]

theorem quad_ind (s t : Sig) :
    quad (fun u => ind u t) s =
      if sorted s = sorted t then (mult t : ℚ) else 0 := by
  calc
    _ = ind s.1 t.1 *
        ((ind s.2.1 t.2.1 + ind (rev s.2.1) t.2.1) *
        (ind s.2.2 t.2.2 + ind (rev s.2.2) t.2.2)) := by
      simp only [quad]
      rw [ind_parts s t,ind_parts (flipA s) t,ind_parts (flipB s) t,
        ind_parts (flipA (flipB s)) t]
      simp only [flipA,flipB]
      ring
    _ = _ := by
      rw [pair_hits,pair_hits]
      by_cases h1 : s.1 = t.1 <;> by_cases h2 : sortPair s.2.1 = sortPair t.2.1 <;>
        by_cases h3 : sortPair s.2.2 = sortPair t.2.2 <;> simp [ind,sorted,h1,h2,h3,mult]

def action (σ : P) (r : ℕ) := permN 9 r σ
def domain : Finset P := univ.filter fun σ => σ 5 < σ 6 ∧ σ 7 < σ 8
def completions (r : ℕ) (s : Sig) : Finset ℕ :=
  (orbF action r).filter fun m => raw m = s

attribute [local irreducible] permN raw domain sorted

private theorem nat_mul_eq {a b c d : ℕ}
    (h : (a : ℚ) * (b : ℚ) = (c : ℚ) * (d : ℚ)) : a*b = c*d := by
  exact_mod_cast h

theorem fibre (r : ℕ) (hr : permN 9 r (fun i => i) = r) (s : Sig) :
    ((domain.filter fun (σ : P) => key (permN 9 r σ) = sorted s).card) * mult s =
      (stabF action r).card * (completions r s).card := by
  let f := fun m => ind (raw m) s
  have ha : ∑ σ : P, f (action σ r) =
      (stabF action r).card • ∑ m ∈ orbF action r, f m :=
    sum_orbit_stab action r (permN_one hr) (permN_mul r) f
  have hb : ∑ σ : P, f (action σ r) =
      ∑ σ ∈ domain, if key (permN 9 r (σ : P)) = sorted s then (mult s : ℚ) else 0 := by
    rw [sum_six]
    unfold six domain
    refine sum_congr rfl fun σ _ => ?_
    simp only [f,action,flipA_perm,flipB_perm]
    exact quad_ind (raw (permN 9 r σ)) s
  rw [hb,← sum_filter,sum_const,nsmul_eq_mul] at ha
  have hc : (∑ m ∈ orbF action r, f m) = ((completions r s).card : ℚ) := by
    unfold f ind completions
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hc,nsmul_eq_mul] at ha
  apply nat_mul_eq
  exact ha

#print axioms quad_ind
#print axioms fibre
end
end E128.L33Five
