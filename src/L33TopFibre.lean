import L33Top
import E128.L28Aut

/-! A realized top signature has exactly |Aut(r)| hits if its two cells
differ, and |Aut(r)|/2 otherwise. The 7-root signature loses no edges. -/
namespace E128.L33Top
open E128.L30 E128.L29 E128.L28 E128.Eight E128.Seven Finset
open E128.Six (bitsToNat)
noncomputable section
set_option maxHeartbeats 400000

def raw (m : ℕ) : Sig := (m % 2^cC 7,cellM 7 7 m,cellM 7 8 m,adjC m 7 8)
def rebuild (s : Sig) :=
  s.1 + 2^21*s.2.1 + 2^28*(s.2.2.1 + 128*bitsToNat [s.2.2.2])

theorem rebuild_eq (r : ℕ) (σ : P) :
    rebuild (raw (permN 9 r σ)) = permN 9 r σ := by
  let m := permN 9 r σ
  have hr : subMask 7 (fun i => i.val) m = m % 2^cC 7 :=
    (front r σ).trans (root_eq r σ).symm
  have h8 : cellM 8 8 m = cellM 7 8 m + 128*bitsToNat [adjC m 7 8] := by
    have hl : List.finRange 8 = (List.finRange 7).map Fin.castSucc ++ [Fin.last 7] := by decide
    unfold cellM
    rw [hl,List.map_append,List.map_map,bitsToNat_append]
    simp only [List.length_map,List.length_finRange]
    rfl
  change rebuild (raw m) = m
  have hm : m = subMask 9 (fun i => i.val) m := (permN_id_permN r σ).symm
  conv_rhs => rw [hm]
  have step : subMask 9 (fun i => i.val) m =
      subMask 8 (fun i => i.val) m + 2^28*cellM 8 8 m := by
    unfold subMask
    rw [maskC_succ 8]
    rfl
  rw [step,sub_first,hr,h8]
  rfl

theorem raw_eq (r : ℕ) (σ τ : P) :
    permN 9 r σ = permN 9 r τ ↔ raw (permN 9 r σ) = raw (permN 9 r τ) := by
  refine ⟨congrArg raw,fun h => ?_⟩
  exact (rebuild_eq r σ).symm.trans ((congrArg rebuild h).trans (rebuild_eq r τ))

theorem raw_matches {m k a b : ℕ} {e : Bool} (h : Matches m k a b e) :
    raw m = (k,a,b,e) := by
  obtain ⟨h1,_,h2,h3,h4⟩ := h
  unfold raw
  rw [h1,h2,h3,h4]

def mult (s : Sig) : ℕ := if s.2.1 = s.2.2.1 then 2 else 1

attribute [local irreducible] permN root cell adjC signature raw maskC

theorem indicator (r : ℕ) (σ τ : P) :
    (if permN 9 r σ = permN 9 r τ then (1:ℚ) else 0) +
    (if permN 9 r ⇑(σ * Equiv.swap (7 : Fin 9) 8 : P) = permN 9 r τ then (1:ℚ) else 0) =
    (if signature r σ = signature r τ then (mult (signature r τ) : ℚ) else 0) := by
  simp only [raw_eq r σ τ,raw_eq r (σ * Equiv.swap 7 8) τ,raw_matches (matches_run r σ),
      raw_matches (matches_run r τ),raw_matches (matches_flip r σ)]
  have aux (k l a b c d : ℕ) (e f : Bool) :
      (if (k,a,b,e) = (l,c,d,f) then (1:ℚ) else 0) +
      (if (k,b,a,e) = (l,c,d,f) then (1:ℚ) else 0) =
      (if (k,min a b,max a b,e) = (l,min c d,max c d,f)
        then (mult (l,min c d,max c d,f) : ℚ) else 0) := by
    by_cases hk : k = l
    · subst l
      by_cases he : e = f
      · subst f
        simp only [Prod.mk.injEq, eq_self_iff_true,true_and,and_true,mult]
        split_ifs <;> first | omega | norm_num
      · simp [he]
    · simp [hk]
  unfold signature
  exact aux (root r σ) (root r τ) (cell r σ 7) (cell r σ 8) (cell r τ 7) (cell r τ 8)
    (adjC r (σ 7) (σ 8)) (adjC r (τ 7) (τ 8))

def autCount (r : ℕ) := (stabF (fun (σ : P) m => permN 9 m σ) r).card
def domain : Finset P := univ.filter fun σ => σ 7 < σ 8

theorem fibre (r : ℕ) (hr : permN 9 r (fun i => i) = r) (τ : P) :
    ((domain.filter fun σ => signature r σ = signature r τ).card) *
      mult (signature r τ) = autCount r := by
  have h := sum_pair 7 8 (by decide)
    (fun σ => if permN 9 r σ = permN 9 r τ then (1:ℚ) else 0)
  rw [← sum_filter,← sum_filter] at h
  have he : (univ.filter fun σ : P => permN 9 r σ = permN 9 r τ).card = autCount r :=
    fibre_card (fun (σ : P) m => permN 9 m σ) r (permN_one hr) (permN_mul r) τ
  simp_rw [indicator] at h
  rw [← sum_filter,sum_const,sum_const,he,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  unfold domain
  exact_mod_cast h.symm

#print axioms rebuild_eq
#print axioms fibre
end
end E128.L33Top
