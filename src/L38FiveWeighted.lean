import L36TopRoute
import L33FiveActive

/-! A five-root key can contribute to several rows. Route each of its
sixteen completions separately, cancel the two pair multiplicities, and
retain the number of admitted completions for that row. -/
namespace E128.L38Five
open E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 Finset
open E128.Eight (permN)
open E128.L33Top (autCount)
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 100000

def pairWeight (p : Pair) : ℕ := if p.1 = p.2.1 then 1 else 2
def weight (s : Sig) : ℕ := pairWeight s.2.1 * pairWeight s.2.2
def owner (m : ℕ) := inverse9.get (fingerprint m)

def Good (s : Sig) (b : Missing) : Prop :=
  missing (rebuild s b) = b ∧ raw (rebuild s b) = s ∧ valid9 (rebuild s b) = true

instance (s : Sig) (b : Missing) : Decidable (Good s b) := by
  unfold Good
  infer_instance

def bits (r : ℕ) (s : Sig) : Finset Missing :=
  univ.filter fun b => Good s b ∧ owner (rebuild s b) = r

def weighted (r : ℕ) (keys : Finset Sig) (lo : Sig → ℤ) : ℤ :=
  ∑ s ∈ keys, ((bits r s).card : ℤ) * (weight s : ℤ) * lo s

attribute [local irreducible] table R9 fingerprint inverse9 rebuild raw active E128.L33Five.val
  permN valid9 free9 fiveDomain autCount owner candidates bits

theorem owner_exact {m : ℕ} (hm : valid9 m = true) :
    fingerprint m = fingerprint (owner m) := by
  obtain ⟨r,hr,τ,hτ,he⟩ := cov9 _ (mem_gen hm)
  let e : P := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have he' : permN 9 r e = m := he
  have hf : fingerprint m = fingerprint r := he' ▸ fingerprint_perm r e
  have ho : owner m = r := by rw [owner,hf,E128.L36Top.lookup_ok hr]
  rw [ho]
  exact hf

variable {r : ℕ}

theorem count_bits (hr : r ∈ R9) (ht : free9 r = true) (s : Sig) :
    (bits r s).card = (candidates r s).card := by
  have back (m : ℕ) (hm : m ∈ candidates r s) : rebuild s (missing m) = m := by
    rw [← five_completions separated hr ht] at hm
    exact from_completion hm
  have eq : bits r s = (candidates r s).image missing := by
    ext b
    rw [bits,mem_filter,mem_image]
    constructor
    · rintro ⟨_,hg,ho⟩
      have hf := owner_exact hg.2.2
      rw [ho] at hf
      refine ⟨rebuild s b,?_,hg.1⟩
      unfold candidates
      exact mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_univ _,rfl⟩,hg.2.1,hg.2.2,hf⟩
    · rintro ⟨m,hm,rfl⟩
      have hb := back m hm
      unfold candidates at hm
      obtain ⟨_,he,hv,hf⟩ := mem_filter.mp hm
      refine ⟨mem_univ _,?_,?_⟩
      · unfold Good
        rw [hb]
        exact ⟨rfl,he,hv⟩
      · rw [hb,owner,hf,E128.L36Top.lookup_ok hr]
  rw [eq]
  apply card_image_of_injOn
  intro m hm n hn h
  exact (back m hm).symm.trans ((congrArg (rebuild s) h).trans (back n hn))

theorem cancel (s : Sig) : mult s * weight s = 4 := by
  have h (p : Pair) : pairMult p * pairWeight p = 2 := by
    unfold pairMult pairWeight
    split <;> decide
  unfold mult weight
  rw [mul_mul_mul_comm,h,h]
  decide

theorem sorted_key (m : ℕ) : sorted (key m) = key m := by
  have h (p : Pair) : sortPair (sortPair p) = sortPair p := by
    unfold sortPair
    have le : min p.1 p.2.1 ≤ max p.1 p.2.1 := min_le_max
    simp only [min_eq_left le,max_eq_right le]
  simp only [key,sorted,h]

theorem hit_order (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r) {s : Sig} (hs : sorted s = s) :
    4 * hit fiveDomain (fun σ : P => key (permN 9 r σ)) s =
    autCount r * ((bits r s).card * weight s) := by
  have hc := five_count separated hr ht hn s
  rw [hs] at hc
  have he : hit fiveDomain (fun σ : P => key (permN 9 r σ)) s * mult s =
      autCount r * (bits r s).card := by
    rw [count_bits hr ht]
    unfold hit fiveDomain autCount
    unfold domain at hc
    exact hc
  rw [← mul_assoc,← he,mul_assoc,cancel,mul_comm]

/-- Every stored key is canonical. Every admissible active completion
is filed at its own row. Storing extra canonical keys is harmless. -/
structure Routing (K : ℕ → Finset Sig) : Prop where
  stored : ∀ r, ∀ s ∈ K r, sorted s = s
  full : ∀ s : Sig, active s.1 = true → sorted s = s →
    ∀ b, Good s b → s ∈ K (owner (rebuild s b))

variable {K : ℕ → Finset Sig}

theorem covered (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r)
    {σ : P} (hσ : σ ∈ fiveDomain) (ha : active (key (permN 9 r σ)).1 = true) :
    key (permN 9 r σ) ∈ K r := by
  let s := key (permN 9 r σ)
  have hs : sorted s = s := sorted_key _
  have hp : 0 < hit fiveDomain (fun τ : P => key (permN 9 r τ)) s := by
    unfold hit
    exact card_pos.mpr ⟨σ,mem_filter.mpr ⟨hσ,rfl⟩⟩
  have hne : (bits r s).card ≠ 0 := by
    intro hz
    have e := hit_order hr ht hn hs
    rw [hz,zero_mul,mul_zero] at e
    exact (Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 4) hp)) e
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
  unfold bits at hb
  obtain ⟨_,hg,ho⟩ := mem_filter.mp hb
  have h := C.full s ha hs b hg
  rw [ho] at h
  exact h

theorem omitted (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r)
    {σ : P} (hσ : σ ∈ fiveDomain) (hs : key (permN 9 r σ) ∉ K r) :
    val (key (permN 9 r σ)) = 0 := by
  apply inactive
  cases h : active (key (permN 9 r σ)).1
  · rfl
  · exact (hs (covered C hr ht hn hσ h)).elim

theorem quad_score (C : Routing K) (hr : r ∈ R9) (ht : free9 r = true)
    (hn : permN 9 r (fun i => i) = r) (lo : Sig → ℤ) :
    4 * E128.L33.score (K r) (hit fiveDomain (fun σ : P => key (permN 9 r σ))) lo =
      (autCount r : ℤ) * weighted r (K r) lo := by
  unfold E128.L33.score weighted
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hi : (4 : ℤ) * ↑(hit fiveDomain (fun σ : P => key (permN 9 r σ)) s) =
      (autCount r : ℤ) * (↑(bits r s).card * (weight s : ℤ)) := by
    exact_mod_cast hit_order hr ht hn (C.stored r s hs)
  rw [← mul_assoc,hi,mul_assoc]

def weightedCert (C : Routing K) (x : Row) (hr : x.mask ∈ R9)
    (ht : free9 x.mask = true) (hn : permN 9 x.mask (fun i => i) = x.mask)
    (a : ℕ) (ha : autCount x.mask = a)
    (lo : Sig → ℤ) (den : ℕ) (hp : 0 < den)
    (hl : ∀ s ∈ K x.mask, (lo s : ℚ) ≤ (den : ℚ) * val s)
    (hb : x.c * 362880 * (den : ℤ) ≤
      25000000 * (a : ℤ) * weighted x.mask (K x.mask) lo) :
    FiveCert x where
  keys := K x.mask
  n := hit fiveDomain (fun σ : P => key (permN 9 x.mask σ))
  lo := lo
  den := den
  pos := hp
  counts := fun _ _ => rfl
  localBound := hl
  omitted := fun _ hσ hs => le_of_eq (omitted C hr ht hn hσ hs).symm
  check := by
    refine hb.trans (le_of_eq ?_)
    rw [mul_assoc,← ha,← quad_score C hr ht hn,← mul_assoc]
    norm_num

#print axioms count_bits
#print axioms hit_order
#print axioms covered
#print axioms quad_score
#print axioms weightedCert
end
end E128.L38Five
