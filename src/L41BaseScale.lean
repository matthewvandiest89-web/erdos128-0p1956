import L38BaseSixBridge
import L38TopScale

/- Reconstruct the genuine six-point rows at one common integral scale.
   Only 64 possible cells per root. Invalid cells have a zero column. -/
namespace E128.L41Base
open E128.L27 E128.L28 E128.L29 E128.L30 E128.L38Six
open E128.L38Base (Family IntFamily decode dotZ decode_eq)
open E128.L38Top (Scaled CutZ cutZ cut_scaled sum_scaled)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

def H6 : ℤ := 10^136
def F6 : ℤ := 10^32
def V6 : ℤ := 10^52
def L6 : ℤ := 5 * 10^34
def W6 : ℤ := 10^25
def D6 : ℤ := 978 * 10^31
def K6 : ℤ := 2 * 10^76

theorem scales : H6 = F6*V6*V6 ∧ H6 = K6*L6*W6 ∧ 0 < H6 ∧
    (D6 : ℚ) = (L6 : ℚ)*(489/2500) := by
  norm_num [H6,F6,V6,K6,L6,W6,D6]

def support (k : ℕ) := (List.range 64).map (fun a => k + 2^15*a)
def index (v : List ℕ) (m : ℕ) := v.getD (m/32768) 64
def source (k : ℕ) : Family := (blocks k).flatMap fun s => s.2.2.2
def gram (k a b : ℕ) := ((blocks k).map (blockPair k a b)).sum
def gramZ (k : ℕ) (v : List ℕ) (Z : IntFamily) (a b : ℕ) :=
  -2 * dotZ Z (index v (k + 2^15*a)) (index v (k + 2^15*b))

theorem support_nodup (k : ℕ) : (support k).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h
  change k + 32768*i = k + 32768*j at h
  omega

theorem supported (k a : ℕ) (ha : a < 64) : k + 2^15*a ∈ support k :=
  List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩

attribute [local irreducible] cuts blocks sqList cutList cutRows rows220b sq220b

theorem gram_sum (k a b : ℕ) : gram k a b = -2 * zval (source k) (k+2^15*a) (k+2^15*b) := by
  unfold gram source
  generalize blocks k = l
  induction l with
  | nil => simp [zval]
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,ih,blockPair,zval,
      List.map_append,List.sum_append,mul_add]

theorem gram_scaled (k : ℕ) (v : List ℕ) (Z : IntFamily)
    (h : source k = decode (support k) (index v) F6 V6 Z)
    {a b : ℕ} (ha : a < 64) (hb : b < 64) :
    (gramZ k v Z a b : ℚ) = (H6 : ℚ) * gram k a b := by
  have he : (F6 : ℚ) * V6 * V6 = (H6 : ℚ) := by exact_mod_cast scales.1.symm
  have hp : (H6 : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast scales.2.2.1)
  rw [gram_sum,h,decode_eq _ (support_nodup k) _ _ _ Z (supported k a ha) (supported k b hb),he]
  unfold gramZ
  push_cast
  field_simp

def cutTotal (k a b : ℕ) (e : Bool) (C : ℕ × D2Row → CutZ) :=
  ((cuts k).map fun q => cutZ L6 K6 D6 (C q) a b e q).sum

theorem channel_scaled (k a b : ℕ) (e : Bool) (z : ℤ)
    (hg : (z : ℚ) = (H6 : ℚ) * gram k a b)
    (C : ℕ × D2Row → CutZ) (hc : ∀ q ∈ cuts k, Scaled L6 W6 q (C q)) :
    ((cutTotal k a b e C + z : ℤ) : ℚ) = (H6 : ℚ) * channels (k,a,b,e) := by
  have he := sum_scaled H6 (cuts k) (fun q => cutZ L6 K6 D6 (C q) a b e q)
    (E128.L33Top.cutPair a b e)
    (fun q hq => cut_scaled scales.2.1 scales.2.2.2 (hc q hq) a b e)
  rw [cutTotal,Int.cast_add,he,hg,← mul_add,channels_eq]
  rfl

#print axioms scales
#print axioms gram_sum
#print axioms gram_scaled
#print axioms channel_scaled
end
end E128.L41Base
