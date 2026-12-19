import L36TopRoute
import L37Roots
/-! Global source enumeration for the Top certificate. A hit is routed
    by its class invariant. No per-row enumeration of permutations. -/
namespace E128.L36Top
open E128.L29 E128.L30 E128.L33 E128.L33Top E128.L35 E128.L28 E128.Seven Finset
open E128.Eight (I7 indepB)
noncomputable section
set_option maxHeartbeats 170000
set_option maxRecDepth 100000

attribute [local irreducible] table R9 fingerprint inverse9 signature rebuild raw value
  E128.Eight.permN valid9 topDomain autCount cutRows sq220b roots

def apart (a b : ℕ) := (List.range 7).all fun i => !(a.testBit i && b.testBit i)

def extensions (k : ℕ) : List Sig :=
  let cells := I7 k
  cells.flatMap fun a => cells.flatMap fun b =>
    if a ≤ b then
      if apart a b then [(k,a,b,false),(k,a,b,true)] else [(k,a,b,false)]
    else []

theorem cell_bit (m a i : ℕ) (h : i < 7) :
    (cellM 7 a m).testBit i = adjC m i a :=
  bitsToNat_ofFn_testBit (fun j : Fin 7 => adjC m j.val a) ⟨i,h⟩

theorem cell_mem {m : ℕ} (h : free9 m = true) (a : Fin 9) :
    cellM 7 a.val m ∈ I7 (m % 2^cC 7) := by
  unfold I7
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, (indepB_iff_all _ _).mpr ?_⟩
  · unfold cellM
    refine lt_of_lt_of_eq (E128.Six.bitsToNat_lt _) ?_
    rw [List.length_map,List.length_finRange]
    rfl
  · intro i j hij hj he hi
    have hi' := lt_trans hij hj
    rw [adjC_mod hi' hj] at he
    rw [cell_bit _ _ _ hi'] at hi
    rw [cell_bit _ _ _ hj]
    unfold free9 at h
    have hf := of_decide_eq_true h
    have hn : ¬ adjC m j a.val = true :=
      hf ⟨j,by omega⟩ ⟨i,by omega⟩ a ((adjC_comm m j i).trans he) hi
    exact Bool.eq_false_iff.mpr hn

theorem cell_apart {m : ℕ} (h : free9 m = true) (he : adjC m 7 8 = true) :
    apart (cellM 7 7 m) (cellM 7 8 m) = true := by
  unfold free9 at h
  have hf := of_decide_eq_true h
  unfold apart
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [cell_bit _ _ _ hi',cell_bit _ _ _ hi']
  by_cases hu : adjC m i 7 = true
  · have hn : ¬ adjC m i 8 = true := hf ⟨i,by omega⟩ 7 8 hu he
    simp [hn]
  · simp [hu]

attribute [local irreducible] adjC cellM free9 I7 active apart

theorem raw_ext {m : ℕ} (h : free9 m = true) (hc : canon (raw m) = raw m) :
    raw m ∈ extensions (raw m).1 := by
  have ha : cellM 7 7 m ∈ I7 (m % 2^cC 7) := cell_mem h 7
  have hb : cellM 7 8 m ∈ I7 (m % 2^cC 7) := cell_mem h 8
  have hle : cellM 7 7 m ≤ cellM 7 8 m := by
    have ht := congrArg (fun s : Sig => s.2.1) hc
    unfold raw at ht
    change min (cellM 7 7 m) (cellM 7 8 m) = cellM 7 7 m at ht
    omega
  unfold raw extensions
  refine List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hb,?_⟩⟩
  rw [ite_eq_left hle]
  cases he : adjC m 7 8
  · split <;> simp
  · rw [ite_eq_left (cell_apart h he)]
    simp

def pool : Finset Sig := (roots.flatMap extensions).toFinset

theorem complete {s : Sig} (ha : active s.1 = true) (hg : Good s) : s ∈ pool := by
  apply List.mem_toFinset.mpr
  refine List.mem_flatMap.mpr ⟨s.1,active_root ha,?_⟩
  have hv := hg.2.2
  rw [valid9,Bool.and_eq_true] at hv
  have he := hg.2.1
  have hc : canon (raw (rebuild s)) = raw (rebuild s) := by rw [he]; exact hg.1
  have hu := raw_ext hv.1 hc
  rw [he] at hu
  exact hu

attribute [local irreducible] pool owner extensions

def byRow (r : ℕ) : Finset Sig :=
  pool.filter fun s => canon s = s ∧ raw (rebuild s) = s ∧
    valid9 (rebuild s) = true ∧ owner s = r

theorem routed : Routing byRow where
  stored := by
    intro r s hs
    obtain ⟨_,hc,he,hv,hr⟩ := Finset.mem_filter.mp hs
    exact ⟨⟨hc,he,hv⟩,hr⟩
  full := by
    intro s ha hg
    exact Finset.mem_filter.mpr ⟨complete ha hg,hg.1,hg.2.1,hg.2.2,rfl⟩

#print axioms active_root
#print axioms complete
#print axioms routed
end
end E128.L36Top
