import L38FiveWeighted

/-! The finite source of five-root keys. It suffices to enumerate two
internally ordered test pairs drawn from independent root cells. The
sixteen cross-edge patterns of each key are handled by L38FiveWeighted. -/
namespace E128.L38Five
open E128.L27 E128.L28 E128.L29 E128.L30 E128.L33 E128.L33Five E128.L35 E128.Seven Finset
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 100000

attribute [local irreducible] table R9 fingerprint inverse9 rebuild raw E128.L33Five.val
  E128.Eight.permN valid9 fiveDomain owner candidates bits blocks products rowAt

def roots : Finset ℕ :=
  ((blocks.map fun b => (rowAt b.1).2.rkey) ++
   (products.map fun p => (rowAt p.2.1).2.rkey)).toFinset

theorem active_root {k : ℕ} (h : active k = true) : k ∈ roots := by
  have aux {α : Type} (L : List α) (f : α → ℕ)
      (he : (L.filter fun a => decide (k = f a)).isEmpty = false) : k ∈ L.map f := by
    cases hn : L.filter (fun a => decide (k = f a)) with
    | nil => simp [hn] at he
    | cons a t =>
      have ha : a ∈ L.filter (fun z => decide (k = f z)) := by rw [hn]; simp
      obtain ⟨hl,ha'⟩ := List.mem_filter.mp ha
      exact List.mem_map.mpr ⟨a,hl,(of_decide_eq_true ha').symm⟩
  unfold active at h
  have hu : (blocksAt k).isEmpty = false ∨ (productsAt k).isEmpty = false := by
    cases hc : (blocksAt k).isEmpty <;> cases hb : (productsAt k).isEmpty <;>
      simp [hc,hb] at h ⊢
  unfold roots
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  rcases hu with ha|ha
  · exact Or.inl (aux blocks (fun b => (rowAt b.1).2.rkey) ha)
  · exact Or.inr (aux products (fun p => (rowAt p.2.1).2.rkey) ha)

def cells (k : ℕ) : List ℕ :=
  (List.range 32).filter fun c => decide (∀ i j : Fin 5,
    adjC k i j = true → c.testBit i = true → c.testBit j = false)

def apart (a b : ℕ) := (List.range 5).all fun i => !(a.testBit i && b.testBit i)

def pairs (k : ℕ) : List Pair :=
  (cells k).flatMap fun a => (cells k).flatMap fun b =>
    if a ≤ b then
      if apart a b then [(a,b,false),(a,b,true)] else [(a,b,false)]
    else []

def extensions (k : ℕ) : List Sig :=
  (pairs k).flatMap fun p => (pairs k).map fun q => (k,p,q)

def pool : Finset Sig := roots.biUnion fun k => (extensions k).toFinset

theorem cell_bit (m a i : ℕ) (h : i < 5) :
    (cellM 5 a m).testBit i = adjC m i a :=
  bitsToNat_ofFn_testBit (fun j : Fin 5 => adjC m j.val a) ⟨i,h⟩

theorem cell_mem {m : ℕ} (h : free9 m = true) (a : Fin 9) :
    cellM 5 a.val m ∈ cells (m % 2^cC 5) := by
  unfold cells
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (cell_lt m a.val),decide_eq_true ?_⟩
  intro i j he hi
  rw [adjC_mod i.isLt j.isLt] at he
  rw [cell_bit _ _ _ i.isLt] at hi
  rw [cell_bit _ _ _ j.isLt]
  unfold free9 at h
  have hf := of_decide_eq_true h
  have hn : ¬ adjC m j.val a.val = true :=
    hf ⟨j.val,by omega⟩ ⟨i.val,by omega⟩ a ((adjC_comm m j.val i.val).trans he) hi
  exact Bool.eq_false_iff.mpr hn

theorem cell_apart {m : ℕ} (h : free9 m = true) (a b : Fin 9)
    (he : adjC m a.val b.val = true) :
    apart (cellM 5 a.val m) (cellM 5 b.val m) = true := by
  unfold free9 at h
  have hf := of_decide_eq_true h
  unfold apart
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [cell_bit _ _ _ hi',cell_bit _ _ _ hi']
  by_cases hu : adjC m i a.val = true
  · have hn : ¬ adjC m i b.val = true := hf ⟨i,by omega⟩ a b hu he
    simp [hn]
  · simp [hu]

attribute [local irreducible] adjC cellM free9 active apart cells roots

theorem pair_mem {m : ℕ} (h : free9 m = true) (a b : Fin 9)
    (he : sortPair (testPair m a.val b.val) = testPair m a.val b.val) :
    testPair m a.val b.val ∈ pairs (m % 2^cC 5) := by
  have hle : cellM 5 a.val m ≤ cellM 5 b.val m := by
    have hu := congrArg (fun p : Pair => p.1) he
    change min (cellM 5 a.val m) (cellM 5 b.val m) = cellM 5 a.val m at hu
    omega
  unfold pairs testPair
  refine List.mem_flatMap.mpr ⟨_,cell_mem h a,List.mem_flatMap.mpr ⟨_,cell_mem h b,?_⟩⟩
  rw [ite_eq_left hle]
  cases ha : adjC m a.val b.val
  · split <;> simp
  · rw [ite_eq_left (cell_apart h a b ha)]
    simp

theorem raw_ext {m : ℕ} (h : free9 m = true) (hc : sorted (raw m) = raw m) :
    raw m ∈ extensions (raw m).1 := by
  have ha := congrArg (fun s : Sig => s.2.1) hc
  have hb := congrArg (fun s : Sig => s.2.2) hc
  unfold raw at ha hb
  unfold extensions raw
  exact List.mem_flatMap.mpr ⟨_,pair_mem h 5 6 ha,
    List.mem_map.mpr ⟨_,pair_mem h 7 8 hb,rfl⟩⟩

theorem complete {s : Sig} {b : Missing} (ha : active s.1 = true)
    (hs : sorted s = s) (hg : Good s b) : s ∈ pool := by
  apply mem_biUnion.mpr
  refine ⟨s.1,active_root ha,List.mem_toFinset.mpr ?_⟩
  have hv := hg.2.2
  rw [valid9,Bool.and_eq_true] at hv
  have he := hg.2.1
  have hc : sorted (raw (rebuild s b)) = raw (rebuild s b) := by rw [he]; exact hs
  have hu := raw_ext hv.1 hc
  rw [he] at hu
  exact hu

attribute [local irreducible] pool extensions

def byRow (r : ℕ) : Finset Sig :=
  pool.filter fun s => sorted s = s ∧ 0 < (bits r s).card

theorem routed : Routing byRow where
  stored := fun _ _ h => (mem_filter.mp h).2.1
  full := by
    intro s ha hs b hg
    refine mem_filter.mpr ⟨complete ha hs hg,hs,card_pos.mpr ⟨b,?_⟩⟩
    unfold bits
    exact mem_filter.mpr ⟨mem_univ _,hg,rfl⟩

#print axioms active_root
#print axioms raw_ext
#print axioms complete
#print axioms routed
end
end E128.L38Five
