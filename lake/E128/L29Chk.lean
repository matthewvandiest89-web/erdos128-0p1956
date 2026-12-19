import E128.L29ChkB
import E128.L29ChkC
import E128.L29SqData

/-!
# Phase 29 (note 216L): the data side conditions of `L29Fam`

* `blkOK_true`: every PSD block of phase 27 belongs to a row on at most five roots (so that its four
  test vertices fit into nine labels);
* `prodOK_true`: the two rows of every product have the same number of roots and the **same root
  key** (this closes the caveat of note 214L §2, where the same-key condition was checked only by the
  Python converter), at most five roots, and `μ ≥ 0` (from `E128.L27.prods_ok`);
* `sq220b_ok'`: every square fits into nine labels and has multipliers `≥ 0`.

The kernel checks themselves (`blkOK2_true`, `prodOK2_true`) run on `lowKeys` (`L29Keys`), which is
tied to `rows220b` chunk by chunk.
-/

namespace E128.L29

open E128.L27 (D2Row rows220b blk220b prods)

theorem dflt_key : keyOf dflt = (0, 0) := rfl

theorem keyOf_fst (q : ℕ × D2Row) : (keyOf q).1 = q.1 := rfl

theorem keyOf_snd (q : ℕ × D2Row) : (keyOf q).2 = q.2.rkey := rfl

/-- A row from index 10200 on: its number of roots and root key are read off `lowKeys`. -/
theorem rowAt_low {i : ℕ} (h1 : 10200 ≤ i) (h2 : i - 10200 < lowKeys.length) :
    i < rows220b.length ∧ keyOf (rowAt i) = lowKeys.getD (i - 10200) (0, 0) := by
  have hB : lowKeys.length = rowsB.length := by rw [← rowsB_keys, List.length_map]
  have hlen : rows220b.length = 10200 + rowsB.length := by
    rw [rows220b_split, List.length_append, rowsA_length]
  refine ⟨by omega, ?_⟩
  rw [← rowsB_keys, ← dflt_key, List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]
  refine congrArg keyOf ?_
  unfold rowAt
  rw [List.getD_eq_getElem?_getD, rows220b_split, List.getElem?_append_right (by rw [rowsA_length]; omega),
    rowsA_length]

theorem blkOK_true : blkOK = true := by
  unfold blkOK
  rw [List.all_eq_true]
  intro b hb
  have h := List.all_eq_true.1 blkOK2_true b hb
  simp only [blkP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hlt, hk⟩ := rowAt_low h1 h2
  have hR : (rowAt b.1).1 = (lowKeys.getD (b.1 - 10200) (0, 0)).1 := by rw [← keyOf_fst, hk]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlt, by omega⟩

theorem prodOK_true : prodOK = true := by
  unfold prodOK
  rw [List.all_eq_true]
  intro pr hpr
  have h := List.all_eq_true.1 prodOK2_true pr hpr
  simp only [prodP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, heq⟩, h5⟩ := h
  have hmu := List.all_eq_true.1 E128.L27.prods_ok pr hpr
  simp only [decide_eq_true_eq] at hmu
  obtain ⟨hlt1, hk1⟩ := rowAt_low h1 h2
  obtain ⟨hlt2, hk2⟩ := rowAt_low h3 h4
  rw [← hk1, ← hk2] at heq
  rw [← hk1, keyOf_fst] at h5
  have hR : (rowAt pr.2.1).1 = (rowAt pr.2.2).1 := by rw [← keyOf_fst, heq, keyOf_fst]
  have hkey : (rowAt pr.2.1).2.rkey = (rowAt pr.2.2).2.rkey := by rw [← keyOf_snd, heq, keyOf_snd]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hlt1, hlt2⟩, hR⟩, h5⟩, hkey⟩, hmu⟩

theorem sq220b_ok' : sqOK sq220b = true := by
  unfold sqOK; exact sq220b_ok

end E128.L29
