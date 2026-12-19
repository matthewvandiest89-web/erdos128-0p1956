import L33TopCode
/-! Uncompiled candidate for the root support checks. Each finite test is
    over one declaration from L27Data or L29SqData. No global double filter
    is evaluated, and the proof uses the kernel for every finite check. -/
namespace E128.L36Top
open E128.L27 E128.L29 E128.L33Top
noncomputable section
set_option maxHeartbeats 170000
set_option maxRecDepth 100000

def roots : List ℕ := [
  94, 222, 236, 1099, 1101, 1109, 1110, 1118, 1182, 1187, 1196, 1197, 1246, 1260,
  3294, 3296, 3298, 3302, 3308, 3440, 3448, 3576, 7672, 33867, 33868, 33869, 33876,
  33877, 33878, 33886, 33942, 33950, 33953, 33955, 33956, 33957, 33964, 33965,
  34014, 34028, 34224, 34225, 34227, 35038, 35040, 35042, 35046, 35052, 35128,
  35184, 35185, 35192, 35320, 36062, 36064, 36066, 36068, 36070, 36076, 36208,
  36216, 36272, 36274, 36280, 36344, 39416, 40440, 101598, 101600, 101602, 101606,
  101612, 101688, 101736, 101740, 101744, 101752, 101880, 102998, 103864, 103928,
  103940, 103948, 104020, 104096, 104104, 104108, 105976, 106208, 237048, 237168]

private def cutOK (q : ℕ × D2Row) : Bool :=
  if q.1 == 7 then roots.contains q.2.rkey else true

private def blockOK (s : ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ))) : Bool :=
  if s.1 == 7 then roots.contains s.2.2.1 else true

private theorem rows00_roots : rows00.all cutOK = true := by decide +kernel
private theorem rows01_roots : rows01.all cutOK = true := by decide +kernel
private theorem rows02_roots : rows02.all cutOK = true := by decide +kernel
private theorem rows03_roots : rows03.all cutOK = true := by decide +kernel
private theorem rows04_roots : rows04.all cutOK = true := by decide +kernel
private theorem rows05_roots : rows05.all cutOK = true := by decide +kernel
private theorem rows06_roots : rows06.all cutOK = true := by decide +kernel
private theorem rows07_roots : rows07.all cutOK = true := by decide +kernel
private theorem rows08_roots : rows08.all cutOK = true := by decide +kernel
private theorem rows09_roots : rows09.all cutOK = true := by decide +kernel
private theorem rows10_roots : rows10.all cutOK = true := by decide +kernel
private theorem rows11_roots : rows11.all cutOK = true := by decide +kernel
private theorem rows12_roots : rows12.all cutOK = true := by decide +kernel
private theorem rows13_roots : rows13.all cutOK = true := by decide +kernel
private theorem rows14_roots : rows14.all cutOK = true := by decide +kernel
private theorem rows15_roots : rows15.all cutOK = true := by decide +kernel
private theorem rows16_roots : rows16.all cutOK = true := by decide +kernel
private theorem rows17_roots : rows17.all cutOK = true := by decide +kernel
private theorem rows18_roots : rows18.all cutOK = true := by decide +kernel
private theorem rows19_roots : rows19.all cutOK = true := by decide +kernel
private theorem rows20_roots : rows20.all cutOK = true := by decide +kernel
private theorem rows21_roots : rows21.all cutOK = true := by decide +kernel
private theorem rows22_roots : rows22.all cutOK = true := by decide +kernel
private theorem rows23_roots : rows23.all cutOK = true := by decide +kernel
private theorem rows24_roots : rows24.all cutOK = true := by decide +kernel
private theorem rows25_roots : rows25.all cutOK = true := by decide +kernel
private theorem rows26_roots : rows26.all cutOK = true := by decide +kernel
private theorem rows27_roots : rows27.all cutOK = true := by decide +kernel
private theorem rows28_roots : rows28.all cutOK = true := by decide +kernel
private theorem rows29_roots : rows29.all cutOK = true := by decide +kernel
private theorem rows30_roots : rows30.all cutOK = true := by decide +kernel
private theorem rows31_roots : rows31.all cutOK = true := by decide +kernel
private theorem rows32_roots : rows32.all cutOK = true := by decide +kernel
private theorem rows33_roots : rows33.all cutOK = true := by decide +kernel
private theorem rows34_roots : rows34.all cutOK = true := by decide +kernel
private theorem rows35_roots : rows35.all cutOK = true := by decide +kernel
private theorem rows36_roots : rows36.all cutOK = true := by decide +kernel
private theorem rows37_roots : rows37.all cutOK = true := by decide +kernel
private theorem rows38_roots : rows38.all cutOK = true := by decide +kernel
private theorem rows39_roots : rows39.all cutOK = true := by decide +kernel
private theorem rows40_roots : rows40.all cutOK = true := by decide +kernel
private theorem rows41_roots : rows41.all cutOK = true := by decide +kernel
private theorem rows42_roots : rows42.all cutOK = true := by decide +kernel
private theorem rows43_roots : rows43.all cutOK = true := by decide +kernel
private theorem rows44_roots : rows44.all cutOK = true := by decide +kernel
private theorem rows45_roots : rows45.all cutOK = true := by decide +kernel
private theorem rows46_roots : rows46.all cutOK = true := by decide +kernel
private theorem rows47_roots : rows47.all cutOK = true := by decide +kernel
private theorem rows48_roots : rows48.all cutOK = true := by decide +kernel
private theorem rows49_roots : rows49.all cutOK = true := by decide +kernel
private theorem rows50_roots : rows50.all cutOK = true := by decide +kernel
private theorem rows51_roots : rows51.all cutOK = true := by decide +kernel
private theorem rows52_roots : rows52.all cutOK = true := by decide +kernel
private theorem rows53_roots : rows53.all cutOK = true := by decide +kernel
private theorem rows54_roots : rows54.all cutOK = true := by decide +kernel
private theorem rows55_roots : rows55.all cutOK = true := by decide +kernel
private theorem rows56_roots : rows56.all cutOK = true := by decide +kernel
private theorem rows57_roots : rows57.all cutOK = true := by decide +kernel
private theorem rows58_roots : rows58.all cutOK = true := by decide +kernel
private theorem rows59_roots : rows59.all cutOK = true := by decide +kernel
private theorem rows60_roots : rows60.all cutOK = true := by decide +kernel
private theorem rows61_roots : rows61.all cutOK = true := by decide +kernel
private theorem rows62_roots : rows62.all cutOK = true := by decide +kernel
private theorem rows63_roots : rows63.all cutOK = true := by decide +kernel
private theorem rows64_roots : rows64.all cutOK = true := by decide +kernel
private theorem rows65_roots : rows65.all cutOK = true := by decide +kernel
private theorem rows66_roots : rows66.all cutOK = true := by decide +kernel
private theorem rows67_roots : rows67.all cutOK = true := by decide +kernel
private theorem rows68_roots : rows68.all cutOK = true := by decide +kernel
private theorem rows69_roots : rows69.all cutOK = true := by decide +kernel
private theorem rows70_roots : rows70.all cutOK = true := by decide +kernel
private theorem rows71_roots : rows71.all cutOK = true := by decide +kernel
private theorem rows72_roots : rows72.all cutOK = true := by decide +kernel
private theorem rows73_roots : rows73.all cutOK = true := by decide +kernel
private theorem rows74_roots : rows74.all cutOK = true := by decide +kernel
private theorem rows75_roots : rows75.all cutOK = true := by decide +kernel
private theorem rows76_roots : rows76.all cutOK = true := by decide +kernel
private theorem rows77_roots : rows77.all cutOK = true := by decide +kernel
private theorem rows78_roots : rows78.all cutOK = true := by decide +kernel
private theorem rows79_roots : rows79.all cutOK = true := by decide +kernel
private theorem rows80_roots : rows80.all cutOK = true := by decide +kernel
private theorem rows81_roots : rows81.all cutOK = true := by decide +kernel
private theorem rows82_roots : rows82.all cutOK = true := by decide +kernel
private theorem rows83_roots : rows83.all cutOK = true := by decide +kernel
private theorem rows84_roots : rows84.all cutOK = true := by decide +kernel
private theorem rows85_roots : rows85.all cutOK = true := by decide +kernel
private theorem rows86_roots : rows86.all cutOK = true := by decide +kernel
private theorem rows87_roots : rows87.all cutOK = true := by decide +kernel
private theorem rows88_roots : rows88.all cutOK = true := by decide +kernel
private theorem rows89_roots : rows89.all cutOK = true := by decide +kernel
private theorem rows90_roots : rows90.all cutOK = true := by decide +kernel
private theorem rows91_roots : rows91.all cutOK = true := by decide +kernel
private theorem rows92_roots : rows92.all cutOK = true := by decide +kernel
private theorem rows93_roots : rows93.all cutOK = true := by decide +kernel
private theorem rows94_roots : rows94.all cutOK = true := by decide +kernel
private theorem rows95_roots : rows95.all cutOK = true := by decide +kernel
private theorem rows96_roots : rows96.all cutOK = true := by decide +kernel
private theorem rows97_roots : rows97.all cutOK = true := by decide +kernel

private theorem sq00_roots : sq00.all blockOK = true := by decide +kernel
private theorem sq01_roots : sq01.all blockOK = true := by decide +kernel
private theorem sq02_roots : sq02.all blockOK = true := by decide +kernel
private theorem sq03_roots : sq03.all blockOK = true := by decide +kernel
private theorem sq04_roots : sq04.all blockOK = true := by decide +kernel
private theorem sq05_roots : sq05.all blockOK = true := by decide +kernel
private theorem sq06_roots : sq06.all blockOK = true := by decide +kernel
private theorem sq07_roots : sq07.all blockOK = true := by decide +kernel
private theorem sq08_roots : sq08.all blockOK = true := by decide +kernel
private theorem sq09_roots : sq09.all blockOK = true := by decide +kernel
private theorem sq10_roots : sq10.all blockOK = true := by decide +kernel
private theorem sq11_roots : sq11.all blockOK = true := by decide +kernel
private theorem sq12_roots : sq12.all blockOK = true := by decide +kernel
private theorem sq13_roots : sq13.all blockOK = true := by decide +kernel
private theorem sq14_roots : sq14.all blockOK = true := by decide +kernel
private theorem sq15_roots : sq15.all blockOK = true := by decide +kernel
private theorem sq16_roots : sq16.all blockOK = true := by decide +kernel
private theorem sq17_roots : sq17.all blockOK = true := by decide +kernel
private theorem sq18_roots : sq18.all blockOK = true := by decide +kernel
private theorem sq19_roots : sq19.all blockOK = true := by decide +kernel
private theorem sq20_roots : sq20.all blockOK = true := by decide +kernel
private theorem sq21_roots : sq21.all blockOK = true := by decide +kernel
private theorem sq22_roots : sq22.all blockOK = true := by decide +kernel
private theorem sq23_roots : sq23.all blockOK = true := by decide +kernel
private theorem sq24_roots : sq24.all blockOK = true := by decide +kernel
private theorem sq25_roots : sq25.all blockOK = true := by decide +kernel

attribute [local irreducible] roots cutRows rows220b sq220b cutOK blockOK

set_option maxHeartbeats 450000 in
private theorem all_cuts : rows220b.all cutOK = true := by
  simp only [rows220b, List.all_append, Bool.and_self,
    rows00_roots, rows01_roots, rows02_roots, rows03_roots, rows04_roots, rows05_roots,
    rows06_roots, rows07_roots, rows08_roots, rows09_roots, rows10_roots, rows11_roots,
    rows12_roots, rows13_roots, rows14_roots, rows15_roots, rows16_roots, rows17_roots,
    rows18_roots, rows19_roots, rows20_roots, rows21_roots, rows22_roots, rows23_roots,
    rows24_roots, rows25_roots, rows26_roots, rows27_roots, rows28_roots, rows29_roots,
    rows30_roots, rows31_roots, rows32_roots, rows33_roots, rows34_roots, rows35_roots,
    rows36_roots, rows37_roots, rows38_roots, rows39_roots, rows40_roots, rows41_roots,
    rows42_roots, rows43_roots, rows44_roots, rows45_roots, rows46_roots, rows47_roots,
    rows48_roots, rows49_roots, rows50_roots, rows51_roots, rows52_roots, rows53_roots,
    rows54_roots, rows55_roots, rows56_roots, rows57_roots, rows58_roots, rows59_roots,
    rows60_roots, rows61_roots, rows62_roots, rows63_roots, rows64_roots, rows65_roots,
    rows66_roots, rows67_roots, rows68_roots, rows69_roots, rows70_roots, rows71_roots,
    rows72_roots, rows73_roots, rows74_roots, rows75_roots, rows76_roots, rows77_roots,
    rows78_roots, rows79_roots, rows80_roots, rows81_roots, rows82_roots, rows83_roots,
    rows84_roots, rows85_roots, rows86_roots, rows87_roots, rows88_roots, rows89_roots,
    rows90_roots, rows91_roots, rows92_roots, rows93_roots, rows94_roots, rows95_roots,
    rows96_roots, rows97_roots]

private theorem all_squares : sq220b.all blockOK = true := by
  simp only [sq220b, List.all_append, Bool.and_self,
    sq00_roots, sq01_roots, sq02_roots, sq03_roots, sq04_roots, sq05_roots,
    sq06_roots, sq07_roots, sq08_roots, sq09_roots, sq10_roots, sq11_roots,
    sq12_roots, sq13_roots, sq14_roots, sq15_roots, sq16_roots, sq17_roots,
    sq18_roots, sq19_roots, sq20_roots, sq21_roots, sq22_roots, sq23_roots,
    sq24_roots, sq25_roots]

theorem cutRoots :
    (cutRows.filter fun q => q.1 == 7).all (fun q => roots.contains q.2.rkey) = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨hm,h7⟩ := List.mem_filter.mp hq
  unfold cutRows at hm
  have hc := List.all_eq_true.mp all_cuts q (List.mem_filter.mp hm).1
  unfold cutOK at hc
  rw [ite_eq_left h7] at hc
  exact hc

theorem blockRoots :
    (sq220b.filter fun s => s.1 == 7).all (fun s => roots.contains s.2.2.1) = true := by
  refine List.all_eq_true.mpr fun s hs => ?_
  obtain ⟨hm,h7⟩ := List.mem_filter.mp hs
  have hc := List.all_eq_true.mp all_squares s hm
  unfold blockOK at hc
  rw [ite_eq_left h7] at hc
  exact hc

theorem active_root {k : ℕ} (h : active k = true) : k ∈ roots := by
  have aux {α : Type} (L : List α) (f : α → ℕ)
      (hm : L.all (fun a => roots.contains (f a)) = true)
      (he : (L.filter fun a => k == f a).isEmpty = false) : k ∈ roots := by
    cases hn : L.filter (fun a => k == f a) with
    | nil => simp [hn] at he
    | cons a t =>
      have ha : a ∈ L.filter (fun z => k == f z) := by rw [hn]; simp
      obtain ⟨hl,ha'⟩ := List.mem_filter.mp ha
      rw [eq_of_beq ha']
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hm _ hl)
  unfold active at h
  have hu : (cuts k).isEmpty = false ∨ (blocks k).isEmpty = false := by
    cases hc : (cuts k).isEmpty <;> cases hb : (blocks k).isEmpty <;> simp [hc,hb] at h ⊢
  rcases hu with h|h
  · unfold cuts at h
    exact aux (α := ℕ × D2Row) (cutRows.filter fun q : ℕ × D2Row => q.1 == 7)
      (fun q => q.2.rkey) cutRoots h
  · unfold blocks at h
    exact aux (α := ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ)))
      (sq220b.filter fun q : ℕ × ℕ × ℕ × List (ℚ × List (ℕ × ℚ)) => q.1 == 7)
      (fun q => q.2.2.1) blockRoots h

#print axioms cutRoots
#print axioms blockRoots
#print axioms active_root
end
end E128.L36Top
