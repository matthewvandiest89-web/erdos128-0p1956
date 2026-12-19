import L38BaseSixMass

/- Actual six-root support. Check each of the 98 source chunks independently. -/
namespace E128.L40Base
open E128.L27 E128.L29 E128.L38Six
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option linter.style.longLine false

def roots6 : List ℕ := [0, 1, 3, 11, 12, 13, 30, 75, 76, 77, 86, 94, 222, 236, 1099, 1100, 1101, 1108, 1109, 1110, 1118, 1182, 1184, 1185, 1187, 1196, 1197, 1246, 1260, 3294, 3296, 3298, 3302, 3308, 3440, 3448, 3576, 7672]

private def permitted (q : ℕ × D2Row) : Bool :=
  if q.1 == 6 then roots6.contains q.2.rkey else true

private theorem rows00_permitted : rows00.all permitted = true := by decide +kernel
private theorem rows01_permitted : rows01.all permitted = true := by decide +kernel
private theorem rows02_permitted : rows02.all permitted = true := by decide +kernel
private theorem rows03_permitted : rows03.all permitted = true := by decide +kernel
private theorem rows04_permitted : rows04.all permitted = true := by decide +kernel
private theorem rows05_permitted : rows05.all permitted = true := by decide +kernel
private theorem rows06_permitted : rows06.all permitted = true := by decide +kernel
private theorem rows07_permitted : rows07.all permitted = true := by decide +kernel
private theorem rows08_permitted : rows08.all permitted = true := by decide +kernel
private theorem rows09_permitted : rows09.all permitted = true := by decide +kernel
private theorem rows10_permitted : rows10.all permitted = true := by decide +kernel
private theorem rows11_permitted : rows11.all permitted = true := by decide +kernel
private theorem rows12_permitted : rows12.all permitted = true := by decide +kernel
private theorem rows13_permitted : rows13.all permitted = true := by decide +kernel
private theorem rows14_permitted : rows14.all permitted = true := by decide +kernel
private theorem rows15_permitted : rows15.all permitted = true := by decide +kernel
private theorem rows16_permitted : rows16.all permitted = true := by decide +kernel
private theorem rows17_permitted : rows17.all permitted = true := by decide +kernel
private theorem rows18_permitted : rows18.all permitted = true := by decide +kernel
private theorem rows19_permitted : rows19.all permitted = true := by decide +kernel
private theorem rows20_permitted : rows20.all permitted = true := by decide +kernel
private theorem rows21_permitted : rows21.all permitted = true := by decide +kernel
private theorem rows22_permitted : rows22.all permitted = true := by decide +kernel
private theorem rows23_permitted : rows23.all permitted = true := by decide +kernel
private theorem rows24_permitted : rows24.all permitted = true := by decide +kernel
private theorem rows25_permitted : rows25.all permitted = true := by decide +kernel
private theorem rows26_permitted : rows26.all permitted = true := by decide +kernel
private theorem rows27_permitted : rows27.all permitted = true := by decide +kernel
private theorem rows28_permitted : rows28.all permitted = true := by decide +kernel
private theorem rows29_permitted : rows29.all permitted = true := by decide +kernel
private theorem rows30_permitted : rows30.all permitted = true := by decide +kernel
private theorem rows31_permitted : rows31.all permitted = true := by decide +kernel
private theorem rows32_permitted : rows32.all permitted = true := by decide +kernel
private theorem rows33_permitted : rows33.all permitted = true := by decide +kernel
private theorem rows34_permitted : rows34.all permitted = true := by decide +kernel
private theorem rows35_permitted : rows35.all permitted = true := by decide +kernel
private theorem rows36_permitted : rows36.all permitted = true := by decide +kernel
private theorem rows37_permitted : rows37.all permitted = true := by decide +kernel
private theorem rows38_permitted : rows38.all permitted = true := by decide +kernel
private theorem rows39_permitted : rows39.all permitted = true := by decide +kernel
private theorem rows40_permitted : rows40.all permitted = true := by decide +kernel
private theorem rows41_permitted : rows41.all permitted = true := by decide +kernel
private theorem rows42_permitted : rows42.all permitted = true := by decide +kernel
private theorem rows43_permitted : rows43.all permitted = true := by decide +kernel
private theorem rows44_permitted : rows44.all permitted = true := by decide +kernel
private theorem rows45_permitted : rows45.all permitted = true := by decide +kernel
private theorem rows46_permitted : rows46.all permitted = true := by decide +kernel
private theorem rows47_permitted : rows47.all permitted = true := by decide +kernel
private theorem rows48_permitted : rows48.all permitted = true := by decide +kernel
private theorem rows49_permitted : rows49.all permitted = true := by decide +kernel
private theorem rows50_permitted : rows50.all permitted = true := by decide +kernel
private theorem rows51_permitted : rows51.all permitted = true := by decide +kernel
private theorem rows52_permitted : rows52.all permitted = true := by decide +kernel
private theorem rows53_permitted : rows53.all permitted = true := by decide +kernel
private theorem rows54_permitted : rows54.all permitted = true := by decide +kernel
private theorem rows55_permitted : rows55.all permitted = true := by decide +kernel
private theorem rows56_permitted : rows56.all permitted = true := by decide +kernel
private theorem rows57_permitted : rows57.all permitted = true := by decide +kernel
private theorem rows58_permitted : rows58.all permitted = true := by decide +kernel
private theorem rows59_permitted : rows59.all permitted = true := by decide +kernel
private theorem rows60_permitted : rows60.all permitted = true := by decide +kernel
private theorem rows61_permitted : rows61.all permitted = true := by decide +kernel
private theorem rows62_permitted : rows62.all permitted = true := by decide +kernel
private theorem rows63_permitted : rows63.all permitted = true := by decide +kernel
private theorem rows64_permitted : rows64.all permitted = true := by decide +kernel
private theorem rows65_permitted : rows65.all permitted = true := by decide +kernel
private theorem rows66_permitted : rows66.all permitted = true := by decide +kernel
private theorem rows67_permitted : rows67.all permitted = true := by decide +kernel
private theorem rows68_permitted : rows68.all permitted = true := by decide +kernel
private theorem rows69_permitted : rows69.all permitted = true := by decide +kernel
private theorem rows70_permitted : rows70.all permitted = true := by decide +kernel
private theorem rows71_permitted : rows71.all permitted = true := by decide +kernel
private theorem rows72_permitted : rows72.all permitted = true := by decide +kernel
private theorem rows73_permitted : rows73.all permitted = true := by decide +kernel
private theorem rows74_permitted : rows74.all permitted = true := by decide +kernel
private theorem rows75_permitted : rows75.all permitted = true := by decide +kernel
private theorem rows76_permitted : rows76.all permitted = true := by decide +kernel
private theorem rows77_permitted : rows77.all permitted = true := by decide +kernel
private theorem rows78_permitted : rows78.all permitted = true := by decide +kernel
private theorem rows79_permitted : rows79.all permitted = true := by decide +kernel
private theorem rows80_permitted : rows80.all permitted = true := by decide +kernel
private theorem rows81_permitted : rows81.all permitted = true := by decide +kernel
private theorem rows82_permitted : rows82.all permitted = true := by decide +kernel
private theorem rows83_permitted : rows83.all permitted = true := by decide +kernel
private theorem rows84_permitted : rows84.all permitted = true := by decide +kernel
private theorem rows85_permitted : rows85.all permitted = true := by decide +kernel
private theorem rows86_permitted : rows86.all permitted = true := by decide +kernel
private theorem rows87_permitted : rows87.all permitted = true := by decide +kernel
private theorem rows88_permitted : rows88.all permitted = true := by decide +kernel
private theorem rows89_permitted : rows89.all permitted = true := by decide +kernel
private theorem rows90_permitted : rows90.all permitted = true := by decide +kernel
private theorem rows91_permitted : rows91.all permitted = true := by decide +kernel
private theorem rows92_permitted : rows92.all permitted = true := by decide +kernel
private theorem rows93_permitted : rows93.all permitted = true := by decide +kernel
private theorem rows94_permitted : rows94.all permitted = true := by decide +kernel
private theorem rows95_permitted : rows95.all permitted = true := by decide +kernel
private theorem rows96_permitted : rows96.all permitted = true := by decide +kernel
private theorem rows97_permitted : rows97.all permitted = true := by decide +kernel

attribute [local irreducible] roots6 cutRows rows220b sq220b permitted

theorem rows_permitted : rows220b.all permitted = true := by
  simp only [rows220b,List.all_append,Bool.and_self,rows00_permitted, rows01_permitted, rows02_permitted, rows03_permitted, rows04_permitted, rows05_permitted, rows06_permitted, rows07_permitted, rows08_permitted, rows09_permitted, rows10_permitted, rows11_permitted, rows12_permitted, rows13_permitted, rows14_permitted, rows15_permitted, rows16_permitted, rows17_permitted, rows18_permitted, rows19_permitted, rows20_permitted, rows21_permitted, rows22_permitted, rows23_permitted, rows24_permitted, rows25_permitted, rows26_permitted, rows27_permitted, rows28_permitted, rows29_permitted, rows30_permitted, rows31_permitted, rows32_permitted, rows33_permitted, rows34_permitted, rows35_permitted, rows36_permitted, rows37_permitted, rows38_permitted, rows39_permitted, rows40_permitted, rows41_permitted, rows42_permitted, rows43_permitted, rows44_permitted, rows45_permitted, rows46_permitted, rows47_permitted, rows48_permitted, rows49_permitted, rows50_permitted, rows51_permitted, rows52_permitted, rows53_permitted, rows54_permitted, rows55_permitted, rows56_permitted, rows57_permitted, rows58_permitted, rows59_permitted, rows60_permitted, rows61_permitted, rows62_permitted, rows63_permitted, rows64_permitted, rows65_permitted, rows66_permitted, rows67_permitted, rows68_permitted, rows69_permitted, rows70_permitted, rows71_permitted, rows72_permitted, rows73_permitted, rows74_permitted, rows75_permitted, rows76_permitted, rows77_permitted, rows78_permitted, rows79_permitted, rows80_permitted, rows81_permitted, rows82_permitted, rows83_permitted, rows84_permitted, rows85_permitted, rows86_permitted, rows87_permitted, rows88_permitted, rows89_permitted, rows90_permitted, rows91_permitted, rows92_permitted, rows93_permitted, rows94_permitted, rows95_permitted, rows96_permitted, rows97_permitted]

theorem square_roots : sqList.all (fun s => roots6.contains s.2.2.1) = true := by
  decide +kernel

theorem cut_root {k : ℕ} {q : ℕ × D2Row} (hq : q ∈ cuts k) : k ∈ roots6 := by
  obtain ⟨hl,he⟩ := List.mem_filter.mp hq
  have hn : q.1 = 6 := of_decide_eq_true (List.all_eq_true.mp sizes q hl)
  unfold cutList cutRows at hl
  have hc : q ∈ rows220b := (List.mem_filter.mp (List.mem_filter.mp hl).1).1
  have hp := List.all_eq_true.mp rows_permitted q hc
  unfold permitted at hp
  rw [hn,beq_self_eq_true,ite_eq_left (show true = true from rfl)] at hp
  rw [eq_of_beq he]
  exact List.contains_iff_mem.mp hp

theorem square_root {k : ℕ} {s : E128.L30.Sq} (hs : s ∈ blocks k) : k ∈ roots6 := by
  obtain ⟨hl,he⟩ := List.mem_filter.mp hs
  rw [eq_of_beq he]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp square_roots s hl)

attribute [local irreducible] cuts blocks cutList sqList
theorem unsupported {s : Sig} (h : s.1 ∉ roots6) : channels s = 0 := by
  have hc : cuts s.1 = [] := by
    cases he : cuts s.1 with
    | nil => rfl
    | cons x l =>
      have hx : x ∈ cuts s.1 := by rw [he]; simp
      exact False.elim (h (cut_root hx))
  have hs : blocks s.1 = [] := by
    cases he : blocks s.1 with
    | nil => rfl
    | cons x l =>
      have hx : x ∈ blocks s.1 := by rw [he]; simp
      exact False.elim (h (square_root hx))
  simp [channels,hc,hs]

#print axioms rows_permitted
#print axioms square_roots
#print axioms unsupported
end
end E128.L40Base
