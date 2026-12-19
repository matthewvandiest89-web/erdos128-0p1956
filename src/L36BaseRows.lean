import L36BasePilot
namespace E128.L36Base
open E128.L30 E128.L29
set_option linter.style.longLine false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
def r01 : List ℕ := [12682240, 12749824, 12780544, 14680064, 14712832, 14746624, 14778368, 14779392, 14846976, 14877696]
theorem c01 : r01.all okZero = true := by decide +kernel
def r02 : List ℕ := [14909440, 14910464, 14912512, 14916608, 16910400, 19007552, 19041280, 21137472, 21138432, 21169152]
theorem c02 : r02.all okZero = true := by decide +kernel
def r03 : List ℕ := [21207104, 23201856, 23234624, 23235584, 23266304, 23298048, 23299072, 23300160, 23301120, 23304256]
theorem c03 : r03.all okZero = true := by decide +kernel
def r04 : List ℕ := [23305216, 25232384, 25264128, 25265152, 25267200, 25331776, 25365568, 25397312, 25398272, 25498816]
theorem c04 : r04.all okZero = true := by decide +kernel
def r05 : List ℕ := [25499712, 25561152, 25562176, 25562304, 27329536, 27361280, 27362304, 27364352, 27428928, 27462720]
theorem c05 : r05.all okZero = true := by decide +kernel
def r06 : List ℕ := [27494464, 27495424, 27595968, 27596864, 27629632, 27630592, 27630656, 27658304, 27659328, 27659456]
theorem c06 : r06.all okZero = true := by decide +kernel
def r07 : List ℕ := [27663552, 27691072, 27692032, 27692096, 29392896, 29459456, 29526080, 29527040, 29557760, 29559872]
theorem c07 : r07.all okZero = true := by decide +kernel
def r08 : List ℕ := [29590528, 29592640, 29595712, 29596736, 29660352, 29694016, 29725888, 29726784, 29727808, 29756480]
theorem c08 : r08.all okZero = true := by decide +kernel
def r09 : List ℕ := [29788224, 29789184, 29789248, 29789376, 29793472, 29797824, 29799616, 29819904, 29822016, 29824192]
theorem c09 : r09.all okZero = true := by decide +kernel
def r10 : List ℕ := [29825088, 29826112, 29833280, 31457280, 31490048, 31523840, 31555584, 31556608, 31558656, 31590464]
theorem c10 : r10.all okZero = true := by decide +kernel
def r11 : List ℕ := [31623232, 31624192, 31654912, 31657024, 31686656, 31687680, 31688768, 31689728, 31689792, 31692864]
theorem c11 : r11.all okZero = true := by decide +kernel
def r12 : List ℕ := [31693824, 31693888, 31757504, 31790272, 31791168, 31823040, 31823936, 31824896, 31824960, 31852608]
theorem c12 : r12.all okZero = true := by decide +kernel
def r13 : List ℕ := [31853568, 31853632, 31853760, 31857856, 31885376, 31886336, 31886400, 31886528, 31890624, 31894976]
theorem c13 : r13.all okZero = true := by decide +kernel
def r14 : List ℕ := [31896768, 31917056, 31919168, 31921344, 31922240, 31923264, 31929536, 31930432, 31948800, 31949824]
theorem c14 : r14.all okZero = true := by decide +kernel
def r15 : List ℕ := [31950912, 31951872, 31951936, 31952064, 31954112, 31955008, 31955968, 31956032, 31956160, 31960512]
theorem c15 : r15.all okZero = true := by decide +kernel
def r16 : List ℕ := [31961280, 31962304, 31963200, 31964160, 31964224, 31964352, 31964608, 31965120, 38145088, 40213504]
theorem c16 : r16.all okZero = true := by decide +kernel
def r17 : List ℕ := [42108992, 42142784, 44407808, 44436480, 44469248, 44506248, 46303296, 46337088, 46368832, 46369856]
theorem c17 : r17.all okZero = true := by decide +kernel
def r18 : List ℕ := [46373952, 46505024, 46533696, 46566400, 46566464, 46597120, 46599232, 46603328, 46632000, 46636096]
theorem c18 : r18.all okZero = true := by decide +kernel
def r19 : List ℕ := [46861376, 48602112, 48630784, 48663552, 48694272, 48726016, 48727040, 48729088, 48733184, 48741376]
theorem c19 : r19.all okZero = true := by decide +kernel
def r20 : List ℕ := [50498560, 50529280, 50564096, 52595712, 52626432, 52658176, 52659200, 52661248, 52665344, 52927488]
theorem c20 : r20.all okZero = true := by decide +kernel
def r21 : List ℕ := [54692864, 54723584, 54725696, 54756352, 54757440, 54758464, 54761536, 54762560, 54892608, 54991936]
theorem c21 : r21.all okZero = true := by decide +kernel
def r22 : List ℕ := [55024704, 55249984, 56790016, 56820736, 56852480, 56853504, 56855552, 56859648, 57121792, 57392128]
theorem c22 : r22.all okZero = true := by decide +kernel
def r23 : List ℕ := [57515008, 58786816, 58818560, 58819584, 58821632, 58886208, 58920000, 58922176, 58951744, 58952704]
theorem c23 : r23.all okZero = true := by decide +kernel
def r24 : List ℕ := [58952768, 58954944, 58956992, 59053248, 59086016, 59086912, 59087872, 59087936, 59088064, 59148352]
theorem c24 : r24.all okZero = true := by decide +kernel
def r25 : List ℕ := [59149312, 59149376, 59149504, 59153600, 59182144, 59184264, 59186376, 59214848, 59217088, 59219136]
theorem c25 : r25.all okZero = true := by decide +kernel
def r26 : List ℕ := [59227328, 59640832, 60883968, 60915712, 60916736, 60918784, 61049856, 61185024, 61246464, 61312000]
theorem c26 : r26.all okZero = true := by decide +kernel
def r27 : List ℕ := [61709312, 61737984, 61770752, 62947328, 63013888, 63080512, 63081472, 63112192, 63114304, 63144960]
theorem c27 : r27.all okZero = true := by decide +kernel
def r28 : List ℕ := [63146048, 63147072, 63150144, 63151168, 63281216, 63282240, 63310912, 63342656, 63343616, 63343680]
theorem c28 : r28.all okZero = true := by decide +kernel
def r29 : List ℕ := [63374336, 63376448, 63380544, 63407104, 63408192, 63409216, 63412288, 63413312, 63420480, 63421504]
theorem c29 : r29.all okZero = true := by decide +kernel
def r30 : List ℕ := [63638592, 63740928, 63867904, 63898624, 63900736, 63904832, 65011712, 65044480, 65078272, 65110016]
theorem c30 : r30.all okZero = true := by decide +kernel
def r31 : List ℕ := [65111040, 65113088, 65178624, 65209344, 65241088, 65242112, 65244160, 65248256, 65379328, 65408000]
theorem c31 : r31.all okZero = true := by decide +kernel
def r32 : List ℕ := [65440768, 65471488, 65503232, 65504256, 65506304, 65510400, 65518592, 65780736, 65838080, 65903616]
theorem c32 : r32.all okZero = true := by decide +kernel
def r33 : List ℕ := [65932288, 65965056, 65995776, 66027520, 66028544, 66030592, 66034688, 66042880, 66059264, 71402496]
theorem c33 : r33.all okZero = true := by decide +kernel
def r34 : List ℕ := [79791104, 79922176, 88310784, 89003200, 92441600, 92507136, 92703808, 92769280, 93293568, 96568320]
theorem c34 : r34.all okZero = true := by decide +kernel
def r35 : List ℕ := [96699392, 96961536, 99581952, 107446272, 109283392, 109480960, 109546496, 113738752, 115834880, 117607424]
theorem c35 : r35.all okZero = true := by decide +kernel
def r36 : List ℕ := [117669888, 117670912, 117672000, 117672960, 119767040, 121865216, 123961344, 125927424, 125996032, 126060608]
theorem c36 : r36.all okZero = true := by decide +kernel
def r37 : List ℕ := [126061568, 126258176, 126258240, 126258368, 126291008, 126322752, 126323712, 126323776, 126323904, 126749696]
theorem c37 : r37.all okZero = true := by decide +kernel
def r38 : List ℕ := [126782464, 126848000, 127798272, 128024576, 130056192, 130122752, 130253824, 130515968, 131040256, 132120576]
theorem c38 : r38.all okZero = true := by decide +kernel
def r39 : List ℕ := [132153344, 132218880, 132349952, 132612096, 133136384, 134184960, 159481856, 172362816, 172395584, 184747008]
theorem c39 : r39.all okZero = true := by decide +kernel
def r40 : List ℕ := [184781824, 186844160, 193036288, 251825152, 251887616, 251888640, 251889728, 251890688, 260145152, 266338304]
theorem c40 : r40.all okZero = true := by decide +kernel

def checked : List ℕ := r00 ++ r01 ++ r02 ++ r03 ++ r04 ++ r05 ++ r06 ++ r07 ++ r08 ++ r09 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r15 ++ r16 ++ r17 ++ r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ r34 ++ r35 ++ r36 ++ r37 ++ r38 ++ r39 ++ r40
theorem cover : checked = T8.toList := by decide +kernel
theorem all_checked : checked.all okZero = true := by
  simp only [checked,List.all_append,Bool.and_self,c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40]

attribute [local irreducible] T8 checked localZero low8 restSum twiceFloor
theorem local_eq (m : ℕ) (hm : m ∈ T8.toList) : twiceFloor m = 2*localZero.read m := by
  rw [← cover] at hm
  exact of_decide_eq_true (List.all_eq_true.mp all_checked m hm)

def RestTargets : Prop := ∀ m ∈ T8.toList,
    362880*(low8.read m : ℚ) - (localZero.read m : ℚ) ≤ 100000000000000*restSum m

theorem bounds_of_targets (h : RestTargets) : Bounds8 := by
  apply bounds_of_rest
  intro m hm
  rw [local_eq m hm,Int.cast_mul,Int.cast_ofNat]
  linarith only [h m hm]

#print axioms local_eq
#print axioms bounds_of_targets
end E128.L36Base
