import L46OddProject

namespace E128.L83Chart.K36274
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

open E128.L42Cut (Entry selected)
open E128.L46Odd.Data

private theorem select_add (k : ℕ) (u v : List Entry) :
    selected k (u ++ v) = selected k u ++ selected k v := by
  simp only [selected,List.filter_append]

private theorem select_12 : selected 36274 part7_12 = [] := by rfl
def hits_13 : List Entry := [
  ⟨36274,295147905248072434267,1,2909776934029110500000000000000000,-46167759690352030000000000000000,6902992582642695000000000000000000,80070770632953182400000⟩,
  ⟨36274,1329229263746215072807357971645399313,1,2910633107628955500000000000000000,17450711015110085000000,5404022880321045000000000000000000,59273297015360326700000⟩,
  ⟨36274,131679,1,2919664830846602500000000000000000,-70201100942479050000000000000000,3509043007171110000000000000000000,85101557632563038000000⟩]
private theorem select_13 : selected 36274 part7_13 = hits_13 := by rfl
def hits_14 : List Entry := [
  ⟨36274,5212658496302247942171696910434894,-1,2910633107628955500000000000000000,-17450711015110085000000,5404022880321045000000000000000000,59434270160833493200000⟩]
private theorem select_14 : selected 36274 part7_14 = hits_14 := by rfl
private theorem select_15 : selected 36274 part7_15 = [] := by rfl
def hits_16 : List Entry := [
  ⟨36274,1329229263746215072807357971645399313,-1,2910858867320371500000000000000000,48775311679027150000000000000000,6377510674556725000000000000000000,51216400649747419500000⟩,
  ⟨36274,1334440575363754578255507930805895946,-1,2909518135060013500000000000000000,45545006033454340000000000000000,7037219954168375000000000000000000,45616220805816251300000⟩]
private theorem select_16 : selected 36274 part7_16 = hits_16 := by rfl
private theorem select_17 : selected 36274 part7_17 = [] := by rfl
def hits_18 : List Entry := [
  ⟨36274,5192376087906286231565866100785155,1,2919884038177738500000000000000000,-4964258171202829000000,2341919993162656000000000000000000,78711675210664262100000⟩,
  ⟨36274,20361637770906820047182028079875,1,2919884038177738500000000000000000,-4964258171202829000000,2341919993162656000000000000000000,78711675210664158000000⟩,
  ⟨36274,1329249546154611034517963802455049052,-1,2919884038177738500000000000000000,4964258171202829000000,2341919993162656000000000000000000,78995794077470014200000⟩]
private theorem select_18 : selected 36274 part7_18 = hits_18 := by rfl
def hits_19 : List Entry := [
  ⟨36274,1267650600228229402669229277525,1,2912393338541684000000000000000000,-8414102747877905000000,4632455444097900000000000000000000,66032449140152700200000⟩,
  ⟨36274,1267650600228229683044694425685,1,2912393338541684000000000000000000,-8414102747877905000000,4632455444097900000000000000000000,66032449140152613500000⟩]
private theorem select_19 : selected 36274 part7_19 = hits_19 := by rfl
private theorem select_20 : selected 36274 part7_20 = [] := by rfl
private theorem select_21 : selected 36274 part7_21 = [] := by rfl
def hits_22 : List Entry := [
  ⟨36274,1334421560604746413929482486527754332,-1,2919884038177738500000000000000000,4964258171202829000000,2341919993162656000000000000000000,78995794077470638700000⟩]
private theorem select_22 : selected 36274 part7_22 = hits_22 := by rfl
private theorem select_23 : selected 36274 part7_23 = [] := by rfl
private theorem select_24 : selected 36274 part7_24 = [] := by rfl
private theorem select_25 : selected 36274 part7_25 = [] := by rfl
def hits_26 : List Entry := [
  ⟨36274,20361637770906820047182028079875,0,2919653861472709500000000000000000,34979508292754980000000000000000,2941928879406699000000000000000000,68317051495731494200000⟩,
  ⟨36274,5192376087906286231565866100785155,0,2919653861472709500000000000000000,34979508292754980000000000000000,2941928879406699000000000000000000,68317051495731884500000⟩,
  ⟨36274,1329249546154611034517963802455049052,0,2919653861472709500000000000000000,-34979508292754980000000000000000,2941928879406699000000000000000000,68317051495731875900000⟩]
private theorem select_26 : selected 36274 part7_26 = hits_26 := by rfl
def hits_27 : List Entry := [
  ⟨36274,1334440654591917092519846623861408522,-1,2912393338541684000000000000000000,8414102747877905000000,4632455444097900000000000000000000,66232289917788119600000⟩]
private theorem select_27 : selected 36274 part7_27 = hits_27 := by rfl
private theorem select_28 : selected 36274 part7_28 = [] := by rfl
private theorem select_29 : selected 36274 part7_29 = [] := by rfl
private theorem select_30 : selected 36274 part7_30 = [] := by rfl
private theorem select_31 : selected 36274 part7_31 = [] := by rfl
def hits_32 : List Entry := [
  ⟨36274,131679,1,2919375001689760000000000000000000,-69491319840257500000000000000000,3576578100582626500000000000000000,85413645215086132800000⟩,
  ⟨36274,5192376087906286231565866100785155,1,2920133919727145500000000000000000,-543532233110433000000,2284480485392848500000000000000000,78443897076259667300000⟩,
  ⟨36274,20361637770906820047182028079875,1,2920133919727145500000000000000000,-543532233110433000000,2284480485392848500000000000000000,78443897076259910100000⟩]
private theorem select_32 : selected 36274 part7_32 = hits_32 := by rfl
private theorem select_33 : selected 36274 part7_33 = [] := by rfl
def hits_34 : List Entry := [
  ⟨36274,131679,1,2919675667908020500000000000000000,-70227645166506200000000000000000,3506542717332514000000000000000000,85089396640649038500000⟩]
private theorem select_34 : selected 36274 part7_34 = hits_34 := by rfl
private theorem select_35 : selected 36274 part7_35 = [] := by rfl
def hits_36 : List Entry := [
  ⟨36274,1267650600228229402669229277525,1,2911816922303450500000000000000000,-3924811864397526000000,4871722660619620500000000000000000,66577012239946945600000⟩,
  ⟨36274,1267650600228229683044694425685,1,2911816922303450500000000000000000,-3924811864397526000000,4871722660619620500000000000000000,66577012239946954300000⟩]
private theorem select_36 : selected 36274 part7_36 = hits_36 := by rfl
private theorem select_37 : selected 36274 part7_37 = [] := by rfl
private theorem select_38 : selected 36274 part7_38 = [] := by rfl
private theorem select_39 : selected 36274 part7_39 = [] := by rfl
private theorem select_40 : selected 36274 part7_40 = [] := by rfl
private theorem select_41 : selected 36274 part7_41 = [] := by rfl
private theorem select_42 : selected 36274 part7_42 = [] := by rfl
private theorem select_43 : selected 36274 part7_43 = [] := by rfl
private theorem select_44 : selected 36274 part7_44 = [] := by rfl
def hits_45 : List Entry := [
  ⟨36274,1329249546154611034517963802455049052,-1,2919219751759799000000000000000000,2295386103412511000000,2499180724111484000000000000000000,79626739583373018500000⟩,
  ⟨36274,1334421560604746413929482486527754332,-1,2919219751759799000000000000000000,2295386103412511000000,2499180724111484000000000000000000,79626739583377841000000⟩]
private theorem select_45 : selected 36274 part7_45 = hits_45 := by rfl
private theorem select_46 : selected 36274 part7_46 = [] := by rfl
private theorem select_47 : selected 36274 part7_47 = [] := by rfl
private theorem select_48 : selected 36274 part7_48 = [] := by rfl
private theorem select_49 : selected 36274 part7_49 = [] := by rfl
private theorem select_50 : selected 36274 part7_50 = [] := by rfl
private theorem select_51 : selected 36274 part7_51 = [] := by rfl
private theorem select_52 : selected 36274 part7_52 = [] := by rfl
def hits_53 : List Entry := [
  ⟨36274,131679,1,2919945715854988500000000000000000,-70889204897079900000000000000000,3444807430644687500000000000000000,84775327501867420200000⟩]
private theorem select_53 : selected 36274 part7_53 = hits_53 := by rfl
private theorem select_54 : selected 36274 part7_54 = [] := by rfl
def hits_55 : List Entry := [
  ⟨36274,131679,1,2919032752382373000000000000000000,-68653479496268850000000000000000,3658019740641141500000000000000000,85748190431251258800000⟩]
private theorem select_55 : selected 36274 part7_55 = hits_55 := by rfl
private theorem select_56 : selected 36274 part7_56 = [] := by rfl
def hits_57 : List Entry := [
  ⟨36274,131679,1,2918656236444684500000000000000000,-67732161725476150000000000000000,3749806435765370500000000000000000,86071052810335266200000⟩]
private theorem select_57 : selected 36274 part7_57 = hits_57 := by rfl
private theorem select_58 : selected 36274 part7_58 = [] := by rfl
private theorem select_59 : selected 36274 part7_59 = [] := by rfl
private theorem select_60 : selected 36274 part7_60 = [] := by rfl
private theorem select_61 : selected 36274 part7_61 = [] := by rfl
private theorem select_62 : selected 36274 part7_62 = [] := by rfl
private theorem select_63 : selected 36274 part7_63 = [] := by rfl
private theorem select_64 : selected 36274 part7_64 = [] := by rfl
private theorem select_65 : selected 36274 part7_65 = [] := by rfl
private theorem select_66 : selected 36274 part7_66 = [] := by rfl
private theorem select_67 : selected 36274 part7_67 = [] := by rfl
private theorem select_68 : selected 36274 part7_68 = [] := by rfl
private theorem select_69 : selected 36274 part7_69 = [] := by rfl
private theorem select_70 : selected 36274 part7_70 = [] := by rfl
private theorem select_71 : selected 36274 part7_71 = [] := by rfl
private theorem select_72 : selected 36274 part7_72 = [] := by rfl
private theorem select_73 : selected 36274 part7_73 = [] := by rfl
private theorem select_74 : selected 36274 part7_74 = [] := by rfl
private theorem select_75 : selected 36274 part7_75 = [] := by rfl
private theorem select_76 : selected 36274 part7_76 = [] := by rfl
private theorem select_77 : selected 36274 part7_77 = [] := by rfl
private theorem select_78 : selected 36274 part7_78 = [] := by rfl
private theorem select_79 : selected 36274 part7_79 = [] := by rfl
private theorem select_80 : selected 36274 part7_80 = [] := by rfl
private theorem select_81 : selected 36274 part7_81 = [] := by rfl
private theorem select_82 : selected 36274 part7_82 = [] := by rfl
private theorem select_83 : selected 36274 part7_83 = [] := by rfl
private theorem select_84 : selected 36274 part7_84 = [] := by rfl
private theorem select_85 : selected 36274 part7_85 = [] := by rfl

def localRows : List Entry := hits_13 ++ hits_14 ++ hits_16 ++ hits_18 ++ hits_19 ++ hits_22 ++ hits_26 ++ hits_27 ++ hits_32 ++ hits_34 ++ hits_36 ++ hits_45 ++ hits_53 ++ hits_55 ++ hits_57
attribute [local irreducible] selected hits_13 hits_14 hits_16 hits_18 hits_19 hits_22 hits_26 hits_27 hits_32 hits_34 hits_36 hits_45 hits_53 hits_55 hits_57 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 36274 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L83Chart.K36274
