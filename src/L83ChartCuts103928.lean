import L46OddProject

namespace E128.L83Chart.K103928
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

open E128.L42Cut (Entry selected)
open E128.L46Odd.Data

private theorem select_add (k : ℕ) (u v : List Entry) :
    selected k (u ++ v) = selected k u ++ selected k v := by
  simp only [selected,List.filter_append]

private theorem select_12 : selected 103928 part7_12 = [] := by rfl
def hits_13 : List Entry := [
  ⟨103928,5212658496301288711479812440457466,-1,2933217975384106000000000000000000,2678228732538867500000,162912026139803500000000000000000,1482215632870318430000000⟩,
  ⟨103928,309485009893402662779552043,1,2926879400978070500000000000000000,-87927080947199100000000000000000,2161136752977242500000000000000000,334823291651328847000000⟩,
  ⟨103928,1329227996095614549430051295589368069,1,2933217975384106000000000000000000,-2678244995571455000000,162912026139803400000000000000000,1442400502720990460000000⟩,
  ⟨103928,1329227996094400882797492301843202321,1,2933217975384106000000000000000000,-2678244995571455000000,162912026139803400000000000000000,1442400502721008500000000⟩,
  ⟨103928,1334440575363753323876910918522700144,-1,2927701890450899500000000000000000,89952203498962150000000000000000,2039154120669607500000000000000000,239457538240139232000000⟩,
  ⟨103928,1334440575362539362096446762603577676,-1,2927701890450899500000000000000000,89952203498962150000000000000000,2039154120669607500000000000000000,239457538240140898000000⟩]
private theorem select_13 : selected 103928 part7_13 = hits_13 := by rfl
private theorem select_14 : selected 103928 part7_14 = [] := by rfl
private theorem select_15 : selected 103928 part7_15 = [] := by rfl
private theorem select_16 : selected 103928 part7_16 = [] := by rfl
private theorem select_17 : selected 103928 part7_17 = [] := by rfl
def hits_18 : List Entry := [
  ⟨103928,255,1,2932325141108694500000000000000000,-101335977531888550000000000000000,1437984459993149500000000000000000,294864616051275091000000⟩,
  ⟨103928,1334440654591915838141531108029825280,-1,2932325141108694500000000000000000,101335977531888550000000000000000,1437984459993149500000000000000000,296492743890729230000000⟩]
private theorem select_18 : selected 103928 part7_18 = hits_18 := by rfl
private theorem select_19 : selected 103928 part7_19 = [] := by rfl
private theorem select_20 : selected 103928 part7_20 = [] := by rfl
private theorem select_21 : selected 103928 part7_21 = [] := by rfl
def hits_22 : List Entry := [
  ⟨103928,5212658497514955344038806186623214,-1,2933217975384106000000000000000000,2678228732538867500000,162912026139803500000000000000000,1482215632870376170000000⟩]
private theorem select_22 : selected 103928 part7_22 = hits_22 := by rfl
def hits_23 : List Entry := [
  ⟨103928,511,1,2942984411086812500000000000000000,43368086899420175,-781729972369105500000000000000000,606605622610199985000000⟩,
  ⟨103928,65791,1,2942984411086812500000000000000000,43368086899420175,-781729972369105500000000000000000,606605622610199985000000⟩]
private theorem select_23 : selected 103928 part7_23 = hits_23 := by rfl
private theorem select_24 : selected 103928 part7_24 = [] := by rfl
private theorem select_25 : selected 103928 part7_25 = [] := by rfl
def hits_26 : List Entry := [
  ⟨103928,1334440654591915838141531108029759744,-1,2942984411086812500000000000000000,43368086899420175,-781729972369105500000000000000000,613536669213210623000000⟩,
  ⟨103928,1334440654591915838141531108029825024,-1,2942984411086812500000000000000000,43368086899420175,-781729972369105500000000000000000,613536669213206182000000⟩]
private theorem select_26 : selected 103928 part7_26 = hits_26 := by rfl
def hits_27 : List Entry := [
  ⟨103928,5212658497514955344038806186623214,0,2932529181394986000000000000000000,-50593917562765150000000000000000,811404541961102000000000000000000,837297432943031050000000⟩,
  ⟨103928,5212658496301288711479812440457466,0,2932529181394986000000000000000000,-50593917562765150000000000000000,811404541961102000000000000000000,837297432943024944000000⟩,
  ⟨103928,1329227996095614549430051295589368069,0,2932529181394986000000000000000000,50593917562765150000000000000000,811404541961102000000000000000000,837297432943037157000000⟩]
private theorem select_27 : selected 103928 part7_27 = hits_27 := by rfl
private theorem select_28 : selected 103928 part7_28 = [] := by rfl
private theorem select_29 : selected 103928 part7_29 = [] := by rfl
private theorem select_30 : selected 103928 part7_30 = [] := by rfl
private theorem select_31 : selected 103928 part7_31 = [] := by rfl
def hits_32 : List Entry := [
  ⟨103928,1329227996095614549430051295589368069,1,2932253151582708000000000000000000,-4929769700096065000000,277371477501467900000000000000000,1533710449554397390000000⟩,
  ⟨103928,1329227996094400882797492301843202321,1,2932253151582708000000000000000000,-4929769700096065000000,277371477501467900000000000000000,1533710449554423210000000⟩]
private theorem select_32 : selected 103928 part7_32 = hits_32 := by rfl
private theorem select_33 : selected 103928 part7_33 = [] := by rfl
private theorem select_34 : selected 103928 part7_34 = [] := by rfl
private theorem select_35 : selected 103928 part7_35 = [] := by rfl
private theorem select_36 : selected 103928 part7_36 = [] := by rfl
private theorem select_37 : selected 103928 part7_37 = [] := by rfl
private theorem select_38 : selected 103928 part7_38 = [] := by rfl
private theorem select_39 : selected 103928 part7_39 = [] := by rfl
private theorem select_40 : selected 103928 part7_40 = [] := by rfl
private theorem select_41 : selected 103928 part7_41 = [] := by rfl
def hits_42 : List Entry := [
  ⟨103928,5212658496301288711479812440457466,-1,2929576440982176000000000000000000,3077876495338749500000,621558999196049500000000000000000,1847351275609775130000000⟩,
  ⟨103928,5212658497514955344038806186623214,-1,2929576440982176000000000000000000,3077876495338749500000,621558999196049500000000000000000,1847351275609874500000000⟩,
  ⟨103928,1329227996094400882797492301843202321,1,2929576440982176000000000000000000,3077876495338749500000,621558999196049500000000000000000,1785910083861170230000000⟩,
  ⟨103928,1329227996095614549430051295589368069,1,2929576440982176000000000000000000,3077876495338749500000,621558999196049500000000000000000,1785910083861160790000000⟩]
private theorem select_42 : selected 103928 part7_42 = hits_42 := by rfl
private theorem select_43 : selected 103928 part7_43 = [] := by rfl
private theorem select_44 : selected 103928 part7_44 = [] := by rfl
private theorem select_45 : selected 103928 part7_45 = [] := by rfl
private theorem select_46 : selected 103928 part7_46 = [] := by rfl
private theorem select_47 : selected 103928 part7_47 = [] := by rfl
def hits_48 : List Entry := [
  ⟨103928,5212658496301288711479812440457466,-1,2930283659562599000000000000000000,8309639868558925000000,526535962065858500000000000000000,1778715832757522820000000⟩,
  ⟨103928,5212658497514955344038806186623214,-1,2930283659562599000000000000000000,8309639868558925000000,526535962065858500000000000000000,1778715832757494790000000⟩,
  ⟨103928,1329227996095614549430051295589368069,1,2930283659562599000000000000000000,8309639868558925000000,526535962065858500000000000000000,1721684850255887080000000⟩,
  ⟨103928,1329227996094400882797492301843202321,1,2930283659562599000000000000000000,8309639868558925000000,526535962065858500000000000000000,1721684850255921770000000⟩]
private theorem select_48 : selected 103928 part7_48 = hits_48 := by rfl
private theorem select_49 : selected 103928 part7_49 = [] := by rfl
private theorem select_50 : selected 103928 part7_50 = [] := by rfl
private theorem select_51 : selected 103928 part7_51 = [] := by rfl
private theorem select_52 : selected 103928 part7_52 = [] := by rfl
private theorem select_53 : selected 103928 part7_53 = [] := by rfl
private theorem select_54 : selected 103928 part7_54 = [] := by rfl
private theorem select_55 : selected 103928 part7_55 = [] := by rfl
private theorem select_56 : selected 103928 part7_56 = [] := by rfl
private theorem select_57 : selected 103928 part7_57 = [] := by rfl
private theorem select_58 : selected 103928 part7_58 = [] := by rfl
private theorem select_59 : selected 103928 part7_59 = [] := by rfl
private theorem select_60 : selected 103928 part7_60 = [] := by rfl
private theorem select_61 : selected 103928 part7_61 = [] := by rfl
private theorem select_62 : selected 103928 part7_62 = [] := by rfl
private theorem select_63 : selected 103928 part7_63 = [] := by rfl
private theorem select_64 : selected 103928 part7_64 = [] := by rfl
private theorem select_65 : selected 103928 part7_65 = [] := by rfl
private theorem select_66 : selected 103928 part7_66 = [] := by rfl
private theorem select_67 : selected 103928 part7_67 = [] := by rfl
private theorem select_68 : selected 103928 part7_68 = [] := by rfl
private theorem select_69 : selected 103928 part7_69 = [] := by rfl
private theorem select_70 : selected 103928 part7_70 = [] := by rfl
private theorem select_71 : selected 103928 part7_71 = [] := by rfl
private theorem select_72 : selected 103928 part7_72 = [] := by rfl
private theorem select_73 : selected 103928 part7_73 = [] := by rfl
private theorem select_74 : selected 103928 part7_74 = [] := by rfl
private theorem select_75 : selected 103928 part7_75 = [] := by rfl
private theorem select_76 : selected 103928 part7_76 = [] := by rfl
private theorem select_77 : selected 103928 part7_77 = [] := by rfl
private theorem select_78 : selected 103928 part7_78 = [] := by rfl
private theorem select_79 : selected 103928 part7_79 = [] := by rfl
private theorem select_80 : selected 103928 part7_80 = [] := by rfl
private theorem select_81 : selected 103928 part7_81 = [] := by rfl
private theorem select_82 : selected 103928 part7_82 = [] := by rfl
private theorem select_83 : selected 103928 part7_83 = [] := by rfl
private theorem select_84 : selected 103928 part7_84 = [] := by rfl
private theorem select_85 : selected 103928 part7_85 = [] := by rfl

def localRows : List Entry := hits_13 ++ hits_18 ++ hits_22 ++ hits_23 ++ hits_26 ++ hits_27 ++ hits_32 ++ hits_42 ++ hits_48
attribute [local irreducible] selected hits_13 hits_18 hits_22 hits_23 hits_26 hits_27 hits_32 hits_42 hits_48 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 103928 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L83Chart.K103928
