import L46OddProject

namespace E128.L83Chart.K101736
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

open E128.L42Cut (Entry selected)
open E128.L46Odd.Data

private theorem select_add (k : ℕ) (u v : List Entry) :
    selected k (u ++ v) = selected k u ++ selected k v := by
  simp only [selected,List.filter_append]

private theorem select_12 : selected 101736 part7_12 = [] := by rfl
private theorem select_13 : selected 101736 part7_13 = [] := by rfl
private theorem select_14 : selected 101736 part7_14 = [] := by rfl
private theorem select_15 : selected 101736 part7_15 = [] := by rfl
def hits_16 : List Entry := [
  ⟨101736,1334440654590706617173729807345648897,-1,2924555393836827000000000000000000,82207895698371300000000000000000,2535886362522953000000000000000000,47466075604775939300000⟩,
  ⟨101736,1334440654591910820627141942340550657,-1,2924555393836827000000000000000000,82207895698371300000000000000000,2535886362522953000000000000000000,47466075604776026100000⟩,
  ⟨101736,1334440654591915838141248512066650369,-1,2924555393836827000000000000000000,82207895698371300000000000000000,2535886362522953000000000000000000,47466075604775852600000⟩,
  ⟨101736,1267651809449197202848994361598,1,2924555393836827000000000000000000,-82207895698368950000000000000000,2535886362522967000000000000000000,47460292097626886900000⟩]
private theorem select_16 : selected 101736 part7_16 = hits_16 := by rfl
private theorem select_17 : selected 101736 part7_17 = [] := by rfl
def hits_18 : List Entry := [
  ⟨101736,1267651809449197202848994361598,-1,2921870786470875000000000000000000,75610663264719600000000000000000,3034235323058058000000000000000000,42995012933783353600000⟩,
  ⟨101736,1267650600228229684144273360126,-1,2921870786470875000000000000000000,75610663264719600000000000000000,3034235323058058000000000000000000,42995012933783050000000⟩,
  ⟨101736,1267650605245743790713999459838,-1,2921870786470875000000000000000000,75610663264719600000000000000000,3034235323058058000000000000000000,42995012933783353600000⟩,
  ⟨101736,1334440654591915838141248512066650369,1,2921870786470875000000000000000000,-75610663264719600000000000000000,3034235323058058000000000000000000,42990267530494006800000⟩,
  ⟨101736,1334440654590706617173729807345648897,1,2921870786470875000000000000000000,-75610663264719600000000000000000,3034235323058058000000000000000000,42990267530494258300000⟩,
  ⟨101736,1334440654591910820627141942340550657,1,2921870786470875000000000000000000,-75610663264719600000000000000000,3034235323058058000000000000000000,42990267530493998100000⟩]
private theorem select_18 : selected 101736 part7_18 = hits_18 := by rfl
def hits_19 : List Entry := [
  ⟨101736,309485009893402662846924109,1,2924146733617147000000000000000000,-81202867201826050000000000000000,2606856304636646000000000000000000,47364150238265742900000⟩,
  ⟨101736,5213926146901535387342859904483441,1,2924146733617147000000000000000000,-81202867201826050000000000000000,2606856304636646000000000000000000,47364150238265552100000⟩]
private theorem select_19 : selected 101736 part7_19 = hits_19 := by rfl
private theorem select_20 : selected 101736 part7_20 = [] := by rfl
private theorem select_21 : selected 101736 part7_21 = [] := by rfl
private theorem select_22 : selected 101736 part7_22 = [] := by rfl
private theorem select_23 : selected 101736 part7_23 = [] := by rfl
def hits_24 : List Entry := [
  ⟨101736,1334440654591915542993625911497130241,1,2940862276251096500000000000000000,-936512152549529000000,-603986954312446000000000000000000,64467026186921603400000⟩]
private theorem select_24 : selected 101736 part7_24 = hits_24 := by rfl
def hits_25 : List Entry := [
  ⟨101736,263423,1,2943357913049504000000000000000000,-128369368271393700000000000000000,403460932904167800000000000000000,56609402847841881400000⟩,
  ⟨101736,295147905248072302847,1,2943357913049504000000000000000000,-128369368271393700000000000000000,403460932904167800000000000000000,56609402847841881400000⟩]
private theorem select_25 : selected 101736 part7_25 = hits_25 := by rfl
def hits_26 : List Entry := [
  ⟨101736,1267650600523377306744842880254,-1,2940862276251096500000000000000000,-936512152549529000000,-603986954312446000000000000000000,64477697777139755800000⟩,
  ⟨101736,1334440654591915542993625911497130241,0,2937561601986067000000000000000000,56649563461910800000000000000000,275395518185642100000000000000000,42030253366395278800000⟩,
  ⟨101736,1267650600523377306744842880254,0,2937561601986067000000000000000000,-56649563461910800000000000000000,275395518185642100000000000000000,42030253366395105300000⟩]
private theorem select_26 : selected 101736 part7_26 = hits_26 := by rfl
def hits_27 : List Entry := [
  ⟨101736,1334441922242516066370932656339747072,-1,2943357913049504000000000000000000,128369368271393700000000000000000,403460932904167800000000000000000,56617631407555948900000⟩,
  ⟨101736,1334441922242515771223027408267707648,-1,2943357913049504000000000000000000,128369368271393700000000000000000,403460932904167800000000000000000,56617631407555697400000⟩,
  ⟨101736,1334440654591910820627141942340550657,0,2923307078778115000000000000000000,7068217539041300000000,2705492519387954500000000000000000,45385294385936183700000⟩]
private theorem select_27 : selected 101736 part7_27 = hits_27 := by rfl
private theorem select_28 : selected 101736 part7_28 = [] := by rfl
private theorem select_29 : selected 101736 part7_29 = [] := by rfl
def hits_30 : List Entry := [
  ⟨101736,1267650600523377306744842880254,-1,2940507080017276500000000000000000,-3779658877545166500000,-572959449726924500000000000000000,64550116396069048500000⟩,
  ⟨101736,1334440654591915542993625911497130241,1,2940507080017276500000000000000000,-3779658877545166500000,-572959449726924500000000000000000,64539420823922872800000⟩]
private theorem select_30 : selected 101736 part7_30 = hits_30 := by rfl
private theorem select_31 : selected 101736 part7_31 = [] := by rfl
private theorem select_32 : selected 101736 part7_32 = [] := by rfl
private theorem select_33 : selected 101736 part7_33 = [] := by rfl
def hits_34 : List Entry := [
  ⟨101736,1334440654591915542993625911497130241,1,2941282309893574000000000000000000,-3701097588126867000000,-640189832235437500000000000000000,64366639743538298400000⟩]
private theorem select_34 : selected 101736 part7_34 = hits_34 := by rfl
private theorem select_35 : selected 101736 part7_35 = [] := by rfl
private theorem select_36 : selected 101736 part7_36 = [] := by rfl
private theorem select_37 : selected 101736 part7_37 = [] := by rfl
private theorem select_38 : selected 101736 part7_38 = [] := by rfl
private theorem select_39 : selected 101736 part7_39 = [] := by rfl
private theorem select_40 : selected 101736 part7_40 = [] := by rfl
private theorem select_41 : selected 101736 part7_41 = [] := by rfl
private theorem select_42 : selected 101736 part7_42 = [] := by rfl
private theorem select_43 : selected 101736 part7_43 = [] := by rfl
private theorem select_44 : selected 101736 part7_44 = [] := by rfl
private theorem select_45 : selected 101736 part7_45 = [] := by rfl
private theorem select_46 : selected 101736 part7_46 = [] := by rfl
private theorem select_47 : selected 101736 part7_47 = [] := by rfl
private theorem select_48 : selected 101736 part7_48 = [] := by rfl
private theorem select_49 : selected 101736 part7_49 = [] := by rfl
private theorem select_50 : selected 101736 part7_50 = [] := by rfl
private theorem select_51 : selected 101736 part7_51 = [] := by rfl
private theorem select_52 : selected 101736 part7_52 = [] := by rfl
private theorem select_53 : selected 101736 part7_53 = [] := by rfl
private theorem select_54 : selected 101736 part7_54 = [] := by rfl
private theorem select_55 : selected 101736 part7_55 = [] := by rfl
private theorem select_56 : selected 101736 part7_56 = [] := by rfl
private theorem select_57 : selected 101736 part7_57 = [] := by rfl
private theorem select_58 : selected 101736 part7_58 = [] := by rfl
private theorem select_59 : selected 101736 part7_59 = [] := by rfl
private theorem select_60 : selected 101736 part7_60 = [] := by rfl
private theorem select_61 : selected 101736 part7_61 = [] := by rfl
private theorem select_62 : selected 101736 part7_62 = [] := by rfl
private theorem select_63 : selected 101736 part7_63 = [] := by rfl
private theorem select_64 : selected 101736 part7_64 = [] := by rfl
private theorem select_65 : selected 101736 part7_65 = [] := by rfl
private theorem select_66 : selected 101736 part7_66 = [] := by rfl
private theorem select_67 : selected 101736 part7_67 = [] := by rfl
private theorem select_68 : selected 101736 part7_68 = [] := by rfl
private theorem select_69 : selected 101736 part7_69 = [] := by rfl
private theorem select_70 : selected 101736 part7_70 = [] := by rfl
private theorem select_71 : selected 101736 part7_71 = [] := by rfl
private theorem select_72 : selected 101736 part7_72 = [] := by rfl
private theorem select_73 : selected 101736 part7_73 = [] := by rfl
private theorem select_74 : selected 101736 part7_74 = [] := by rfl
private theorem select_75 : selected 101736 part7_75 = [] := by rfl
private theorem select_76 : selected 101736 part7_76 = [] := by rfl
private theorem select_77 : selected 101736 part7_77 = [] := by rfl
private theorem select_78 : selected 101736 part7_78 = [] := by rfl
private theorem select_79 : selected 101736 part7_79 = [] := by rfl
private theorem select_80 : selected 101736 part7_80 = [] := by rfl
private theorem select_81 : selected 101736 part7_81 = [] := by rfl
private theorem select_82 : selected 101736 part7_82 = [] := by rfl
private theorem select_83 : selected 101736 part7_83 = [] := by rfl
private theorem select_84 : selected 101736 part7_84 = [] := by rfl
private theorem select_85 : selected 101736 part7_85 = [] := by rfl

def localRows : List Entry := hits_16 ++ hits_18 ++ hits_19 ++ hits_24 ++ hits_25 ++ hits_26 ++ hits_27 ++ hits_30 ++ hits_34
attribute [local irreducible] selected hits_16 hits_18 hits_19 hits_24 hits_25 hits_26 hits_27 hits_30 hits_34 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 101736 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L83Chart.K101736
