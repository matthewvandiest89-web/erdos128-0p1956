import L46OddProject

namespace E128.L83Chart.K35320
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

open E128.L42Cut (Entry selected)
open E128.L46Odd.Data

private theorem select_add (k : ℕ) (u v : List Entry) :
    selected k (u ++ v) = selected k u ++ selected k v := by
  simp only [selected,List.filter_append]

private theorem select_12 : selected 35320 part7_12 = [] := by rfl
private theorem select_13 : selected 35320 part7_13 = [] := by rfl
def hits_14 : List Entry := [
  ⟨35320,73786976294838206927,1,2908978778205558000000000000000000,-44248385193339840000000000000000,7328594221237405000000000000000000,36590324826978847000000⟩,
  ⟨35320,8590000303,1,2908978778205558000000000000000000,-44248385193339840000000000000000,7328594221237405000000000000000000,36590324826978907700000⟩,
  ⟨35320,73786976294838272207,1,2908978778205558000000000000000000,-44248385193339840000000000000000,7328594221237405000000000000000000,36590324826978912000000⟩]
private theorem select_14 : selected 35320 part7_14 = hits_14 := by rfl
private theorem select_15 : selected 35320 part7_15 = [] := by rfl
def hits_16 : List Entry := [
  ⟨35320,1334441922242517246962553519712764208,-1,2908978778205558000000000000000000,44248385193339840000000000000000,7328594221237405000000000000000000,36666611093551433100000⟩,
  ⟨35320,1334441922242517320749529805961101392,-1,2908978778205558000000000000000000,44248385193339840000000000000000,7328594221237405000000000000000000,36666611093551211900000⟩,
  ⟨35320,1334441922242517246962553519712829488,-1,2908978778205558000000000000000000,44248385193339840000000000000000,7328594221237405000000000000000000,36666611093551433100000⟩]
private theorem select_16 : selected 35320 part7_16 = hits_16 := by rfl
private theorem select_17 : selected 35320 part7_17 = [] := by rfl
def hits_18 : List Entry := [
  ⟨35320,65791,1,2931692352139436000000000000000000,-1259973028688854500000,346120320388701850000000000000000,62645956389521494100000⟩,
  ⟨35320,511,1,2931692352139436000000000000000000,-1259973028688854500000,346120320388701850000000000000000,62645956389521502800000⟩]
private theorem select_18 : selected 35320 part7_18 = hits_18 := by rfl
def hits_19 : List Entry := [
  ⟨35320,8589935023,1,2908978778205558000000000000000000,-44248385193339840000000000000000,7328594221237405000000000000000000,36590324826978907700000⟩]
private theorem select_19 : selected 35320 part7_19 = hits_19 := by rfl
private theorem select_20 : selected 35320 part7_20 = [] := by rfl
def hits_21 : List Entry := [
  ⟨35320,20282409609628415505074703303150,-1,2915199357230389500000000000000000,750354639533768000000,3620225907366007000000000000000000,47693966754755630400000⟩,
  ⟨35320,5192296859745007827023758775877870,-1,2915199357230389500000000000000000,750354639533768000000,3620225907366007000000000000000000,47693966754755613000000⟩]
private theorem select_21 : selected 35320 part7_21 = hits_21 := by rfl
private theorem select_22 : selected 35320 part7_22 = [] := by rfl
def hits_23 : List Entry := [
  ⟨35320,1334421639832907692334024739847733265,1,2915199357230389500000000000000000,-750354639533768000000,3620225907366007000000000000000000,47564975299920131100000⟩]
private theorem select_23 : selected 35320 part7_23 = hits_23 := by rfl
private theorem select_24 : selected 35320 part7_24 = [] := by rfl
private theorem select_25 : selected 35320 part7_25 = [] := by rfl
private theorem select_26 : selected 35320 part7_26 = [] := by rfl
def hits_27 : List Entry := [
  ⟨35320,20282409609628415505074703303150,0,2915001535363299000000000000000000,-29344293462234270000000000000000,4223052207723340500000000000000000,41742371404312637500000⟩,
  ⟨35320,5192296859745007827023758775877870,0,2915001535363299000000000000000000,-29344293462234270000000000000000,4223052207723340500000000000000000,41742371404312646200000⟩,
  ⟨35320,1334421639832907692334024739847733265,0,2915001535363299000000000000000000,29344293462231235000000000000000,4223052207723367000000000000000000,41742371404311804900000⟩,
  ⟨35320,1334441922242517320749529814550970624,-1,2931692352139436000000000000000000,1259973028688854500000,346120320388701850000000000000000,62869903303738898200000⟩,
  ⟨35320,1334441922242517320749529814551035904,-1,2931692352139436000000000000000000,1259973028688854500000,346120320388701850000000000000000,62869903303738898200000⟩]
private theorem select_27 : selected 35320 part7_27 = hits_27 := by rfl
def hits_28 : List Entry := [
  ⟨35320,511,1,2930247353473553000000000000000000,2995574708425375000000,531339113478679500000000000000000,62930547479786522900000⟩,
  ⟨35320,65791,1,2930247353473553000000000000000000,2995574708425375000000,531339113478679500000000000000000,62930547479786522900000⟩]
private theorem select_28 : selected 35320 part7_28 = hits_28 := by rfl
private theorem select_29 : selected 35320 part7_29 = [] := by rfl
private theorem select_30 : selected 35320 part7_30 = [] := by rfl
def hits_31 : List Entry := [
  ⟨35320,1334441922242517320749529814551035904,-1,2930247353473553000000000000000000,2995574708425375000000,531339113478679500000000000000000,63156537401755433200000⟩,
  ⟨35320,1334441922242517320749529814550970624,-1,2930247353473553000000000000000000,2995574708425375000000,531339113478679500000000000000000,63156537401756734200000⟩,
  ⟨35320,1334421639832907692334024739847733265,1,2914809872528110500000000000000000,0,3747426561106046500000000000000000,47730168071225499400000⟩]
private theorem select_31 : selected 35320 part7_31 = hits_31 := by rfl
private theorem select_32 : selected 35320 part7_32 = [] := by rfl
def hits_33 : List Entry := [
  ⟨35320,511,1,2930296383631819000000000000000000,1327464613926077000000,524854504737065000000000000000000,62926661039277992400000⟩,
  ⟨35320,65791,1,2930296383631819000000000000000000,1327464613926077000000,524854504737065000000000000000000,62926661039277992400000⟩]
private theorem select_33 : selected 35320 part7_33 = hits_33 := by rfl
private theorem select_34 : selected 35320 part7_34 = [] := by rfl
private theorem select_35 : selected 35320 part7_35 = [] := by rfl
private theorem select_36 : selected 35320 part7_36 = [] := by rfl
private theorem select_37 : selected 35320 part7_37 = [] := by rfl
private theorem select_38 : selected 35320 part7_38 = [] := by rfl
private theorem select_39 : selected 35320 part7_39 = [] := by rfl
private theorem select_40 : selected 35320 part7_40 = [] := by rfl
private theorem select_41 : selected 35320 part7_41 = [] := by rfl
private theorem select_42 : selected 35320 part7_42 = [] := by rfl
private theorem select_43 : selected 35320 part7_43 = [] := by rfl
private theorem select_44 : selected 35320 part7_44 = [] := by rfl
private theorem select_45 : selected 35320 part7_45 = [] := by rfl
private theorem select_46 : selected 35320 part7_46 = [] := by rfl
private theorem select_47 : selected 35320 part7_47 = [] := by rfl
private theorem select_48 : selected 35320 part7_48 = [] := by rfl
private theorem select_49 : selected 35320 part7_49 = [] := by rfl
private theorem select_50 : selected 35320 part7_50 = [] := by rfl
def hits_51 : List Entry := [
  ⟨35320,65791,1,2929929129553666500000000000000000,1350373805830696000000,573783152181938000000000000000000,62945411573610320400000⟩,
  ⟨35320,511,1,2929929129553666500000000000000000,1350373805830696000000,573783152181938000000000000000000,62945411573610329100000⟩]
private theorem select_51 : selected 35320 part7_51 = hits_51 := by rfl
private theorem select_52 : selected 35320 part7_52 = [] := by rfl
private theorem select_53 : selected 35320 part7_53 = [] := by rfl
private theorem select_54 : selected 35320 part7_54 = [] := by rfl
private theorem select_55 : selected 35320 part7_55 = [] := by rfl
private theorem select_56 : selected 35320 part7_56 = [] := by rfl
private theorem select_57 : selected 35320 part7_57 = [] := by rfl
private theorem select_58 : selected 35320 part7_58 = [] := by rfl
private theorem select_59 : selected 35320 part7_59 = [] := by rfl
private theorem select_60 : selected 35320 part7_60 = [] := by rfl
private theorem select_61 : selected 35320 part7_61 = [] := by rfl
private theorem select_62 : selected 35320 part7_62 = [] := by rfl
private theorem select_63 : selected 35320 part7_63 = [] := by rfl
private theorem select_64 : selected 35320 part7_64 = [] := by rfl
private theorem select_65 : selected 35320 part7_65 = [] := by rfl
private theorem select_66 : selected 35320 part7_66 = [] := by rfl
private theorem select_67 : selected 35320 part7_67 = [] := by rfl
private theorem select_68 : selected 35320 part7_68 = [] := by rfl
private theorem select_69 : selected 35320 part7_69 = [] := by rfl
private theorem select_70 : selected 35320 part7_70 = [] := by rfl
private theorem select_71 : selected 35320 part7_71 = [] := by rfl
private theorem select_72 : selected 35320 part7_72 = [] := by rfl
private theorem select_73 : selected 35320 part7_73 = [] := by rfl
private theorem select_74 : selected 35320 part7_74 = [] := by rfl
private theorem select_75 : selected 35320 part7_75 = [] := by rfl
private theorem select_76 : selected 35320 part7_76 = [] := by rfl
private theorem select_77 : selected 35320 part7_77 = [] := by rfl
private theorem select_78 : selected 35320 part7_78 = [] := by rfl
private theorem select_79 : selected 35320 part7_79 = [] := by rfl
private theorem select_80 : selected 35320 part7_80 = [] := by rfl
private theorem select_81 : selected 35320 part7_81 = [] := by rfl
private theorem select_82 : selected 35320 part7_82 = [] := by rfl
private theorem select_83 : selected 35320 part7_83 = [] := by rfl
private theorem select_84 : selected 35320 part7_84 = [] := by rfl
private theorem select_85 : selected 35320 part7_85 = [] := by rfl

def localRows : List Entry := hits_14 ++ hits_16 ++ hits_18 ++ hits_19 ++ hits_21 ++ hits_23 ++ hits_27 ++ hits_28 ++ hits_31 ++ hits_33 ++ hits_51
attribute [local irreducible] selected hits_14 hits_16 hits_18 hits_19 hits_21 hits_23 hits_27 hits_28 hits_31 hits_33 hits_51 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 35320 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L83Chart.K35320
