import L46OddProject

namespace E128.L83Chart.K7672
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

open E128.L42Cut (Entry selected)
open E128.L46Odd.Data

private theorem select_add (k : ℕ) (u v : List Entry) :
    selected k (u ++ v) = selected k u ++ selected k v := by
  simp only [selected,List.filter_append]

def hits_12 : List Entry := [
  ⟨7672,922337203685477581235,1,2934919497720267500000000000000000,-107717039022165350000000000000000,1152195713135377500000000000000000,25243203472072742500000⟩,
  ⟨7672,20361637770888373303108284973317,1,2934919497720267500000000000000000,-107717039022165350000000000000000,1152195713135377500000000000000000,25243203472072777200000⟩,
  ⟨7672,20361637770888373303108284973329,1,2934919497720267500000000000000000,-107717039022165350000000000000000,1152195713135377500000000000000000,25243203472072781600000⟩,
  ⟨7672,1334440654281221570387120472123769070,-1,2934919497720267000000000000000000,107717039022165350000000000000000,1152195713135377500000000000000000,25784661783062041800000⟩,
  ⟨7672,1334420292954149340093317525438267642,-1,2934919497720267000000000000000000,107717039022165350000000000000000,1152195713135377500000000000000000,25784661783061959400000⟩,
  ⟨7672,1334440654281221570387120472123769082,-1,2934919497720267000000000000000000,107717039022165350000000000000000,1152195713135377500000000000000000,25784661783062041800000⟩]
private theorem select_12 : selected 7672 part7_12 = hits_12 := by rfl
private theorem select_13 : selected 7672 part7_13 = [] := by rfl
private theorem select_14 : selected 7672 part7_14 = [] := by rfl
private theorem select_15 : selected 7672 part7_15 = [] := by rfl
def hits_16 : List Entry := [
  ⟨7672,2361183241434822607103,1,2955611732817436500000000000000000,-158017577375552000000000000000000,-365584212646706000000000000000000,32750807108645392000000⟩,
  ⟨7672,1329227995784915872976147233118421249,1,2955611732817436500000000000000000,-158017577375552000000000000000000,-365584212646706000000000000000000,32750807108645426700000⟩]
private theorem select_16 : selected 7672 part7_16 = hits_16 := by rfl
def hits_17 : List Entry := [
  ⟨7672,1334440654591917867283379198900633856,1,2947249830726058000000000000000000,-137810589929664700000000000000000,126898441738329800000000000000000,23015612234610809500000⟩]
private theorem select_17 : selected 7672 part7_17 = hits_17 := by rfl
private theorem select_18 : selected 7672 part7_18 = [] := by rfl
private theorem select_19 : selected 7672 part7_19 = [] := by rfl
private theorem select_20 : selected 7672 part7_20 = [] := by rfl
def hits_21 : List Entry := [
  ⟨7672,5212658807004355490473400604819710,-1,2955611732817436500000000000000000,158017577375551900000000000000000,-365584212646705700000000000000000,33668082144955829700000⟩,
  ⟨7672,1334440654591917867283379198900633856,-1,2955611732817436500000000000000000,158017577375551900000000000000000,-365584212646705700000000000000000,33668082144957356200000⟩]
private theorem select_21 : selected 7672 part7_21 = hits_21 := by rfl
private theorem select_22 : selected 7672 part7_22 = [] := by rfl
def hits_23 : List Entry := [
  ⟨7672,72340172838076675,1,2945526875785686500000000000000000,173298875250083050000,-854534840802735000000000000000000,24590904182671949000000⟩,
  ⟨7672,2361183241434822607103,0,2953016039069456500000000000000000,-21684043449710090,-330347414644978300000000000000000,27638106305187333700000⟩,
  ⟨7672,5212658807004355490473400604819710,0,2953016039069456500000000000000000,-32526065174565135,-330347414644978100000000000000000,27638106305187099500000⟩,
  ⟨7672,1329227995784915872976147233118421249,0,2953016039069456500000000000000000,-21684043449710090,-330347414644978300000000000000000,27638106305187615600000⟩]
private theorem select_23 : selected 7672 part7_23 = hits_23 := by rfl
private theorem select_24 : selected 7672 part7_24 = [] := by rfl
private theorem select_25 : selected 7672 part7_25 = [] := by rfl
private theorem select_26 : selected 7672 part7_26 = [] := by rfl
def hits_27 : List Entry := [
  ⟨7672,1334440654591920228394280460885164282,-1,2945526875785686500000000000000000,-173298875250083050000,-854534840802735000000000000000000,25104456215327142200000⟩]
private theorem select_27 : selected 7672 part7_27 = hits_27 := by rfl
private theorem select_28 : selected 7672 part7_28 = [] := by rfl
private theorem select_29 : selected 7672 part7_29 = [] := by rfl
private theorem select_30 : selected 7672 part7_30 = [] := by rfl
def hits_31 : List Entry := [
  ⟨7672,2361183241434822607103,1,2952387138925307500000000000000000,-150160355194936750000000000000000,-190448133226999450000000000000000,33567109381940117900000⟩,
  ⟨7672,1329227995784915872976147233118421249,1,2952387138925307500000000000000000,-150160355194936750000000000000000,-190448133226999450000000000000000,33567109381940148300000⟩]
private theorem select_31 : selected 7672 part7_31 = hits_31 := by rfl
private theorem select_32 : selected 7672 part7_32 = [] := by rfl
private theorem select_33 : selected 7672 part7_33 = [] := by rfl
private theorem select_34 : selected 7672 part7_34 = [] := by rfl
private theorem select_35 : selected 7672 part7_35 = [] := by rfl
private theorem select_36 : selected 7672 part7_36 = [] := by rfl
private theorem select_37 : selected 7672 part7_37 = [] := by rfl
private theorem select_38 : selected 7672 part7_38 = [] := by rfl
private theorem select_39 : selected 7672 part7_39 = [] := by rfl
private theorem select_40 : selected 7672 part7_40 = [] := by rfl
private theorem select_41 : selected 7672 part7_41 = [] := by rfl
private theorem select_42 : selected 7672 part7_42 = [] := by rfl
private theorem select_43 : selected 7672 part7_43 = [] := by rfl
private theorem select_44 : selected 7672 part7_44 = [] := by rfl
private theorem select_45 : selected 7672 part7_45 = [] := by rfl
private theorem select_46 : selected 7672 part7_46 = [] := by rfl
private theorem select_47 : selected 7672 part7_47 = [] := by rfl
def hits_48 : List Entry := [
  ⟨7672,5212658807004355490473400604819710,-1,2952399236322004500000000000000000,150189265934718700000000000000000,-191140724708137850000000000000000,34528477011237803300000⟩,
  ⟨7672,1334440654591917867283379198900633856,-1,2952399236322004500000000000000000,150189265934718700000000000000000,-191140724708137850000000000000000,34528477011238961300000⟩]
private theorem select_48 : selected 7672 part7_48 = hits_48 := by rfl
private theorem select_49 : selected 7672 part7_49 = [] := by rfl
private theorem select_50 : selected 7672 part7_50 = [] := by rfl
private theorem select_51 : selected 7672 part7_51 = [] := by rfl
private theorem select_52 : selected 7672 part7_52 = [] := by rfl
private theorem select_53 : selected 7672 part7_53 = [] := by rfl
private theorem select_54 : selected 7672 part7_54 = [] := by rfl
private theorem select_55 : selected 7672 part7_55 = [] := by rfl
private theorem select_56 : selected 7672 part7_56 = [] := by rfl
private theorem select_57 : selected 7672 part7_57 = [] := by rfl
private theorem select_58 : selected 7672 part7_58 = [] := by rfl
private theorem select_59 : selected 7672 part7_59 = [] := by rfl
private theorem select_60 : selected 7672 part7_60 = [] := by rfl
private theorem select_61 : selected 7672 part7_61 = [] := by rfl
private theorem select_62 : selected 7672 part7_62 = [] := by rfl
private theorem select_63 : selected 7672 part7_63 = [] := by rfl
private theorem select_64 : selected 7672 part7_64 = [] := by rfl
private theorem select_65 : selected 7672 part7_65 = [] := by rfl
private theorem select_66 : selected 7672 part7_66 = [] := by rfl
private theorem select_67 : selected 7672 part7_67 = [] := by rfl
private theorem select_68 : selected 7672 part7_68 = [] := by rfl
private theorem select_69 : selected 7672 part7_69 = [] := by rfl
private theorem select_70 : selected 7672 part7_70 = [] := by rfl
private theorem select_71 : selected 7672 part7_71 = [] := by rfl
private theorem select_72 : selected 7672 part7_72 = [] := by rfl
private theorem select_73 : selected 7672 part7_73 = [] := by rfl
private theorem select_74 : selected 7672 part7_74 = [] := by rfl
private theorem select_75 : selected 7672 part7_75 = [] := by rfl
private theorem select_76 : selected 7672 part7_76 = [] := by rfl
private theorem select_77 : selected 7672 part7_77 = [] := by rfl
private theorem select_78 : selected 7672 part7_78 = [] := by rfl
private theorem select_79 : selected 7672 part7_79 = [] := by rfl
private theorem select_80 : selected 7672 part7_80 = [] := by rfl
private theorem select_81 : selected 7672 part7_81 = [] := by rfl
private theorem select_82 : selected 7672 part7_82 = [] := by rfl
private theorem select_83 : selected 7672 part7_83 = [] := by rfl
private theorem select_84 : selected 7672 part7_84 = [] := by rfl
private theorem select_85 : selected 7672 part7_85 = [] := by rfl

def localRows : List Entry := hits_12 ++ hits_16 ++ hits_17 ++ hits_21 ++ hits_23 ++ hits_27 ++ hits_31 ++ hits_48
attribute [local irreducible] selected hits_12 hits_16 hits_17 hits_21 hits_23 hits_27 hits_31 hits_48 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 7672 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L83Chart.K7672
