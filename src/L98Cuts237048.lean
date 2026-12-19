import L46OddProject

namespace E128.L98.K237048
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
  ⟨237048,1334440654591915542993625907202163020,-1,2957603923810655000000000000000000,163508672860256650000000000000000,-442647700263564750000000000000000,74392377625468160800000⟩,
  ⟨237048,1334440654591915542993625911497064746,-1,2957603923810655000000000000000000,163508672860256650000000000000000,-442647700263564750000000000000000,74392377625468455700000⟩,
  ⟨237048,1334440654591915542993625911497064780,-1,2957603923810655000000000000000000,163508672860256650000000000000000,-442647700263564750000000000000000,74392377625468455700000⟩]
private theorem select_12 : selected 237048 part7_12 = hits_12 := by rfl
private theorem select_13 : selected 237048 part7_13 = [] := by rfl
private theorem select_14 : selected 237048 part7_14 = [] := by rfl
private theorem select_15 : selected 237048 part7_15 = [] := by rfl
private theorem select_16 : selected 237048 part7_16 = [] := by rfl
private theorem select_17 : selected 237048 part7_17 = [] := by rfl
private theorem select_18 : selected 237048 part7_18 = [] := by rfl
private theorem select_19 : selected 237048 part7_19 = [] := by rfl
def hits_20 : List Entry := [
  ⟨237048,255,1,2957609596737396000000000000000000,-163500781143395050000000000000000,-442745119125137050000000000000000,103088209178524952000000⟩]
private theorem select_20 : selected 237048 part7_20 = hits_20 := by rfl
def hits_21 : List Entry := [
  ⟨237048,1334440654591915542993625911497130240,-1,2957609596737396000000000000000000,163500781143395050000000000000000,-442745119125137050000000000000000,108736208172830733000000⟩,
  ⟨237048,1334440654591915542993625911497130244,-1,2957603923810655000000000000000000,163508672860256650000000000000000,-442647700263564750000000000000000,66321591685622651600000⟩,
  ⟨237048,1334440654591915542993625911497130256,-1,2957603923810655000000000000000000,163508672860256650000000000000000,-442647700263564750000000000000000,66321591685622885800000⟩,
  ⟨237048,1334440654591915542993625911497130242,-1,2957603923810655000000000000000000,163508672860256650000000000000000,-442647700263564750000000000000000,66321591685622651600000⟩,
  ⟨237048,1334440654590706617173729807328870657,-1,2955279847627338500000000000000000,157048522158973500000000000000000,-349652489018609850000000000000000,60471841642175576700000⟩,
  ⟨237048,1334440654591910820627141942323511297,-1,2955279847627338500000000000000000,157048522158973500000000000000000,-349652489018609850000000000000000,60471841642175290500000⟩,
  ⟨237048,1334440575363753028729005739169874177,-1,2955279847627338500000000000000000,157048522158973500000000000000000,-349652489018609850000000000000000,60471841642175680800000⟩]
private theorem select_21 : selected 237048 part7_21 = hits_21 := by rfl
def hits_22 : List Entry := [
  ⟨237048,495,1,2957609596737396000000000000000000,-163500781143395050000000000000000,-442745119125137050000000000000000,82991415536530239300000⟩,
  ⟨237048,18446744073709551869,1,2957609596737396000000000000000000,-163500781143395050000000000000000,-442745119125137050000000000000000,82991415536529909700000⟩,
  ⟨237048,1334440654591915542993625911497129988,-1,2957609596737396000000000000000000,163500781143395050000000000000000,-442745119125137050000000000000000,86613253238040505100000⟩,
  ⟨237048,1334440654591915542993625911497130000,-1,2957609596737396000000000000000000,163500781143395050000000000000000,-442745119125137050000000000000000,86613253238040505100000⟩]
private theorem select_22 : selected 237048 part7_22 = hits_22 := by rfl
private theorem select_23 : selected 237048 part7_23 = [] := by rfl
private theorem select_24 : selected 237048 part7_24 = [] := by rfl
private theorem select_25 : selected 237048 part7_25 = [] := by rfl
private theorem select_26 : selected 237048 part7_26 = [] := by rfl
private theorem select_27 : selected 237048 part7_27 = [] := by rfl
def hits_28 : List Entry := [
  ⟨237048,1334440575363753028729005739169874177,0,2954540648866604000000000000000000,0,-416782124864897000000000000000000,68704232806606636100000⟩,
  ⟨237048,1334440654591910820627141942323511297,0,2954540648866604000000000000000000,0,-416782124864897000000000000000000,68704232806606410600000⟩,
  ⟨237048,1334440575362539362096446745423708417,0,2954540648866604000000000000000000,0,-416782124864897000000000000000000,68704232806606601500000⟩]
private theorem select_28 : selected 237048 part7_28 = hits_28 := by rfl
private theorem select_29 : selected 237048 part7_29 = [] := by rfl
private theorem select_30 : selected 237048 part7_30 = [] := by rfl
private theorem select_31 : selected 237048 part7_31 = [] := by rfl
private theorem select_32 : selected 237048 part7_32 = [] := by rfl
private theorem select_33 : selected 237048 part7_33 = [] := by rfl
private theorem select_34 : selected 237048 part7_34 = [] := by rfl
private theorem select_35 : selected 237048 part7_35 = [] := by rfl
private theorem select_36 : selected 237048 part7_36 = [] := by rfl
private theorem select_37 : selected 237048 part7_37 = [] := by rfl
private theorem select_38 : selected 237048 part7_38 = [] := by rfl
private theorem select_39 : selected 237048 part7_39 = [] := by rfl
private theorem select_40 : selected 237048 part7_40 = [] := by rfl
private theorem select_41 : selected 237048 part7_41 = [] := by rfl
private theorem select_42 : selected 237048 part7_42 = [] := by rfl
private theorem select_43 : selected 237048 part7_43 = [] := by rfl
private theorem select_44 : selected 237048 part7_44 = [] := by rfl
private theorem select_45 : selected 237048 part7_45 = [] := by rfl
private theorem select_46 : selected 237048 part7_46 = [] := by rfl
private theorem select_47 : selected 237048 part7_47 = [] := by rfl
private theorem select_48 : selected 237048 part7_48 = [] := by rfl
private theorem select_49 : selected 237048 part7_49 = [] := by rfl
private theorem select_50 : selected 237048 part7_50 = [] := by rfl
private theorem select_51 : selected 237048 part7_51 = [] := by rfl
private theorem select_52 : selected 237048 part7_52 = [] := by rfl
private theorem select_53 : selected 237048 part7_53 = [] := by rfl
private theorem select_54 : selected 237048 part7_54 = [] := by rfl
private theorem select_55 : selected 237048 part7_55 = [] := by rfl
private theorem select_56 : selected 237048 part7_56 = [] := by rfl
private theorem select_57 : selected 237048 part7_57 = [] := by rfl
private theorem select_58 : selected 237048 part7_58 = [] := by rfl
private theorem select_59 : selected 237048 part7_59 = [] := by rfl
private theorem select_60 : selected 237048 part7_60 = [] := by rfl
private theorem select_61 : selected 237048 part7_61 = [] := by rfl
private theorem select_62 : selected 237048 part7_62 = [] := by rfl
private theorem select_63 : selected 237048 part7_63 = [] := by rfl
private theorem select_64 : selected 237048 part7_64 = [] := by rfl
private theorem select_65 : selected 237048 part7_65 = [] := by rfl
private theorem select_66 : selected 237048 part7_66 = [] := by rfl
private theorem select_67 : selected 237048 part7_67 = [] := by rfl
private theorem select_68 : selected 237048 part7_68 = [] := by rfl
private theorem select_69 : selected 237048 part7_69 = [] := by rfl
private theorem select_70 : selected 237048 part7_70 = [] := by rfl
private theorem select_71 : selected 237048 part7_71 = [] := by rfl
private theorem select_72 : selected 237048 part7_72 = [] := by rfl
private theorem select_73 : selected 237048 part7_73 = [] := by rfl
private theorem select_74 : selected 237048 part7_74 = [] := by rfl
private theorem select_75 : selected 237048 part7_75 = [] := by rfl
private theorem select_76 : selected 237048 part7_76 = [] := by rfl
private theorem select_77 : selected 237048 part7_77 = [] := by rfl
private theorem select_78 : selected 237048 part7_78 = [] := by rfl
private theorem select_79 : selected 237048 part7_79 = [] := by rfl
private theorem select_80 : selected 237048 part7_80 = [] := by rfl
private theorem select_81 : selected 237048 part7_81 = [] := by rfl
private theorem select_82 : selected 237048 part7_82 = [] := by rfl
private theorem select_83 : selected 237048 part7_83 = [] := by rfl
private theorem select_84 : selected 237048 part7_84 = [] := by rfl
private theorem select_85 : selected 237048 part7_85 = [] := by rfl

def localRows : List Entry := hits_12 ++ hits_20 ++ hits_21 ++ hits_22 ++ hits_28
attribute [local irreducible] selected hits_12 hits_20 hits_21 hits_22 hits_28 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 237048 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L98.K237048
