import L46OddProject

namespace E128.L83Chart.K39416
noncomputable section
set_option linter.style.longLine false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

open E128.L42Cut (Entry selected)
open E128.L46Odd.Data

private theorem select_add (k : ℕ) (u v : List Entry) :
    selected k (u ++ v) = selected k u ++ selected k v := by
  simp only [selected,List.filter_append]

private theorem select_12 : selected 39416 part7_12 = [] := by rfl
def hits_13 : List Entry := [
  ⟨39416,1334440654591917018733151816851128592,-1,2920131320873627000000000000000000,71344013891894850000000000000000,3403001375447365000000000000000000,77430982205457963800000⟩]
private theorem select_13 : selected 39416 part7_13 = hits_13 := by rfl
private theorem select_14 : selected 39416 part7_14 = [] := by rfl
def hits_15 : List Entry := [
  ⟨39416,1334440654591915911928507394278097152,-1,2927169811918348500000000000000000,88642084610442800000000000000000,2117475410340941500000000000000000,91020043309352465600000⟩,
  ⟨39416,1334440654282432082698783042947776682,-1,2922627385977513500000000000000000,0,1757343056593489500000000000000000,62344492691549435400000⟩]
private theorem select_15 : selected 39416 part7_15 = hits_15 := by rfl
def hits_16 : List Entry := [
  ⟨39416,73786976294838272239,1,2920131320873627000000000000000000,-71344013891894850000000000000000,3403001375447365000000000000000000,78075372663104509300000⟩,
  ⟨39416,295147905179352891643,1,2920131320873627000000000000000000,-71344013891894850000000000000000,3403001375447365000000000000000000,78075372663104509300000⟩,
  ⟨39416,295147905179352826363,1,2920131320873627000000000000000000,-71344013891894850000000000000000,3403001375447365000000000000000000,78075372663104509300000⟩]
private theorem select_16 : selected 39416 part7_16 = hits_16 := by rfl
private theorem select_17 : selected 39416 part7_17 = [] := by rfl
private theorem select_18 : selected 39416 part7_18 = [] := by rfl
def hits_19 : List Entry := [
  ⟨39416,1329227996094400882797492301843202309,1,2928565367375664000000000000000000,8917476132519475000000,762990792855510500000000000000000,80409363582531652400000⟩,
  ⟨39416,1329227996094400882797492301843202321,1,2928565367375664000000000000000000,8917476132519475000000,762990792855510500000000000000000,80409363582531565700000⟩,
  ⟨39416,1180591620717411303679,1,2927169811918348500000000000000000,-88642084610442800000000000000000,2117475410340941500000000000000000,91911763090476907700000⟩]
private theorem select_19 : selected 39416 part7_19 = hits_19 := by rfl
private theorem select_20 : selected 39416 part7_20 = [] := by rfl
def hits_21 : List Entry := [
  ⟨39416,5192296859745229187952505851543802,-1,2918053554463385000000000000000000,9878469570123725000000,2792493727695145500000000000000000,90830168226127324500000⟩,
  ⟨39416,5192296859745007827023621336924398,-1,2918053554463385000000000000000000,9878469570123725000000,2792493727695145500000000000000000,90830168226127584700000⟩,
  ⟨39416,20282409609628415504937264349678,-1,2918053554463385000000000000000000,9878469570123725000000,2792493727695145500000000000000000,90830168226127341900000⟩]
private theorem select_21 : selected 39416 part7_21 = hits_21 := by rfl
def hits_22 : List Entry := [
  ⟨39416,20282409609849776433821778969082,-1,2918053554463385000000000000000000,9878469570123725000000,2792493727695145500000000000000000,90830168226126821500000⟩]
private theorem select_22 : selected 39416 part7_22 = hits_22 := by rfl
def hits_23 : List Entry := [
  ⟨39416,65791,1,2941388404073718500000000000000000,-2074729277268261500000,-649251848880322500000000000000000,113976945418152089000000⟩,
  ⟨39416,511,1,2941388404073718500000000000000000,-2074729277268261500000,-649251848880322500000000000000000,113976945418152089000000⟩,
  ⟨39416,1329248357732171863332175605837857029,1,2918053554463385000000000000000000,-9878469570123725000000,2792493727695145500000000000000000,91718153335345574400000⟩]
private theorem select_23 : selected 39416 part7_23 = hits_23 := by rfl
private theorem select_24 : selected 39416 part7_24 = [] := by rfl
private theorem select_25 : selected 39416 part7_25 = [] := by rfl
private theorem select_26 : selected 39416 part7_26 = [] := by rfl
def hits_27 : List Entry := [
  ⟨39416,20282409609628415504937264349678,0,2917747324568748500000000000000000,-32667546234357770000000000000000,3416603577617168000000000000000000,83524758585656923300000⟩,
  ⟨39416,5192296859745007827023621336924398,0,2917747324568748500000000000000000,-32667546234357770000000000000000,3416603577617168000000000000000000,83524758585657235500000⟩,
  ⟨39416,20282409609849776433821778969082,0,2917747324568748500000000000000000,-32667546234357770000000000000000,3416603577617168000000000000000000,83524758585657235500000⟩,
  ⟨39416,1334440654591917092520128111689400320,-1,2941388404073718500000000000000000,-2074729277268261500000,-649251848880322500000000000000000,112608870494611008000000⟩,
  ⟨39416,1334440654591917092520128111689335040,-1,2941388404073718500000000000000000,-2074729277268261500000,-649251848880322500000000000000000,112608870494610245000000⟩]
private theorem select_27 : selected 39416 part7_27 = hits_27 := by rfl
private theorem select_28 : selected 39416 part7_28 = [] := by rfl
private theorem select_29 : selected 39416 part7_29 = [] := by rfl
private theorem select_30 : selected 39416 part7_30 = [] := by rfl
private theorem select_31 : selected 39416 part7_31 = [] := by rfl
def hits_32 : List Entry := [
  ⟨39416,511,1,2940649386429468500000000000000000,-2114866441693674500000,-585436365926769500000000000000000,114358787273545742000000⟩,
  ⟨39416,65791,1,2940649386429468500000000000000000,-2114866441693674500000,-585436365926769500000000000000000,114358787273545742000000⟩]
private theorem select_32 : selected 39416 part7_32 = hits_32 := by rfl
private theorem select_33 : selected 39416 part7_33 = [] := by rfl
private theorem select_34 : selected 39416 part7_34 = [] := by rfl
def hits_35 : List Entry := [
  ⟨39416,65791,1,2941025158254180000000000000000000,1626303258728256500,-618088007366968000000000000000000,114175820690757823000000⟩,
  ⟨39416,511,1,2941025158254180000000000000000000,1626303258728256500,-618088007366968000000000000000000,114175820690757407000000⟩]
private theorem select_35 : selected 39416 part7_35 = hits_35 := by rfl
private theorem select_36 : selected 39416 part7_36 = [] := by rfl
private theorem select_37 : selected 39416 part7_37 = [] := by rfl
private theorem select_38 : selected 39416 part7_38 = [] := by rfl
private theorem select_39 : selected 39416 part7_39 = [] := by rfl
private theorem select_40 : selected 39416 part7_40 = [] := by rfl
private theorem select_41 : selected 39416 part7_41 = [] := by rfl
private theorem select_42 : selected 39416 part7_42 = [] := by rfl
private theorem select_43 : selected 39416 part7_43 = [] := by rfl
private theorem select_44 : selected 39416 part7_44 = [] := by rfl
private theorem select_45 : selected 39416 part7_45 = [] := by rfl
private theorem select_46 : selected 39416 part7_46 = [] := by rfl
private theorem select_47 : selected 39416 part7_47 = [] := by rfl
private theorem select_48 : selected 39416 part7_48 = [] := by rfl
private theorem select_49 : selected 39416 part7_49 = [] := by rfl
private theorem select_50 : selected 39416 part7_50 = [] := by rfl
private theorem select_51 : selected 39416 part7_51 = [] := by rfl
private theorem select_52 : selected 39416 part7_52 = [] := by rfl
private theorem select_53 : selected 39416 part7_53 = [] := by rfl
private theorem select_54 : selected 39416 part7_54 = [] := by rfl
private theorem select_55 : selected 39416 part7_55 = [] := by rfl
private theorem select_56 : selected 39416 part7_56 = [] := by rfl
private theorem select_57 : selected 39416 part7_57 = [] := by rfl
private theorem select_58 : selected 39416 part7_58 = [] := by rfl
private theorem select_59 : selected 39416 part7_59 = [] := by rfl
private theorem select_60 : selected 39416 part7_60 = [] := by rfl
private theorem select_61 : selected 39416 part7_61 = [] := by rfl
private theorem select_62 : selected 39416 part7_62 = [] := by rfl
private theorem select_63 : selected 39416 part7_63 = [] := by rfl
private theorem select_64 : selected 39416 part7_64 = [] := by rfl
private theorem select_65 : selected 39416 part7_65 = [] := by rfl
private theorem select_66 : selected 39416 part7_66 = [] := by rfl
private theorem select_67 : selected 39416 part7_67 = [] := by rfl
private theorem select_68 : selected 39416 part7_68 = [] := by rfl
private theorem select_69 : selected 39416 part7_69 = [] := by rfl
private theorem select_70 : selected 39416 part7_70 = [] := by rfl
private theorem select_71 : selected 39416 part7_71 = [] := by rfl
private theorem select_72 : selected 39416 part7_72 = [] := by rfl
private theorem select_73 : selected 39416 part7_73 = [] := by rfl
private theorem select_74 : selected 39416 part7_74 = [] := by rfl
private theorem select_75 : selected 39416 part7_75 = [] := by rfl
private theorem select_76 : selected 39416 part7_76 = [] := by rfl
private theorem select_77 : selected 39416 part7_77 = [] := by rfl
private theorem select_78 : selected 39416 part7_78 = [] := by rfl
private theorem select_79 : selected 39416 part7_79 = [] := by rfl
private theorem select_80 : selected 39416 part7_80 = [] := by rfl
private theorem select_81 : selected 39416 part7_81 = [] := by rfl
private theorem select_82 : selected 39416 part7_82 = [] := by rfl
private theorem select_83 : selected 39416 part7_83 = [] := by rfl
private theorem select_84 : selected 39416 part7_84 = [] := by rfl
private theorem select_85 : selected 39416 part7_85 = [] := by rfl

def localRows : List Entry := hits_13 ++ hits_15 ++ hits_16 ++ hits_19 ++ hits_21 ++ hits_22 ++ hits_23 ++ hits_27 ++ hits_32 ++ hits_35
attribute [local irreducible] selected hits_13 hits_15 hits_16 hits_19 hits_21 hits_22 hits_23 hits_27 hits_32 hits_35 part7_12 part7_13 part7_14 part7_15 part7_16 part7_17 part7_18 part7_19 part7_20 part7_21 part7_22 part7_23 part7_24 part7_25 part7_26 part7_27 part7_28 part7_29 part7_30 part7_31 part7_32 part7_33 part7_34 part7_35 part7_36 part7_37 part7_38 part7_39 part7_40 part7_41 part7_42 part7_43 part7_44 part7_45 part7_46 part7_47 part7_48 part7_49 part7_50 part7_51 part7_52 part7_53 part7_54 part7_55 part7_56 part7_57 part7_58 part7_59 part7_60 part7_61 part7_62 part7_63 part7_64 part7_65 part7_66 part7_67 part7_68 part7_69 part7_70 part7_71 part7_72 part7_73 part7_74 part7_75 part7_76 part7_77 part7_78 part7_79 part7_80 part7_81 part7_82 part7_83 part7_84 part7_85
theorem extracted : selected 39416 entries7 = localRows := by
  simp only [entries7,localRows,select_add,List.append_nil,List.nil_append,
    select_12,select_13,select_14,select_15,select_16,select_17,select_18,select_19,select_20,select_21,select_22,select_23,select_24,select_25,select_26,select_27,select_28,select_29,select_30,select_31,select_32,select_33,select_34,select_35,select_36,select_37,select_38,select_39,select_40,select_41,select_42,select_43,select_44,select_45,select_46,select_47,select_48,select_49,select_50,select_51,select_52,select_53,select_54,select_55,select_56,select_57,select_58,select_59,select_60,select_61,select_62,select_63,select_64,select_65,select_66,select_67,select_68,select_69,select_70,select_71,select_72,select_73,select_74,select_75,select_76,select_77,select_78,select_79,select_80,select_81,select_82,select_83,select_84,select_85]

#print axioms extracted
end
end E128.L83Chart.K39416
