import L30Table
import L33BasePart00
import L33BasePart01
import L33BasePart02
import L33BasePart03
namespace E128.L30
open E128.L29
set_option linter.style.longLine false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def G00 : List Deletions := W000 ++ W001 ++ W002 ++ W003 ++ W004 ++ W005 ++ W006 ++ W007
theorem G00_match : G00.map (fun w => (w.r,w.b)) = part00.map (fun x => (x.mask,x.b)) := by decide +kernel
def G01 : List Deletions := W008 ++ W009 ++ W010 ++ W011 ++ W012 ++ W013 ++ W014 ++ W015
theorem G01_match : G01.map (fun w => (w.r,w.b)) = part01.map (fun x => (x.mask,x.b)) := by decide +kernel
def G02 : List Deletions := W016 ++ W017 ++ W018 ++ W019 ++ W020 ++ W021 ++ W022 ++ W023
theorem G02_match : G02.map (fun w => (w.r,w.b)) = part02.map (fun x => (x.mask,x.b)) := by decide +kernel
def G03 : List Deletions := W024 ++ W025 ++ W026 ++ W027 ++ W028 ++ W029 ++ W030 ++ W031
theorem G03_match : G03.map (fun w => (w.r,w.b)) = part03.map (fun x => (x.mask,x.b)) := by decide +kernel
def G04 : List Deletions := W032 ++ W033 ++ W034 ++ W035 ++ W036 ++ W037 ++ W038 ++ W039
theorem G04_match : G04.map (fun w => (w.r,w.b)) = part04.map (fun x => (x.mask,x.b)) := by decide +kernel
def G05 : List Deletions := W040 ++ W041 ++ W042 ++ W043 ++ W044 ++ W045 ++ W046 ++ W047
theorem G05_match : G05.map (fun w => (w.r,w.b)) = part05.map (fun x => (x.mask,x.b)) := by decide +kernel
def G06 : List Deletions := W048 ++ W049 ++ W050 ++ W051 ++ W052 ++ W053 ++ W054 ++ W055
theorem G06_match : G06.map (fun w => (w.r,w.b)) = part06.map (fun x => (x.mask,x.b)) := by decide +kernel
def G07 : List Deletions := W056 ++ W057 ++ W058 ++ W059 ++ W060 ++ W061 ++ W062 ++ W063
theorem G07_match : G07.map (fun w => (w.r,w.b)) = part07.map (fun x => (x.mask,x.b)) := by decide +kernel
def G08 : List Deletions := W064 ++ W065 ++ W066 ++ W067 ++ W068 ++ W069 ++ W070 ++ W071
theorem G08_match : G08.map (fun w => (w.r,w.b)) = part08.map (fun x => (x.mask,x.b)) := by decide +kernel
def G09 : List Deletions := W072 ++ W073 ++ W074 ++ W075 ++ W076 ++ W077 ++ W078 ++ W079
theorem G09_match : G09.map (fun w => (w.r,w.b)) = part09.map (fun x => (x.mask,x.b)) := by decide +kernel
def G10 : List Deletions := W080 ++ W081 ++ W082 ++ W083 ++ W084 ++ W085 ++ W086 ++ W087
theorem G10_match : G10.map (fun w => (w.r,w.b)) = part10.map (fun x => (x.mask,x.b)) := by decide +kernel
def G11 : List Deletions := W088 ++ W089 ++ W090 ++ W091 ++ W092 ++ W093 ++ W094 ++ W095
theorem G11_match : G11.map (fun w => (w.r,w.b)) = part11.map (fun x => (x.mask,x.b)) := by decide +kernel
def G12 : List Deletions := W096 ++ W097 ++ W098 ++ W099 ++ W100 ++ W101 ++ W102 ++ W103
theorem G12_match : G12.map (fun w => (w.r,w.b)) = part12.map (fun x => (x.mask,x.b)) := by decide +kernel
def G13 : List Deletions := W104 ++ W105 ++ W106 ++ W107 ++ W108 ++ W109 ++ W110 ++ W111
theorem G13_match : G13.map (fun w => (w.r,w.b)) = part13.map (fun x => (x.mask,x.b)) := by decide +kernel
def G14 : List Deletions := W112 ++ W113 ++ W114 ++ W115 ++ W116 ++ W117 ++ W118 ++ W119
theorem G14_match : G14.map (fun w => (w.r,w.b)) = part14.map (fun x => (x.mask,x.b)) := by decide +kernel
def G15 : List Deletions := W120 ++ W121 ++ W122 ++ W123 ++ W124 ++ W125 ++ W126 ++ W127
theorem G15_match : G15.map (fun w => (w.r,w.b)) = part15.map (fun x => (x.mask,x.b)) := by decide +kernel
def G16 : List Deletions := W128 ++ W129 ++ W130 ++ W131 ++ W132 ++ W133 ++ W134 ++ W135
theorem G16_match : G16.map (fun w => (w.r,w.b)) = part16.map (fun x => (x.mask,x.b)) := by decide +kernel
def G17 : List Deletions := W136 ++ W137 ++ W138 ++ W139 ++ W140 ++ W141 ++ W142 ++ W143
theorem G17_match : G17.map (fun w => (w.r,w.b)) = part17.map (fun x => (x.mask,x.b)) := by decide +kernel
def G18 : List Deletions := W144 ++ W145 ++ W146 ++ W147 ++ W148 ++ W149 ++ W150 ++ W151
theorem G18_match : G18.map (fun w => (w.r,w.b)) = part18.map (fun x => (x.mask,x.b)) := by decide +kernel
def G19 : List Deletions := W152 ++ W153 ++ W154 ++ W155 ++ W156 ++ W157 ++ W158 ++ W159
theorem G19_match : G19.map (fun w => (w.r,w.b)) = part19.map (fun x => (x.mask,x.b)) := by decide +kernel
def G20 : List Deletions := W160 ++ W161 ++ W162 ++ W163 ++ W164 ++ W165 ++ W166 ++ W167
theorem G20_match : G20.map (fun w => (w.r,w.b)) = part20.map (fun x => (x.mask,x.b)) := by decide +kernel
def G21 : List Deletions := W168 ++ W169 ++ W170 ++ W171 ++ W172 ++ W173 ++ W174 ++ W175
theorem G21_match : G21.map (fun w => (w.r,w.b)) = part21.map (fun x => (x.mask,x.b)) := by decide +kernel
def G22 : List Deletions := W176 ++ W177 ++ W178 ++ W179 ++ W180 ++ W181 ++ W182 ++ W183
theorem G22_match : G22.map (fun w => (w.r,w.b)) = part22.map (fun x => (x.mask,x.b)) := by decide +kernel
def G23 : List Deletions := W184 ++ W185 ++ W186 ++ W187 ++ W188 ++ W189 ++ W190 ++ W191
theorem G23_match : G23.map (fun w => (w.r,w.b)) = part23.map (fun x => (x.mask,x.b)) := by decide +kernel
def G24 : List Deletions := W192 ++ W193 ++ W194 ++ W195 ++ W196 ++ W197 ++ W198 ++ W199
theorem G24_match : G24.map (fun w => (w.r,w.b)) = part24.map (fun x => (x.mask,x.b)) := by decide +kernel
def G25 : List Deletions := W200 ++ W201 ++ W202 ++ W203 ++ W204 ++ W205 ++ W206 ++ W207
theorem G25_match : G25.map (fun w => (w.r,w.b)) = part25.map (fun x => (x.mask,x.b)) := by decide +kernel
def G26 : List Deletions := W208 ++ W209 ++ W210 ++ W211 ++ W212 ++ W213 ++ W214 ++ W215
theorem G26_match : G26.map (fun w => (w.r,w.b)) = part26.map (fun x => (x.mask,x.b)) := by decide +kernel
def G27 : List Deletions := W216 ++ W217 ++ W218 ++ W219 ++ W220 ++ W221 ++ W222 ++ W223
theorem G27_match : G27.map (fun w => (w.r,w.b)) = part27.map (fun x => (x.mask,x.b)) := by decide +kernel
def G28 : List Deletions := W224 ++ W225 ++ W226 ++ W227 ++ W228 ++ W229 ++ W230 ++ W231
theorem G28_match : G28.map (fun w => (w.r,w.b)) = part28.map (fun x => (x.mask,x.b)) := by decide +kernel
def G29 : List Deletions := W232 ++ W233 ++ W234 ++ W235 ++ W236 ++ W237
theorem G29_match : G29.map (fun w => (w.r,w.b)) = part29.map (fun x => (x.mask,x.b)) := by decide +kernel
def allW : List Deletions := G00 ++ G01 ++ G02 ++ G03 ++ G04 ++ G05 ++ G06 ++ G07 ++ G08 ++ G09 ++ G10 ++ G11 ++ G12 ++ G13 ++ G14 ++ G15 ++ G16 ++ G17 ++ G18 ++ G19 ++ G20 ++ G21 ++ G22 ++ G23 ++ G24 ++ G25 ++ G26 ++ G27 ++ G28 ++ G29
theorem allW_ok : allW.all (deletionsOK low8) = true := by
  simp only [allW,List.all_append,Bool.and_self, G00, G01, G02, G03, G04, G05, G06, G07, G08, G09, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28, G29, W000_ok, W001_ok, W002_ok, W003_ok, W004_ok, W005_ok, W006_ok, W007_ok, W008_ok, W009_ok, W010_ok, W011_ok, W012_ok, W013_ok, W014_ok, W015_ok, W016_ok, W017_ok, W018_ok, W019_ok, W020_ok, W021_ok, W022_ok, W023_ok, W024_ok, W025_ok, W026_ok, W027_ok, W028_ok, W029_ok, W030_ok, W031_ok, W032_ok, W033_ok, W034_ok, W035_ok, W036_ok, W037_ok, W038_ok, W039_ok, W040_ok, W041_ok, W042_ok, W043_ok, W044_ok, W045_ok, W046_ok, W047_ok, W048_ok, W049_ok, W050_ok, W051_ok, W052_ok, W053_ok, W054_ok, W055_ok, W056_ok, W057_ok, W058_ok, W059_ok, W060_ok, W061_ok, W062_ok, W063_ok, W064_ok, W065_ok, W066_ok, W067_ok, W068_ok, W069_ok, W070_ok, W071_ok, W072_ok, W073_ok, W074_ok, W075_ok, W076_ok, W077_ok, W078_ok, W079_ok, W080_ok, W081_ok, W082_ok, W083_ok, W084_ok, W085_ok, W086_ok, W087_ok, W088_ok, W089_ok, W090_ok, W091_ok, W092_ok, W093_ok, W094_ok, W095_ok, W096_ok, W097_ok, W098_ok, W099_ok, W100_ok, W101_ok, W102_ok, W103_ok, W104_ok, W105_ok, W106_ok, W107_ok, W108_ok, W109_ok, W110_ok, W111_ok, W112_ok, W113_ok, W114_ok, W115_ok, W116_ok, W117_ok, W118_ok, W119_ok, W120_ok, W121_ok, W122_ok, W123_ok, W124_ok, W125_ok, W126_ok, W127_ok, W128_ok, W129_ok, W130_ok, W131_ok, W132_ok, W133_ok, W134_ok, W135_ok, W136_ok, W137_ok, W138_ok, W139_ok, W140_ok, W141_ok, W142_ok, W143_ok, W144_ok, W145_ok, W146_ok, W147_ok, W148_ok, W149_ok, W150_ok, W151_ok, W152_ok, W153_ok, W154_ok, W155_ok, W156_ok, W157_ok, W158_ok, W159_ok, W160_ok, W161_ok, W162_ok, W163_ok, W164_ok, W165_ok, W166_ok, W167_ok, W168_ok, W169_ok, W170_ok, W171_ok, W172_ok, W173_ok, W174_ok, W175_ok, W176_ok, W177_ok, W178_ok, W179_ok, W180_ok, W181_ok, W182_ok, W183_ok, W184_ok, W185_ok, W186_ok, W187_ok, W188_ok, W189_ok, W190_ok, W191_ok, W192_ok, W193_ok, W194_ok, W195_ok, W196_ok, W197_ok, W198_ok, W199_ok, W200_ok, W201_ok, W202_ok, W203_ok, W204_ok, W205_ok, W206_ok, W207_ok, W208_ok, W209_ok, W210_ok, W211_ok, W212_ok, W213_ok, W214_ok, W215_ok, W216_ok, W217_ok, W218_ok, W219_ok, W220_ok, W221_ok, W222_ok, W223_ok, W224_ok, W225_ok, W226_ok, W227_ok, W228_ok, W229_ok, W230_ok, W231_ok, W232_ok, W233_ok, W234_ok, W235_ok, W236_ok, W237_ok]
theorem allW_match : allW.map (fun w => (w.r,w.b)) =
    table.map (fun x => (x.mask,x.b)) := by
  simp only [allW,table,List.map_append,G00_match, G01_match, G02_match, G03_match, G04_match, G05_match, G06_match, G07_match, G08_match, G09_match, G10_match, G11_match, G12_match, G13_match, G14_match, G15_match, G16_match, G17_match, G18_match, G19_match, G20_match, G21_match, G22_match, G23_match, G24_match, G25_match, G26_match, G27_match, G28_match, G29_match]

attribute [local irreducible] table BaseBound allW T8 low8
theorem base_of_bounds8 (h : Bounds8) : ∀ x ∈ table, BaseBound x :=
  base_of_deletions h table allW allW_match allW_ok
#print axioms allW_ok
#print axioms allW_match
#print axioms base_of_bounds8
#check base_of_bounds8
end E128.L30
