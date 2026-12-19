import E128.SRSound
import E128.Cert01933Tab
import E128.Cert01933Val
import E128.Cert01933P00
import E128.Cert01933P01
import E128.Cert01933P02
import E128.Cert01933P03
import E128.Cert01933P04
import E128.Cert01933P05
import E128.Cert01933P06
import E128.Cert01933P07
import E128.Cert01933P08
import E128.Cert01933P09
import E128.Cert01933P10
import E128.Cert01933P11
import E128.Cert01933P12
import E128.Cert01933P13
import E128.Cert01933P14
import E128.Cert01933P15
import E128.Cert01933P16
import E128.Cert01933P17
import E128.Cert01933P18
import E128.Cert01933P19
import E128.Cert01933P20
import E128.Cert01933P21
import E128.Cert01933P22
import E128.Cert01933P23
import E128.Cert01933P24
import E128.Cert01933P25
import E128.Cert01933P26
import E128.Cert01933P27
import E128.Cert01933P28
import E128.Cert01933P29
import E128.Cert01933P30
import E128.Cert01933P31
import E128.Cert01933P32
import E128.Cert01933P33
import E128.Cert01933P34
import E128.Cert01933P35
import E128.Cert01933P36
import E128.Cert01933P37
import E128.Cert01933P38
import E128.Cert01933P39
import E128.Cert01933P40
import E128.Cert01933P41
import E128.Cert01933P42
import E128.Cert01933P43
import E128.Cert01933P44
import E128.Cert01933P45
import E128.Cert01933P46
import E128.Cert01933P47
import E128.Cert01933P48
import E128.Cert01933P49
import E128.Cert01933P50
import E128.Cert01933P51
import E128.Cert01933P52
import E128.Cert01933P53
import E128.Cert01933P54
import E128.Cert01933P55
import E128.Cert01933P56
import E128.Cert01933P57
import E128.Cert01933P58
import E128.Cert01933P59
import E128.Cert01933P60
import E128.Cert01933P61
import E128.Cert01933P62
import E128.Cert01933P63
import E128.Cert01933P64

/-!
# Note 218b, D ≤ 0.1933 (eight labels, rows of note 218b), checked by the kernel

The orbit sums of the rounded certificate `cert8_sr_01933.json` are computed in the piece modules
`Cert01933Pxx` (`run … = some a`, by `decide +kernel`, on the piece partition of phase 6); the
certificate, the row parameters and the validity chains are checked in `Cert01933Tab` and
`Cert01933Val`; `SRSound.certSR_sound` turns the checks into the theorem.
-/

namespace E128.Eight

noncomputable def AL01933 : List (ℕ × ℕ) := [a01933_0, a01933_1, a01933_2, a01933_3, a01933_4, a01933_5, a01933_6, a01933_7, a01933_8, a01933_9, a01933_10, a01933_11, a01933_12, a01933_13, a01933_14, a01933_15, a01933_16, a01933_17, a01933_18, a01933_19, a01933_20, a01933_21, a01933_22, a01933_23, a01933_24, a01933_25, a01933_26, a01933_27, a01933_28, a01933_29, a01933_30, a01933_31, a01933_32, a01933_33, a01933_34, a01933_35, a01933_36, a01933_37, a01933_38, a01933_39, a01933_40, a01933_41, a01933_42, a01933_43, a01933_44, a01933_45, a01933_46, a01933_47, a01933_48, a01933_49, a01933_50, a01933_51, a01933_52, a01933_53, a01933_54, a01933_55, a01933_56, a01933_57, a01933_58, a01933_59, a01933_60, a01933_61, a01933_62, a01933_63, a01933_64, a01933_65, a01933_66, a01933_67, a01933_68, a01933_69, a01933_70, a01933_71, a01933_72, a01933_73, a01933_74, a01933_75, a01933_76, a01933_77, a01933_78, a01933_79, a01933_80, a01933_81, a01933_82, a01933_83, a01933_84, a01933_85, a01933_86, a01933_87, a01933_88, a01933_89, a01933_90, a01933_91, a01933_92, a01933_93, a01933_94, a01933_95, a01933_96, a01933_97, a01933_98, a01933_99, a01933_100, a01933_101, a01933_102, a01933_103, a01933_104, a01933_105, a01933_106, a01933_107, a01933_108, a01933_109, a01933_110, a01933_111, a01933_112, a01933_113, a01933_114, a01933_115, a01933_116, a01933_117, a01933_118, a01933_119, a01933_120, a01933_121, a01933_122, a01933_123, a01933_124, a01933_125, a01933_126, a01933_127, a01933_128, a01933_129, a01933_130, a01933_131, a01933_132, a01933_133, a01933_134, a01933_135, a01933_136, a01933_137, a01933_138, a01933_139, a01933_140, a01933_141, a01933_142, a01933_143, a01933_144, a01933_145, a01933_146, a01933_147, a01933_148, a01933_149, a01933_150, a01933_151, a01933_152, a01933_153, a01933_154, a01933_155, a01933_156, a01933_157, a01933_158, a01933_159, a01933_160, a01933_161, a01933_162, a01933_163, a01933_164, a01933_165, a01933_166, a01933_167, a01933_168, a01933_169, a01933_170, a01933_171, a01933_172, a01933_173, a01933_174, a01933_175, a01933_176, a01933_177, a01933_178, a01933_179, a01933_180, a01933_181, a01933_182, a01933_183, a01933_184, a01933_185, a01933_186, a01933_187, a01933_188, a01933_189, a01933_190, a01933_191, a01933_192, a01933_193, a01933_194, a01933_195, a01933_196, a01933_197, a01933_198, a01933_199, a01933_200, a01933_201, a01933_202, a01933_203, a01933_204, a01933_205, a01933_206, a01933_207, a01933_208, a01933_209, a01933_210, a01933_211, a01933_212, a01933_213, a01933_214, a01933_215, a01933_216, a01933_217, a01933_218, a01933_219, a01933_220, a01933_221, a01933_222, a01933_223, a01933_224, a01933_225, a01933_226, a01933_227, a01933_228, a01933_229, a01933_230, a01933_231, a01933_232, a01933_233, a01933_234, a01933_235, a01933_236, a01933_237, a01933_238, a01933_239, a01933_240, a01933_241, a01933_242, a01933_243, a01933_244, a01933_245, a01933_246, a01933_247, a01933_248, a01933_249, a01933_250, a01933_251, a01933_252, a01933_253, a01933_254, a01933_255, a01933_256, a01933_257, a01933_258, a01933_259, a01933_260, a01933_261, a01933_262, a01933_263, a01933_264, a01933_265, a01933_266, a01933_267, a01933_268, a01933_269, a01933_270, a01933_271, a01933_272, a01933_273, a01933_274, a01933_275, a01933_276, a01933_277, a01933_278, a01933_279, a01933_280, a01933_281, a01933_282, a01933_283, a01933_284, a01933_285, a01933_286, a01933_287, a01933_288, a01933_289, a01933_290, a01933_291, a01933_292, a01933_293, a01933_294, a01933_295, a01933_296, a01933_297, a01933_298, a01933_299, a01933_300, a01933_301, a01933_302, a01933_303, a01933_304, a01933_305, a01933_306, a01933_307, a01933_308, a01933_309, a01933_310, a01933_311, a01933_312, a01933_313, a01933_314, a01933_315, a01933_316, a01933_317, a01933_318, a01933_319, a01933_320, a01933_321, a01933_322]

theorem runs_01933 : List.Forall₂ (fun p a => run C01933 T01933 p = some a) PL01925 AL01933 := by
  unfold PL01925 AL01933
  refine .cons pc01933_0 ?_
  refine .cons pc01933_1 ?_
  refine .cons pc01933_2 ?_
  refine .cons pc01933_3 ?_
  refine .cons pc01933_4 ?_
  refine .cons pc01933_5 ?_
  refine .cons pc01933_6 ?_
  refine .cons pc01933_7 ?_
  refine .cons pc01933_8 ?_
  refine .cons pc01933_9 ?_
  refine .cons pc01933_10 ?_
  refine .cons pc01933_11 ?_
  refine .cons pc01933_12 ?_
  refine .cons pc01933_13 ?_
  refine .cons pc01933_14 ?_
  refine .cons pc01933_15 ?_
  refine .cons pc01933_16 ?_
  refine .cons pc01933_17 ?_
  refine .cons pc01933_18 ?_
  refine .cons pc01933_19 ?_
  refine .cons pc01933_20 ?_
  refine .cons pc01933_21 ?_
  refine .cons pc01933_22 ?_
  refine .cons pc01933_23 ?_
  refine .cons pc01933_24 ?_
  refine .cons pc01933_25 ?_
  refine .cons pc01933_26 ?_
  refine .cons pc01933_27 ?_
  refine .cons pc01933_28 ?_
  refine .cons pc01933_29 ?_
  refine .cons pc01933_30 ?_
  refine .cons pc01933_31 ?_
  refine .cons pc01933_32 ?_
  refine .cons pc01933_33 ?_
  refine .cons pc01933_34 ?_
  refine .cons pc01933_35 ?_
  refine .cons pc01933_36 ?_
  refine .cons pc01933_37 ?_
  refine .cons pc01933_38 ?_
  refine .cons pc01933_39 ?_
  refine .cons pc01933_40 ?_
  refine .cons pc01933_41 ?_
  refine .cons pc01933_42 ?_
  refine .cons pc01933_43 ?_
  refine .cons pc01933_44 ?_
  refine .cons pc01933_45 ?_
  refine .cons pc01933_46 ?_
  refine .cons pc01933_47 ?_
  refine .cons pc01933_48 ?_
  refine .cons pc01933_49 ?_
  refine .cons pc01933_50 ?_
  refine .cons pc01933_51 ?_
  refine .cons pc01933_52 ?_
  refine .cons pc01933_53 ?_
  refine .cons pc01933_54 ?_
  refine .cons pc01933_55 ?_
  refine .cons pc01933_56 ?_
  refine .cons pc01933_57 ?_
  refine .cons pc01933_58 ?_
  refine .cons pc01933_59 ?_
  refine .cons pc01933_60 ?_
  refine .cons pc01933_61 ?_
  refine .cons pc01933_62 ?_
  refine .cons pc01933_63 ?_
  refine .cons pc01933_64 ?_
  refine .cons pc01933_65 ?_
  refine .cons pc01933_66 ?_
  refine .cons pc01933_67 ?_
  refine .cons pc01933_68 ?_
  refine .cons pc01933_69 ?_
  refine .cons pc01933_70 ?_
  refine .cons pc01933_71 ?_
  refine .cons pc01933_72 ?_
  refine .cons pc01933_73 ?_
  refine .cons pc01933_74 ?_
  refine .cons pc01933_75 ?_
  refine .cons pc01933_76 ?_
  refine .cons pc01933_77 ?_
  refine .cons pc01933_78 ?_
  refine .cons pc01933_79 ?_
  refine .cons pc01933_80 ?_
  refine .cons pc01933_81 ?_
  refine .cons pc01933_82 ?_
  refine .cons pc01933_83 ?_
  refine .cons pc01933_84 ?_
  refine .cons pc01933_85 ?_
  refine .cons pc01933_86 ?_
  refine .cons pc01933_87 ?_
  refine .cons pc01933_88 ?_
  refine .cons pc01933_89 ?_
  refine .cons pc01933_90 ?_
  refine .cons pc01933_91 ?_
  refine .cons pc01933_92 ?_
  refine .cons pc01933_93 ?_
  refine .cons pc01933_94 ?_
  refine .cons pc01933_95 ?_
  refine .cons pc01933_96 ?_
  refine .cons pc01933_97 ?_
  refine .cons pc01933_98 ?_
  refine .cons pc01933_99 ?_
  refine .cons pc01933_100 ?_
  refine .cons pc01933_101 ?_
  refine .cons pc01933_102 ?_
  refine .cons pc01933_103 ?_
  refine .cons pc01933_104 ?_
  refine .cons pc01933_105 ?_
  refine .cons pc01933_106 ?_
  refine .cons pc01933_107 ?_
  refine .cons pc01933_108 ?_
  refine .cons pc01933_109 ?_
  refine .cons pc01933_110 ?_
  refine .cons pc01933_111 ?_
  refine .cons pc01933_112 ?_
  refine .cons pc01933_113 ?_
  refine .cons pc01933_114 ?_
  refine .cons pc01933_115 ?_
  refine .cons pc01933_116 ?_
  refine .cons pc01933_117 ?_
  refine .cons pc01933_118 ?_
  refine .cons pc01933_119 ?_
  refine .cons pc01933_120 ?_
  refine .cons pc01933_121 ?_
  refine .cons pc01933_122 ?_
  refine .cons pc01933_123 ?_
  refine .cons pc01933_124 ?_
  refine .cons pc01933_125 ?_
  refine .cons pc01933_126 ?_
  refine .cons pc01933_127 ?_
  refine .cons pc01933_128 ?_
  refine .cons pc01933_129 ?_
  refine .cons pc01933_130 ?_
  refine .cons pc01933_131 ?_
  refine .cons pc01933_132 ?_
  refine .cons pc01933_133 ?_
  refine .cons pc01933_134 ?_
  refine .cons pc01933_135 ?_
  refine .cons pc01933_136 ?_
  refine .cons pc01933_137 ?_
  refine .cons pc01933_138 ?_
  refine .cons pc01933_139 ?_
  refine .cons pc01933_140 ?_
  refine .cons pc01933_141 ?_
  refine .cons pc01933_142 ?_
  refine .cons pc01933_143 ?_
  refine .cons pc01933_144 ?_
  refine .cons pc01933_145 ?_
  refine .cons pc01933_146 ?_
  refine .cons pc01933_147 ?_
  refine .cons pc01933_148 ?_
  refine .cons pc01933_149 ?_
  refine .cons pc01933_150 ?_
  refine .cons pc01933_151 ?_
  refine .cons pc01933_152 ?_
  refine .cons pc01933_153 ?_
  refine .cons pc01933_154 ?_
  refine .cons pc01933_155 ?_
  refine .cons pc01933_156 ?_
  refine .cons pc01933_157 ?_
  refine .cons pc01933_158 ?_
  refine .cons pc01933_159 ?_
  refine .cons pc01933_160 ?_
  refine .cons pc01933_161 ?_
  refine .cons pc01933_162 ?_
  refine .cons pc01933_163 ?_
  refine .cons pc01933_164 ?_
  refine .cons pc01933_165 ?_
  refine .cons pc01933_166 ?_
  refine .cons pc01933_167 ?_
  refine .cons pc01933_168 ?_
  refine .cons pc01933_169 ?_
  refine .cons pc01933_170 ?_
  refine .cons pc01933_171 ?_
  refine .cons pc01933_172 ?_
  refine .cons pc01933_173 ?_
  refine .cons pc01933_174 ?_
  refine .cons pc01933_175 ?_
  refine .cons pc01933_176 ?_
  refine .cons pc01933_177 ?_
  refine .cons pc01933_178 ?_
  refine .cons pc01933_179 ?_
  refine .cons pc01933_180 ?_
  refine .cons pc01933_181 ?_
  refine .cons pc01933_182 ?_
  refine .cons pc01933_183 ?_
  refine .cons pc01933_184 ?_
  refine .cons pc01933_185 ?_
  refine .cons pc01933_186 ?_
  refine .cons pc01933_187 ?_
  refine .cons pc01933_188 ?_
  refine .cons pc01933_189 ?_
  refine .cons pc01933_190 ?_
  refine .cons pc01933_191 ?_
  refine .cons pc01933_192 ?_
  refine .cons pc01933_193 ?_
  refine .cons pc01933_194 ?_
  refine .cons pc01933_195 ?_
  refine .cons pc01933_196 ?_
  refine .cons pc01933_197 ?_
  refine .cons pc01933_198 ?_
  refine .cons pc01933_199 ?_
  refine .cons pc01933_200 ?_
  refine .cons pc01933_201 ?_
  refine .cons pc01933_202 ?_
  refine .cons pc01933_203 ?_
  refine .cons pc01933_204 ?_
  refine .cons pc01933_205 ?_
  refine .cons pc01933_206 ?_
  refine .cons pc01933_207 ?_
  refine .cons pc01933_208 ?_
  refine .cons pc01933_209 ?_
  refine .cons pc01933_210 ?_
  refine .cons pc01933_211 ?_
  refine .cons pc01933_212 ?_
  refine .cons pc01933_213 ?_
  refine .cons pc01933_214 ?_
  refine .cons pc01933_215 ?_
  refine .cons pc01933_216 ?_
  refine .cons pc01933_217 ?_
  refine .cons pc01933_218 ?_
  refine .cons pc01933_219 ?_
  refine .cons pc01933_220 ?_
  refine .cons pc01933_221 ?_
  refine .cons pc01933_222 ?_
  refine .cons pc01933_223 ?_
  refine .cons pc01933_224 ?_
  refine .cons pc01933_225 ?_
  refine .cons pc01933_226 ?_
  refine .cons pc01933_227 ?_
  refine .cons pc01933_228 ?_
  refine .cons pc01933_229 ?_
  refine .cons pc01933_230 ?_
  refine .cons pc01933_231 ?_
  refine .cons pc01933_232 ?_
  refine .cons pc01933_233 ?_
  refine .cons pc01933_234 ?_
  refine .cons pc01933_235 ?_
  refine .cons pc01933_236 ?_
  refine .cons pc01933_237 ?_
  refine .cons pc01933_238 ?_
  refine .cons pc01933_239 ?_
  refine .cons pc01933_240 ?_
  refine .cons pc01933_241 ?_
  refine .cons pc01933_242 ?_
  refine .cons pc01933_243 ?_
  refine .cons pc01933_244 ?_
  refine .cons pc01933_245 ?_
  refine .cons pc01933_246 ?_
  refine .cons pc01933_247 ?_
  refine .cons pc01933_248 ?_
  refine .cons pc01933_249 ?_
  refine .cons pc01933_250 ?_
  refine .cons pc01933_251 ?_
  refine .cons pc01933_252 ?_
  refine .cons pc01933_253 ?_
  refine .cons pc01933_254 ?_
  refine .cons pc01933_255 ?_
  refine .cons pc01933_256 ?_
  refine .cons pc01933_257 ?_
  refine .cons pc01933_258 ?_
  refine .cons pc01933_259 ?_
  refine .cons pc01933_260 ?_
  refine .cons pc01933_261 ?_
  refine .cons pc01933_262 ?_
  refine .cons pc01933_263 ?_
  refine .cons pc01933_264 ?_
  refine .cons pc01933_265 ?_
  refine .cons pc01933_266 ?_
  refine .cons pc01933_267 ?_
  refine .cons pc01933_268 ?_
  refine .cons pc01933_269 ?_
  refine .cons pc01933_270 ?_
  refine .cons pc01933_271 ?_
  refine .cons pc01933_272 ?_
  refine .cons pc01933_273 ?_
  refine .cons pc01933_274 ?_
  refine .cons pc01933_275 ?_
  refine .cons pc01933_276 ?_
  refine .cons pc01933_277 ?_
  refine .cons pc01933_278 ?_
  refine .cons pc01933_279 ?_
  refine .cons pc01933_280 ?_
  refine .cons pc01933_281 ?_
  refine .cons pc01933_282 ?_
  refine .cons pc01933_283 ?_
  refine .cons pc01933_284 ?_
  refine .cons pc01933_285 ?_
  refine .cons pc01933_286 ?_
  refine .cons pc01933_287 ?_
  refine .cons pc01933_288 ?_
  refine .cons pc01933_289 ?_
  refine .cons pc01933_290 ?_
  refine .cons pc01933_291 ?_
  refine .cons pc01933_292 ?_
  refine .cons pc01933_293 ?_
  refine .cons pc01933_294 ?_
  refine .cons pc01933_295 ?_
  refine .cons pc01933_296 ?_
  refine .cons pc01933_297 ?_
  refine .cons pc01933_298 ?_
  refine .cons pc01933_299 ?_
  refine .cons pc01933_300 ?_
  refine .cons pc01933_301 ?_
  refine .cons pc01933_302 ?_
  refine .cons pc01933_303 ?_
  refine .cons pc01933_304 ?_
  refine .cons pc01933_305 ?_
  refine .cons pc01933_306 ?_
  refine .cons pc01933_307 ?_
  refine .cons pc01933_308 ?_
  refine .cons pc01933_309 ?_
  refine .cons pc01933_310 ?_
  refine .cons pc01933_311 ?_
  refine .cons pc01933_312 ?_
  refine .cons pc01933_313 ?_
  refine .cons pc01933_314 ?_
  refine .cons pc01933_315 ?_
  refine .cons pc01933_316 ?_
  refine .cons pc01933_317 ?_
  refine .cons pc01933_318 ?_
  refine .cons pc01933_319 ?_
  refine .cons pc01933_320 ?_
  refine .cons pc01933_321 ?_
  refine .cons pc01933_322 ?_
  exact .nil

theorem fin_01933 : finOK8 T01933 (AL01933.map Prod.fst).sum (AL01933.map Prod.snd).sum = true := by
  decide +kernel

/-- **Note 218b, D ≤ 1933/10000 (eight labels, strengthened cut rows).** Every finite triangle-free
graph with a probability weighting `w` and `D = Σ_v w_v d_v ≤ 1933/10000` has `β(G, w, 1/2) ≤ 1/50`. -/
theorem general_bound_01933 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hD : avgDeg G w ≤ 1933 / 10000) :
    beta G w (1 / 2) ≤ 1 / 50 := by
  have hd : ((C01933.d0 : ℚ) : ℝ) = 1933 / 10000 := by
    rw [d0_01933]; push_cast; ring
  have hval : validAll C01933.d0 P01933 = true := by rw [d0_01933]; exact valid01933
  exact certSR_sound G glob_01933 rows_01933 hval dat_01933 gen_01925 r6_01933 r7_01933 r8_01933 e6all_01933
    e7all_01933 runs_01933 fin_01933 htf hw hw1 (by rw [hd]; exact hD)

end E128.Eight

#check @E128.Eight.general_bound_01933
#check @E128.Eight.certSR_sound
#print axioms E128.Eight.certSR_sound
#print axioms E128.Eight.general_bound_01933
