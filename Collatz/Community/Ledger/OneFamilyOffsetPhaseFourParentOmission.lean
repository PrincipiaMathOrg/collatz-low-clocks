import Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission

namespace CollatzConjecture.OneFamilyOffsetPhaseFourParentOmission
open TriplingOneFamilySparseRequests
open private affine_drop missOK miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private def A : ℕ := 203230772397701402472874
private def S : ℕ := 229766158998662761414656
private def q0 : RequestRay := ⟨615,576,154,144⟩
private def q254 : RequestRay := ⟨232095,165888,618922,442368⟩
private def q11400 : RequestRay := ⟨978687,497664,802645930,408146688⟩

private def requestOK (q : RequestRay) : Bool :=
  decide (q=q0 ∨ q=q254 ∨ q=q11400) || missOK A S q

private theorem request_sound (q : RequestRay) (ok : requestOK q=true) :
    q=q0 ∨ q=q254 ∨ q=q11400 ∨ missOK A S q=true := by
  simp only [requestOK, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (h|h|h)|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem drop0 (n : ℕ) :
    drops (812923089590805609891495+3676258543978604182634496*n)
      (Nat.size (812923089590805609891495+3676258543978604182634496*n))
      (812923089590805609891495+3676258543978604182634496*n)=true := by
  apply affine_drop 812923089590805609891495 3676258543978604182634496
    12 (3676258543978604182634496/2^12)
  all_goals decide +kernel

private theorem drop254 (n : ℕ) :
    drops (76211539649138025927327+344649238497994142121984*n)
      (Nat.size (76211539649138025927327+344649238497994142121984*n))
      (76211539649138025927327+344649238497994142121984*n)=true := by
  apply affine_drop 76211539649138025927327 344649238497994142121984 56 4782969
  all_goals decide +kernel

private theorem contact0 (t n : ℕ) (contact : parent q0 t=A+4*S*n) :
    drops (source q0 t) (Nat.size (source q0 t)) (source q0 t)=true := by
  have param : t=1411324808317370850505+6382393305518410039296*n := by
    change 154+144*t=203230772397701402472874+4*229766158998662761414656*n at contact
    omega
  have src : source q0 t=812923089590805609891495+3676258543978604182634496*n := by
    change 615+576*t=812923089590805609891495+3676258543978604182634496*n
    rw [param]
    ring
  rw [src]
  exact drop0 n

private theorem contact254 (t n : ℕ) (contact : parent q254 t=A+4*S*n) :
    drops (source q254 t) (Nat.size (source q254 t)) (source q254 t)=true := by
  have param : t=459415627707477489+2077601987473440768*n := by
    change 618922+442368*t=203230772397701402472874+4*229766158998662761414656*n at contact
    omega
  have src : source q254 t=76211539649138025927327+344649238497994142121984*n := by
    change 232095+165888*t=76211539649138025927327+344649238497994142121984*n
    rw [param]
    ring
  rw [src]
  exact drop254 n

private theorem contact11400 (t n : ℕ) (contact : parent q11400 t=A+4*S*n) :
    source q11400 t=1079428281107955455+2^60*(214+972*n) := by
  have param : t=497935615730638+2251799813685248*n := by
    change 802645930+408146688*t=203230772397701402472874+4*229766158998662761414656*n at contact
    omega
  change 978687+497664*t=1079428281107955455+2^60*(214+972*n)
  rw [param]
  ring

private def listOK (qs : List RequestRay) : Bool := qs.all requestOK
private theorem list_sound (qs : List RequestRay) (ok : listOK qs=true)
    (q : RequestRay) (mem : q∈qs) :
    q=q0 ∨ q=q254 ∨ q=q11400 ∨ missOK A S q=true :=
  request_sound q (List.all_eq_true.mp ok q mem)

private def decodeChunk := OneFamilyPaperRequestBounds.decodeChunk

private theorem initial_checked : listOK TriplingMersenneSupport.initialRequests=true := by decide +kernel
private theorem chunk_count : TriplingMersenneSupport.chunks.length=295 := by decide +kernel
private def chunkOK (i : ℕ) : Bool :=
  listOK (decodeChunk (TriplingMersenneSupport.chunks[i]!))

private theorem checked_0 : chunkOK 0=true := by decide +kernel
private theorem checked_1 : chunkOK 1=true := by decide +kernel
private theorem checked_2 : chunkOK 2=true := by decide +kernel
private theorem checked_3 : chunkOK 3=true := by decide +kernel
private theorem checked_4 : chunkOK 4=true := by decide +kernel
private theorem checked_5 : chunkOK 5=true := by decide +kernel
private theorem checked_6 : chunkOK 6=true := by decide +kernel
private theorem checked_7 : chunkOK 7=true := by decide +kernel
private theorem checked_8 : chunkOK 8=true := by decide +kernel
private theorem checked_9 : chunkOK 9=true := by decide +kernel
private theorem checked_10 : chunkOK 10=true := by decide +kernel
private theorem checked_11 : chunkOK 11=true := by decide +kernel
private theorem checked_12 : chunkOK 12=true := by decide +kernel
private theorem checked_13 : chunkOK 13=true := by decide +kernel
private theorem checked_14 : chunkOK 14=true := by decide +kernel
private theorem checked_15 : chunkOK 15=true := by decide +kernel
private theorem checked_16 : chunkOK 16=true := by decide +kernel
private theorem checked_17 : chunkOK 17=true := by decide +kernel
private theorem checked_18 : chunkOK 18=true := by decide +kernel
private theorem checked_19 : chunkOK 19=true := by decide +kernel
private theorem checked_20 : chunkOK 20=true := by decide +kernel
private theorem checked_21 : chunkOK 21=true := by decide +kernel
private theorem checked_22 : chunkOK 22=true := by decide +kernel
private theorem checked_23 : chunkOK 23=true := by decide +kernel
private theorem checked_24 : chunkOK 24=true := by decide +kernel
private theorem checked_25 : chunkOK 25=true := by decide +kernel
private theorem checked_26 : chunkOK 26=true := by decide +kernel
private theorem checked_27 : chunkOK 27=true := by decide +kernel
private theorem checked_28 : chunkOK 28=true := by decide +kernel
private theorem checked_29 : chunkOK 29=true := by decide +kernel
private theorem checked_30 : chunkOK 30=true := by decide +kernel
private theorem checked_31 : chunkOK 31=true := by decide +kernel
private theorem checked_32 : chunkOK 32=true := by decide +kernel
private theorem checked_33 : chunkOK 33=true := by decide +kernel
private theorem checked_34 : chunkOK 34=true := by decide +kernel
private theorem checked_35 : chunkOK 35=true := by decide +kernel
private theorem checked_36 : chunkOK 36=true := by decide +kernel
private theorem checked_37 : chunkOK 37=true := by decide +kernel
private theorem checked_38 : chunkOK 38=true := by decide +kernel
private theorem checked_39 : chunkOK 39=true := by decide +kernel
private theorem checked_40 : chunkOK 40=true := by decide +kernel
private theorem checked_41 : chunkOK 41=true := by decide +kernel
private theorem checked_42 : chunkOK 42=true := by decide +kernel
private theorem checked_43 : chunkOK 43=true := by decide +kernel
private theorem checked_44 : chunkOK 44=true := by decide +kernel
private theorem checked_45 : chunkOK 45=true := by decide +kernel
private theorem checked_46 : chunkOK 46=true := by decide +kernel
private theorem checked_47 : chunkOK 47=true := by decide +kernel
private theorem checked_48 : chunkOK 48=true := by decide +kernel
private theorem checked_49 : chunkOK 49=true := by decide +kernel
private theorem checked_50 : chunkOK 50=true := by decide +kernel
private theorem checked_51 : chunkOK 51=true := by decide +kernel
private theorem checked_52 : chunkOK 52=true := by decide +kernel
private theorem checked_53 : chunkOK 53=true := by decide +kernel
private theorem checked_54 : chunkOK 54=true := by decide +kernel
private theorem checked_55 : chunkOK 55=true := by decide +kernel
private theorem checked_56 : chunkOK 56=true := by decide +kernel
private theorem checked_57 : chunkOK 57=true := by decide +kernel
private theorem checked_58 : chunkOK 58=true := by decide +kernel
private theorem checked_59 : chunkOK 59=true := by decide +kernel
private theorem checked_60 : chunkOK 60=true := by decide +kernel
private theorem checked_61 : chunkOK 61=true := by decide +kernel
private theorem checked_62 : chunkOK 62=true := by decide +kernel
private theorem checked_63 : chunkOK 63=true := by decide +kernel
private theorem checked_64 : chunkOK 64=true := by decide +kernel
private theorem checked_65 : chunkOK 65=true := by decide +kernel
private theorem checked_66 : chunkOK 66=true := by decide +kernel
private theorem checked_67 : chunkOK 67=true := by decide +kernel
private theorem checked_68 : chunkOK 68=true := by decide +kernel
private theorem checked_69 : chunkOK 69=true := by decide +kernel
private theorem checked_70 : chunkOK 70=true := by decide +kernel
private theorem checked_71 : chunkOK 71=true := by decide +kernel
private theorem checked_72 : chunkOK 72=true := by decide +kernel
private theorem checked_73 : chunkOK 73=true := by decide +kernel
private theorem checked_74 : chunkOK 74=true := by decide +kernel
private theorem checked_75 : chunkOK 75=true := by decide +kernel
private theorem checked_76 : chunkOK 76=true := by decide +kernel
private theorem checked_77 : chunkOK 77=true := by decide +kernel
private theorem checked_78 : chunkOK 78=true := by decide +kernel
private theorem checked_79 : chunkOK 79=true := by decide +kernel
private theorem checked_80 : chunkOK 80=true := by decide +kernel
private theorem checked_81 : chunkOK 81=true := by decide +kernel
private theorem checked_82 : chunkOK 82=true := by decide +kernel
private theorem checked_83 : chunkOK 83=true := by decide +kernel
private theorem checked_84 : chunkOK 84=true := by decide +kernel
private theorem checked_85 : chunkOK 85=true := by decide +kernel
private theorem checked_86 : chunkOK 86=true := by decide +kernel
private theorem checked_87 : chunkOK 87=true := by decide +kernel
private theorem checked_88 : chunkOK 88=true := by decide +kernel
private theorem checked_89 : chunkOK 89=true := by decide +kernel
private theorem checked_90 : chunkOK 90=true := by decide +kernel
private theorem checked_91 : chunkOK 91=true := by decide +kernel
private theorem checked_92 : chunkOK 92=true := by decide +kernel
private theorem checked_93 : chunkOK 93=true := by decide +kernel
private theorem checked_94 : chunkOK 94=true := by decide +kernel
private theorem checked_95 : chunkOK 95=true := by decide +kernel
private theorem checked_96 : chunkOK 96=true := by decide +kernel
private theorem checked_97 : chunkOK 97=true := by decide +kernel
private theorem checked_98 : chunkOK 98=true := by decide +kernel
private theorem checked_99 : chunkOK 99=true := by decide +kernel
private theorem checked_100 : chunkOK 100=true := by decide +kernel
private theorem checked_101 : chunkOK 101=true := by decide +kernel
private theorem checked_102 : chunkOK 102=true := by decide +kernel
private theorem checked_103 : chunkOK 103=true := by decide +kernel
private theorem checked_104 : chunkOK 104=true := by decide +kernel
private theorem checked_105 : chunkOK 105=true := by decide +kernel
private theorem checked_106 : chunkOK 106=true := by decide +kernel
private theorem checked_107 : chunkOK 107=true := by decide +kernel
private theorem checked_108 : chunkOK 108=true := by decide +kernel
private theorem checked_109 : chunkOK 109=true := by decide +kernel
private theorem checked_110 : chunkOK 110=true := by decide +kernel
private theorem checked_111 : chunkOK 111=true := by decide +kernel
private theorem checked_112 : chunkOK 112=true := by decide +kernel
private theorem checked_113 : chunkOK 113=true := by decide +kernel
private theorem checked_114 : chunkOK 114=true := by decide +kernel
private theorem checked_115 : chunkOK 115=true := by decide +kernel
private theorem checked_116 : chunkOK 116=true := by decide +kernel
private theorem checked_117 : chunkOK 117=true := by decide +kernel
private theorem checked_118 : chunkOK 118=true := by decide +kernel
private theorem checked_119 : chunkOK 119=true := by decide +kernel
private theorem checked_120 : chunkOK 120=true := by decide +kernel
private theorem checked_121 : chunkOK 121=true := by decide +kernel
private theorem checked_122 : chunkOK 122=true := by decide +kernel
private theorem checked_123 : chunkOK 123=true := by decide +kernel
private theorem checked_124 : chunkOK 124=true := by decide +kernel
private theorem checked_125 : chunkOK 125=true := by decide +kernel
private theorem checked_126 : chunkOK 126=true := by decide +kernel
private theorem checked_127 : chunkOK 127=true := by decide +kernel
private theorem checked_128 : chunkOK 128=true := by decide +kernel
private theorem checked_129 : chunkOK 129=true := by decide +kernel
private theorem checked_130 : chunkOK 130=true := by decide +kernel
private theorem checked_131 : chunkOK 131=true := by decide +kernel
private theorem checked_132 : chunkOK 132=true := by decide +kernel
private theorem checked_133 : chunkOK 133=true := by decide +kernel
private theorem checked_134 : chunkOK 134=true := by decide +kernel
private theorem checked_135 : chunkOK 135=true := by decide +kernel
private theorem checked_136 : chunkOK 136=true := by decide +kernel
private theorem checked_137 : chunkOK 137=true := by decide +kernel
private theorem checked_138 : chunkOK 138=true := by decide +kernel
private theorem checked_139 : chunkOK 139=true := by decide +kernel
private theorem checked_140 : chunkOK 140=true := by decide +kernel
private theorem checked_141 : chunkOK 141=true := by decide +kernel
private theorem checked_142 : chunkOK 142=true := by decide +kernel
private theorem checked_143 : chunkOK 143=true := by decide +kernel
private theorem checked_144 : chunkOK 144=true := by decide +kernel
private theorem checked_145 : chunkOK 145=true := by decide +kernel
private theorem checked_146 : chunkOK 146=true := by decide +kernel
private theorem checked_147 : chunkOK 147=true := by decide +kernel
private theorem checked_148 : chunkOK 148=true := by decide +kernel
private theorem checked_149 : chunkOK 149=true := by decide +kernel
private theorem checked_150 : chunkOK 150=true := by decide +kernel
private theorem checked_151 : chunkOK 151=true := by decide +kernel
private theorem checked_152 : chunkOK 152=true := by decide +kernel
private theorem checked_153 : chunkOK 153=true := by decide +kernel
private theorem checked_154 : chunkOK 154=true := by decide +kernel
private theorem checked_155 : chunkOK 155=true := by decide +kernel
private theorem checked_156 : chunkOK 156=true := by decide +kernel
private theorem checked_157 : chunkOK 157=true := by decide +kernel
private theorem checked_158 : chunkOK 158=true := by decide +kernel
private theorem checked_159 : chunkOK 159=true := by decide +kernel
private theorem checked_160 : chunkOK 160=true := by decide +kernel
private theorem checked_161 : chunkOK 161=true := by decide +kernel
private theorem checked_162 : chunkOK 162=true := by decide +kernel
private theorem checked_163 : chunkOK 163=true := by decide +kernel
private theorem checked_164 : chunkOK 164=true := by decide +kernel
private theorem checked_165 : chunkOK 165=true := by decide +kernel
private theorem checked_166 : chunkOK 166=true := by decide +kernel
private theorem checked_167 : chunkOK 167=true := by decide +kernel
private theorem checked_168 : chunkOK 168=true := by decide +kernel
private theorem checked_169 : chunkOK 169=true := by decide +kernel
private theorem checked_170 : chunkOK 170=true := by decide +kernel
private theorem checked_171 : chunkOK 171=true := by decide +kernel
private theorem checked_172 : chunkOK 172=true := by decide +kernel
private theorem checked_173 : chunkOK 173=true := by decide +kernel
private theorem checked_174 : chunkOK 174=true := by decide +kernel
private theorem checked_175 : chunkOK 175=true := by decide +kernel
private theorem checked_176 : chunkOK 176=true := by decide +kernel
private theorem checked_177 : chunkOK 177=true := by decide +kernel
private theorem checked_178 : chunkOK 178=true := by decide +kernel
private theorem checked_179 : chunkOK 179=true := by decide +kernel
private theorem checked_180 : chunkOK 180=true := by decide +kernel
private theorem checked_181 : chunkOK 181=true := by decide +kernel
private theorem checked_182 : chunkOK 182=true := by decide +kernel
private theorem checked_183 : chunkOK 183=true := by decide +kernel
private theorem checked_184 : chunkOK 184=true := by decide +kernel
private theorem checked_185 : chunkOK 185=true := by decide +kernel
private theorem checked_186 : chunkOK 186=true := by decide +kernel
private theorem checked_187 : chunkOK 187=true := by decide +kernel
private theorem checked_188 : chunkOK 188=true := by decide +kernel
private theorem checked_189 : chunkOK 189=true := by decide +kernel
private theorem checked_190 : chunkOK 190=true := by decide +kernel
private theorem checked_191 : chunkOK 191=true := by decide +kernel
private theorem checked_192 : chunkOK 192=true := by decide +kernel
private theorem checked_193 : chunkOK 193=true := by decide +kernel
private theorem checked_194 : chunkOK 194=true := by decide +kernel
private theorem checked_195 : chunkOK 195=true := by decide +kernel
private theorem checked_196 : chunkOK 196=true := by decide +kernel
private theorem checked_197 : chunkOK 197=true := by decide +kernel
private theorem checked_198 : chunkOK 198=true := by decide +kernel
private theorem checked_199 : chunkOK 199=true := by decide +kernel
private theorem checked_200 : chunkOK 200=true := by decide +kernel
private theorem checked_201 : chunkOK 201=true := by decide +kernel
private theorem checked_202 : chunkOK 202=true := by decide +kernel
private theorem checked_203 : chunkOK 203=true := by decide +kernel
private theorem checked_204 : chunkOK 204=true := by decide +kernel
private theorem checked_205 : chunkOK 205=true := by decide +kernel
private theorem checked_206 : chunkOK 206=true := by decide +kernel
private theorem checked_207 : chunkOK 207=true := by decide +kernel
private theorem checked_208 : chunkOK 208=true := by decide +kernel
private theorem checked_209 : chunkOK 209=true := by decide +kernel
private theorem checked_210 : chunkOK 210=true := by decide +kernel
private theorem checked_211 : chunkOK 211=true := by decide +kernel
private theorem checked_212 : chunkOK 212=true := by decide +kernel
private theorem checked_213 : chunkOK 213=true := by decide +kernel
private theorem checked_214 : chunkOK 214=true := by decide +kernel
private theorem checked_215 : chunkOK 215=true := by decide +kernel
private theorem checked_216 : chunkOK 216=true := by decide +kernel
private theorem checked_217 : chunkOK 217=true := by decide +kernel
private theorem checked_218 : chunkOK 218=true := by decide +kernel
private theorem checked_219 : chunkOK 219=true := by decide +kernel
private theorem checked_220 : chunkOK 220=true := by decide +kernel
private theorem checked_221 : chunkOK 221=true := by decide +kernel
private theorem checked_222 : chunkOK 222=true := by decide +kernel
private theorem checked_223 : chunkOK 223=true := by decide +kernel
private theorem checked_224 : chunkOK 224=true := by decide +kernel
private theorem checked_225 : chunkOK 225=true := by decide +kernel
private theorem checked_226 : chunkOK 226=true := by decide +kernel
private theorem checked_227 : chunkOK 227=true := by decide +kernel
private theorem checked_228 : chunkOK 228=true := by decide +kernel
private theorem checked_229 : chunkOK 229=true := by decide +kernel
private theorem checked_230 : chunkOK 230=true := by decide +kernel
private theorem checked_231 : chunkOK 231=true := by decide +kernel
private theorem checked_232 : chunkOK 232=true := by decide +kernel
private theorem checked_233 : chunkOK 233=true := by decide +kernel
private theorem checked_234 : chunkOK 234=true := by decide +kernel
private theorem checked_235 : chunkOK 235=true := by decide +kernel
private theorem checked_236 : chunkOK 236=true := by decide +kernel
private theorem checked_237 : chunkOK 237=true := by decide +kernel
private theorem checked_238 : chunkOK 238=true := by decide +kernel
private theorem checked_239 : chunkOK 239=true := by decide +kernel
private theorem checked_240 : chunkOK 240=true := by decide +kernel
private theorem checked_241 : chunkOK 241=true := by decide +kernel
private theorem checked_242 : chunkOK 242=true := by decide +kernel
private theorem checked_243 : chunkOK 243=true := by decide +kernel
private theorem checked_244 : chunkOK 244=true := by decide +kernel
private theorem checked_245 : chunkOK 245=true := by decide +kernel
private theorem checked_246 : chunkOK 246=true := by decide +kernel
private theorem checked_247 : chunkOK 247=true := by decide +kernel
private theorem checked_248 : chunkOK 248=true := by decide +kernel
private theorem checked_249 : chunkOK 249=true := by decide +kernel
private theorem checked_250 : chunkOK 250=true := by decide +kernel
private theorem checked_251 : chunkOK 251=true := by decide +kernel
private theorem checked_252 : chunkOK 252=true := by decide +kernel
private theorem checked_253 : chunkOK 253=true := by decide +kernel
private theorem checked_254 : chunkOK 254=true := by decide +kernel
private theorem checked_255 : chunkOK 255=true := by decide +kernel
private theorem checked_256 : chunkOK 256=true := by decide +kernel
private theorem checked_257 : chunkOK 257=true := by decide +kernel
private theorem checked_258 : chunkOK 258=true := by decide +kernel
private theorem checked_259 : chunkOK 259=true := by decide +kernel
private theorem checked_260 : chunkOK 260=true := by decide +kernel
private theorem checked_261 : chunkOK 261=true := by decide +kernel
private theorem checked_262 : chunkOK 262=true := by decide +kernel
private theorem checked_263 : chunkOK 263=true := by decide +kernel
private theorem checked_264 : chunkOK 264=true := by decide +kernel
private theorem checked_265 : chunkOK 265=true := by decide +kernel
private theorem checked_266 : chunkOK 266=true := by decide +kernel
private theorem checked_267 : chunkOK 267=true := by decide +kernel
private theorem checked_268 : chunkOK 268=true := by decide +kernel
private theorem checked_269 : chunkOK 269=true := by decide +kernel
private theorem checked_270 : chunkOK 270=true := by decide +kernel
private theorem checked_271 : chunkOK 271=true := by decide +kernel
private theorem checked_272 : chunkOK 272=true := by decide +kernel
private theorem checked_273 : chunkOK 273=true := by decide +kernel
private theorem checked_274 : chunkOK 274=true := by decide +kernel
private theorem checked_275 : chunkOK 275=true := by decide +kernel
private theorem checked_276 : chunkOK 276=true := by decide +kernel
private theorem checked_277 : chunkOK 277=true := by decide +kernel
private theorem checked_278 : chunkOK 278=true := by decide +kernel
private theorem checked_279 : chunkOK 279=true := by decide +kernel
private theorem checked_280 : chunkOK 280=true := by decide +kernel
private theorem checked_281 : chunkOK 281=true := by decide +kernel
private theorem checked_282 : chunkOK 282=true := by decide +kernel
private theorem checked_283 : chunkOK 283=true := by decide +kernel
private theorem checked_284 : chunkOK 284=true := by decide +kernel
private theorem checked_285 : chunkOK 285=true := by decide +kernel
private theorem checked_286 : chunkOK 286=true := by decide +kernel
private theorem checked_287 : chunkOK 287=true := by decide +kernel
private theorem checked_288 : chunkOK 288=true := by decide +kernel
private theorem checked_289 : chunkOK 289=true := by decide +kernel
private theorem checked_290 : chunkOK 290=true := by decide +kernel
private theorem checked_291 : chunkOK 291=true := by decide +kernel
private theorem checked_292 : chunkOK 292=true := by decide +kernel
private theorem checked_293 : chunkOK 293=true := by decide +kernel
private theorem checked_294 : chunkOK 294=true := by decide +kernel

private theorem all_checked (i : Fin 295) : chunkOK i.val=true := by
  fin_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38
  · exact checked_39
  · exact checked_40
  · exact checked_41
  · exact checked_42
  · exact checked_43
  · exact checked_44
  · exact checked_45
  · exact checked_46
  · exact checked_47
  · exact checked_48
  · exact checked_49
  · exact checked_50
  · exact checked_51
  · exact checked_52
  · exact checked_53
  · exact checked_54
  · exact checked_55
  · exact checked_56
  · exact checked_57
  · exact checked_58
  · exact checked_59
  · exact checked_60
  · exact checked_61
  · exact checked_62
  · exact checked_63
  · exact checked_64
  · exact checked_65
  · exact checked_66
  · exact checked_67
  · exact checked_68
  · exact checked_69
  · exact checked_70
  · exact checked_71
  · exact checked_72
  · exact checked_73
  · exact checked_74
  · exact checked_75
  · exact checked_76
  · exact checked_77
  · exact checked_78
  · exact checked_79
  · exact checked_80
  · exact checked_81
  · exact checked_82
  · exact checked_83
  · exact checked_84
  · exact checked_85
  · exact checked_86
  · exact checked_87
  · exact checked_88
  · exact checked_89
  · exact checked_90
  · exact checked_91
  · exact checked_92
  · exact checked_93
  · exact checked_94
  · exact checked_95
  · exact checked_96
  · exact checked_97
  · exact checked_98
  · exact checked_99
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147
  · exact checked_148
  · exact checked_149
  · exact checked_150
  · exact checked_151
  · exact checked_152
  · exact checked_153
  · exact checked_154
  · exact checked_155
  · exact checked_156
  · exact checked_157
  · exact checked_158
  · exact checked_159
  · exact checked_160
  · exact checked_161
  · exact checked_162
  · exact checked_163
  · exact checked_164
  · exact checked_165
  · exact checked_166
  · exact checked_167
  · exact checked_168
  · exact checked_169
  · exact checked_170
  · exact checked_171
  · exact checked_172
  · exact checked_173
  · exact checked_174
  · exact checked_175
  · exact checked_176
  · exact checked_177
  · exact checked_178
  · exact checked_179
  · exact checked_180
  · exact checked_181
  · exact checked_182
  · exact checked_183
  · exact checked_184
  · exact checked_185
  · exact checked_186
  · exact checked_187
  · exact checked_188
  · exact checked_189
  · exact checked_190
  · exact checked_191
  · exact checked_192
  · exact checked_193
  · exact checked_194
  · exact checked_195
  · exact checked_196
  · exact checked_197
  · exact checked_198
  · exact checked_199
  · exact checked_200
  · exact checked_201
  · exact checked_202
  · exact checked_203
  · exact checked_204
  · exact checked_205
  · exact checked_206
  · exact checked_207
  · exact checked_208
  · exact checked_209
  · exact checked_210
  · exact checked_211
  · exact checked_212
  · exact checked_213
  · exact checked_214
  · exact checked_215
  · exact checked_216
  · exact checked_217
  · exact checked_218
  · exact checked_219
  · exact checked_220
  · exact checked_221
  · exact checked_222
  · exact checked_223
  · exact checked_224
  · exact checked_225
  · exact checked_226
  · exact checked_227
  · exact checked_228
  · exact checked_229
  · exact checked_230
  · exact checked_231
  · exact checked_232
  · exact checked_233
  · exact checked_234
  · exact checked_235
  · exact checked_236
  · exact checked_237
  · exact checked_238
  · exact checked_239
  · exact checked_240
  · exact checked_241
  · exact checked_242
  · exact checked_243
  · exact checked_244
  · exact checked_245
  · exact checked_246
  · exact checked_247
  · exact checked_248
  · exact checked_249
  · exact checked_250
  · exact checked_251
  · exact checked_252
  · exact checked_253
  · exact checked_254
  · exact checked_255
  · exact checked_256
  · exact checked_257
  · exact checked_258
  · exact checked_259
  · exact checked_260
  · exact checked_261
  · exact checked_262
  · exact checked_263
  · exact checked_264
  · exact checked_265
  · exact checked_266
  · exact checked_267
  · exact checked_268
  · exact checked_269
  · exact checked_270
  · exact checked_271
  · exact checked_272
  · exact checked_273
  · exact checked_274
  · exact checked_275
  · exact checked_276
  · exact checked_277
  · exact checked_278
  · exact checked_279
  · exact checked_280
  · exact checked_281
  · exact checked_282
  · exact checked_283
  · exact checked_284
  · exact checked_285
  · exact checked_286
  · exact checked_287
  · exact checked_288
  · exact checked_289
  · exact checked_290
  · exact checked_291
  · exact checked_292
  · exact checked_293
  · exact checked_294

private theorem all_requests (q : RequestRay) (mem : q∈TriplingMersenneSupport.paperRequests) :
    q=q0 ∨ q=q254 ∨ q=q11400 ∨ missOK A S q=true := by
  change q∈TriplingMersenneSupport.initialRequests ++
    TriplingMersenneSupport.chunks.flatMap decodeChunk at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact list_sound _ initial_checked q mem
  · obtain ⟨c,cm,qm⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp cm
    have small : i<295 := by simpa only [chunk_count] using hi
    have checked := all_checked ⟨i,small⟩
    change listOK (decodeChunk (TriplingMersenneSupport.chunks[i]!))=true at checked
    rw [getElem!_pos TriplingMersenneSupport.chunks i hi,eq] at checked
    exact list_sound _ checked q qm

private theorem request_good (q : RequestRay) (mem : q∈TriplingMersenneSupport.paperRequests)
    (t n : ℕ) (contact : parent q t=A+4*S*n) :
    drops (source q t) (Nat.size (source q t)) (source q t)=true ∨
      ∃ j : ℕ,source q t=1079428281107955455+2^60*j := by
  rcases all_requests q mem with h|h|h|h
  · subst q
    exact Or.inl (contact0 t n contact)
  · subst q
    exact Or.inl (contact254 t n contact)
  · subst q
    exact Or.inr ⟨214+972*n,contact11400 t n contact⟩
  · exfalso
    apply miss_sound A S q h t (4*n)
    rw [contact]
    ring

theorem owner11400_phase_zero_not_requested (t : ℕ) :
    ¬ OneFamilyOffsetSourceBypass.SStarAvoidOffset
      (203230772397701402472874 + 919064635994651045658624 * t) := by
  intro requested
  obtain ⟨q,mem,s,_,contact,_,live,_,avoid⟩ := requested
  have contact' : parent q s=A+4*S*t := by
    simpa only [A,S] using contact
  rcases request_good q mem s t contact' with drop | ray
  · unfold OneFamilyRetainedSource.live at live
    rw [drop] at live
    contradiction
  · exact avoid ray

end CollatzConjecture.OneFamilyOffsetPhaseFourParentOmission
#print axioms CollatzConjecture.OneFamilyOffsetPhaseFourParentOmission.owner11400_phase_zero_not_requested
