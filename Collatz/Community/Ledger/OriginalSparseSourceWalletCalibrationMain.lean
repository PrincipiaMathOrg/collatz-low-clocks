import Collatz.Community.Ledger.OriginalSparseSourceWalletCalibrationCore

/-! # Exact calibration of the adaptive source wallet on the paper requests

Part lean-ffc676544603. Formalizes the numerical calibration of note n-aa5560cd8f on the accepted
`TriplingMersenneSupport.paperRequests` (18,822 rows; ordered table SHA-256
43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5). Each of the 295 chunks is
decoded once through the public `OneFamilyPaperRequestBounds.decodeChunk` and tested by a kernel
`decide` (`calAt`); no `native_decide`. The generic producer is
`OriginalSparseSourceWallet.label_of_sourceWallet`; it is used here, not re-proved.

(i) Every ray satisfies `2*parentBase < 393217*sourceBase` and
`2*parentStride ≤ 393217*sourceStride` (`paper_wide`). With the positive parent stride of
`paper_ray_bounds` the source stride is positive (`sourceStride_pos`), and
`2*parent r t < 393217*source r t` at every cofactor (`wide_quote`). Hence `393217*x ≤ 2*B` gives
`SourceWallet B x` (`sourceWallet_of_wideFee`), and the label `P x ↔ P 1` under the same original
`Below` at the actual rank `V`, where `V B = B` (`label_of_wideFee`). The old interval
`196609*x ≤ B` lies inside it, strictly once `B ≥ 196609*393217` (`wideFee_of_fee`,
`wideFee_gain`).

(ii) At `B₀ = ResidualBandExcursionMember.bigParent = 929127497050` and `x = 24719599`, the exact
Nat cofactor interval `[firstCofactor B₀ r, lastCofactor x r]` (zero guards: lower end `0` when
`B₀ ≤ parentBase`; empty when `x < sourceBase`; `cofactor_interval`) is empty on every paper row
except six, where it is `{0}` (`occurrence_six`). These are rows 18481, 18448, 18485, 18478, 18443
and 18483 of `paperRequests`; they lie in decoded chunk 288 (`six_mem`). The first five sources drop inside their own
`Nat.size = 25`, at clocks 24, 21, 24, 15, 15 (`five_drop`). The sixth, 24719599, does not drop
through its `Nat.size = 25` (`sixth_survives`). Hence `SourceWallet B₀ 24719598` and
`UnpricedSource B₀ 24719599`, and in fact `SourceWallet B₀ x ↔ x ≤ 24719598`.

Lower arm: `shortcutStep^[106] B₀ = 17980729`. It is positive, inside the adaptive wallet (first
there at clock 106), and its prefix stays below `B₀^2`. It lies above the old cutoff
`B₀/196609 = 4725762` and the wide cutoff `2B₀/393217 = 4725774`. The old fee, and the wide fee,
first pay the lower arm only at clock 173. So the lower label `P B₀ ↔ P 1` follows from the
original `Below` at `B₀` (`lower_label`). The upper arm is not treated here: it exceeds `B₀^2` at
clock 155 (`ResidualBandExcursionMember.big_excursion`). -/

namespace CollatzConjecture.OriginalSparseSourceWalletCalibration

open Function TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests chunks initialRequests)
open OneFamilyPaperRequestBounds (decodeChunk)
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseSourceWallet (SourceWallet UnpricedSource)
open OneFamilyChainEndToEnd (V)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Kernel chunk checks (continued) -/

theorem cal_148 : calAt 148=true := by decide +kernel

theorem cal_149 : calAt 149=true := by decide +kernel

theorem cal_150 : calAt 150=true := by decide +kernel

theorem cal_151 : calAt 151=true := by decide +kernel

theorem cal_152 : calAt 152=true := by decide +kernel

theorem cal_153 : calAt 153=true := by decide +kernel

theorem cal_154 : calAt 154=true := by decide +kernel

theorem cal_155 : calAt 155=true := by decide +kernel

theorem cal_156 : calAt 156=true := by decide +kernel

theorem cal_157 : calAt 157=true := by decide +kernel

theorem cal_158 : calAt 158=true := by decide +kernel

theorem cal_159 : calAt 159=true := by decide +kernel

theorem cal_160 : calAt 160=true := by decide +kernel

theorem cal_161 : calAt 161=true := by decide +kernel

theorem cal_162 : calAt 162=true := by decide +kernel

theorem cal_163 : calAt 163=true := by decide +kernel

theorem cal_164 : calAt 164=true := by decide +kernel

theorem cal_165 : calAt 165=true := by decide +kernel

theorem cal_166 : calAt 166=true := by decide +kernel

theorem cal_167 : calAt 167=true := by decide +kernel

theorem cal_168 : calAt 168=true := by decide +kernel

theorem cal_169 : calAt 169=true := by decide +kernel

theorem cal_170 : calAt 170=true := by decide +kernel

theorem cal_171 : calAt 171=true := by decide +kernel

theorem cal_172 : calAt 172=true := by decide +kernel

theorem cal_173 : calAt 173=true := by decide +kernel

theorem cal_174 : calAt 174=true := by decide +kernel

theorem cal_175 : calAt 175=true := by decide +kernel

theorem cal_176 : calAt 176=true := by decide +kernel

theorem cal_177 : calAt 177=true := by decide +kernel

theorem cal_178 : calAt 178=true := by decide +kernel

theorem cal_179 : calAt 179=true := by decide +kernel

theorem cal_180 : calAt 180=true := by decide +kernel

theorem cal_181 : calAt 181=true := by decide +kernel

theorem cal_182 : calAt 182=true := by decide +kernel

theorem cal_183 : calAt 183=true := by decide +kernel

theorem cal_184 : calAt 184=true := by decide +kernel

theorem cal_185 : calAt 185=true := by decide +kernel

theorem cal_186 : calAt 186=true := by decide +kernel

theorem cal_187 : calAt 187=true := by decide +kernel

theorem cal_188 : calAt 188=true := by decide +kernel

theorem cal_189 : calAt 189=true := by decide +kernel

theorem cal_190 : calAt 190=true := by decide +kernel

theorem cal_191 : calAt 191=true := by decide +kernel

theorem cal_192 : calAt 192=true := by decide +kernel

theorem cal_193 : calAt 193=true := by decide +kernel

theorem cal_194 : calAt 194=true := by decide +kernel

theorem cal_195 : calAt 195=true := by decide +kernel

theorem cal_196 : calAt 196=true := by decide +kernel

theorem cal_197 : calAt 197=true := by decide +kernel

theorem cal_198 : calAt 198=true := by decide +kernel

theorem cal_199 : calAt 199=true := by decide +kernel

theorem cal_200 : calAt 200=true := by decide +kernel

theorem cal_201 : calAt 201=true := by decide +kernel

theorem cal_202 : calAt 202=true := by decide +kernel

theorem cal_203 : calAt 203=true := by decide +kernel

theorem cal_204 : calAt 204=true := by decide +kernel

theorem cal_205 : calAt 205=true := by decide +kernel

theorem cal_206 : calAt 206=true := by decide +kernel

theorem cal_207 : calAt 207=true := by decide +kernel

theorem cal_208 : calAt 208=true := by decide +kernel

theorem cal_209 : calAt 209=true := by decide +kernel

theorem cal_210 : calAt 210=true := by decide +kernel

theorem cal_211 : calAt 211=true := by decide +kernel

theorem cal_212 : calAt 212=true := by decide +kernel

theorem cal_213 : calAt 213=true := by decide +kernel

theorem cal_214 : calAt 214=true := by decide +kernel

theorem cal_215 : calAt 215=true := by decide +kernel

theorem cal_216 : calAt 216=true := by decide +kernel

theorem cal_217 : calAt 217=true := by decide +kernel

theorem cal_218 : calAt 218=true := by decide +kernel

theorem cal_219 : calAt 219=true := by decide +kernel

theorem cal_220 : calAt 220=true := by decide +kernel

theorem cal_221 : calAt 221=true := by decide +kernel

theorem cal_222 : calAt 222=true := by decide +kernel

theorem cal_223 : calAt 223=true := by decide +kernel

theorem cal_224 : calAt 224=true := by decide +kernel

theorem cal_225 : calAt 225=true := by decide +kernel

theorem cal_226 : calAt 226=true := by decide +kernel

theorem cal_227 : calAt 227=true := by decide +kernel

theorem cal_228 : calAt 228=true := by decide +kernel

theorem cal_229 : calAt 229=true := by decide +kernel

theorem cal_230 : calAt 230=true := by decide +kernel

theorem cal_231 : calAt 231=true := by decide +kernel

theorem cal_232 : calAt 232=true := by decide +kernel

theorem cal_233 : calAt 233=true := by decide +kernel

theorem cal_234 : calAt 234=true := by decide +kernel

theorem cal_235 : calAt 235=true := by decide +kernel

theorem cal_236 : calAt 236=true := by decide +kernel

theorem cal_237 : calAt 237=true := by decide +kernel

theorem cal_238 : calAt 238=true := by decide +kernel

theorem cal_239 : calAt 239=true := by decide +kernel

theorem cal_240 : calAt 240=true := by decide +kernel

theorem cal_241 : calAt 241=true := by decide +kernel

theorem cal_242 : calAt 242=true := by decide +kernel

theorem cal_243 : calAt 243=true := by decide +kernel

theorem cal_244 : calAt 244=true := by decide +kernel

theorem cal_245 : calAt 245=true := by decide +kernel

theorem cal_246 : calAt 246=true := by decide +kernel

theorem cal_247 : calAt 247=true := by decide +kernel

theorem cal_248 : calAt 248=true := by decide +kernel

theorem cal_249 : calAt 249=true := by decide +kernel

theorem cal_250 : calAt 250=true := by decide +kernel

theorem cal_251 : calAt 251=true := by decide +kernel

theorem cal_252 : calAt 252=true := by decide +kernel

theorem cal_253 : calAt 253=true := by decide +kernel

theorem cal_254 : calAt 254=true := by decide +kernel

theorem cal_255 : calAt 255=true := by decide +kernel

theorem cal_256 : calAt 256=true := by decide +kernel

theorem cal_257 : calAt 257=true := by decide +kernel

theorem cal_258 : calAt 258=true := by decide +kernel

theorem cal_259 : calAt 259=true := by decide +kernel

theorem cal_260 : calAt 260=true := by decide +kernel

theorem cal_261 : calAt 261=true := by decide +kernel

theorem cal_262 : calAt 262=true := by decide +kernel

theorem cal_263 : calAt 263=true := by decide +kernel

theorem cal_264 : calAt 264=true := by decide +kernel

theorem cal_265 : calAt 265=true := by decide +kernel

theorem cal_266 : calAt 266=true := by decide +kernel

theorem cal_267 : calAt 267=true := by decide +kernel

theorem cal_268 : calAt 268=true := by decide +kernel

theorem cal_269 : calAt 269=true := by decide +kernel

theorem cal_270 : calAt 270=true := by decide +kernel

theorem cal_271 : calAt 271=true := by decide +kernel

theorem cal_272 : calAt 272=true := by decide +kernel

theorem cal_273 : calAt 273=true := by decide +kernel

theorem cal_274 : calAt 274=true := by decide +kernel

theorem cal_275 : calAt 275=true := by decide +kernel

theorem cal_276 : calAt 276=true := by decide +kernel

theorem cal_277 : calAt 277=true := by decide +kernel

theorem cal_278 : calAt 278=true := by decide +kernel

theorem cal_279 : calAt 279=true := by decide +kernel

theorem cal_280 : calAt 280=true := by decide +kernel

theorem cal_281 : calAt 281=true := by decide +kernel

theorem cal_282 : calAt 282=true := by decide +kernel

theorem cal_283 : calAt 283=true := by decide +kernel

theorem cal_284 : calAt 284=true := by decide +kernel

theorem cal_285 : calAt 285=true := by decide +kernel

theorem cal_286 : calAt 286=true := by decide +kernel

theorem cal_287 : calAt 287=true := by decide +kernel

theorem cal_288 : calAt 288=true := by decide +kernel

theorem cal_289 : calAt 289=true := by decide +kernel

theorem cal_290 : calAt 290=true := by decide +kernel

theorem cal_291 : calAt 291=true := by decide +kernel

theorem cal_292 : calAt 292=true := by decide +kernel

theorem cal_293 : calAt 293=true := by decide +kernel

theorem cal_294 : calAt 294=true := by decide +kernel


/-! ## Assembly over the 295 chunks -/

private theorem chunk_count : chunks.length=295 := by decide +kernel

/-- Bounded-index composition, as in `OneFamilyPaperRequestBounds.paper_checked_of_all_checks`. -/
theorem chunks_cal_of_all_checks (allChecked : ∀ i : Fin 295, calAt i.val=true) :
    ∀ c ∈ chunks, chunkCal c=true := by
  intro c mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have small : i<295 := by simpa only [chunk_count] using hi
  have checked := allChecked ⟨i,small⟩
  change chunkCal (chunks[i]!)=true at checked
  rw [getElem!_pos chunks i hi,eq] at checked
  exact checked

private theorem all_checked (i : Fin 295) : calAt i.val=true := by
  fin_cases i
  · exact cal_000
  · exact cal_001
  · exact cal_002
  · exact cal_003
  · exact cal_004
  · exact cal_005
  · exact cal_006
  · exact cal_007
  · exact cal_008
  · exact cal_009
  · exact cal_010
  · exact cal_011
  · exact cal_012
  · exact cal_013
  · exact cal_014
  · exact cal_015
  · exact cal_016
  · exact cal_017
  · exact cal_018
  · exact cal_019
  · exact cal_020
  · exact cal_021
  · exact cal_022
  · exact cal_023
  · exact cal_024
  · exact cal_025
  · exact cal_026
  · exact cal_027
  · exact cal_028
  · exact cal_029
  · exact cal_030
  · exact cal_031
  · exact cal_032
  · exact cal_033
  · exact cal_034
  · exact cal_035
  · exact cal_036
  · exact cal_037
  · exact cal_038
  · exact cal_039
  · exact cal_040
  · exact cal_041
  · exact cal_042
  · exact cal_043
  · exact cal_044
  · exact cal_045
  · exact cal_046
  · exact cal_047
  · exact cal_048
  · exact cal_049
  · exact cal_050
  · exact cal_051
  · exact cal_052
  · exact cal_053
  · exact cal_054
  · exact cal_055
  · exact cal_056
  · exact cal_057
  · exact cal_058
  · exact cal_059
  · exact cal_060
  · exact cal_061
  · exact cal_062
  · exact cal_063
  · exact cal_064
  · exact cal_065
  · exact cal_066
  · exact cal_067
  · exact cal_068
  · exact cal_069
  · exact cal_070
  · exact cal_071
  · exact cal_072
  · exact cal_073
  · exact cal_074
  · exact cal_075
  · exact cal_076
  · exact cal_077
  · exact cal_078
  · exact cal_079
  · exact cal_080
  · exact cal_081
  · exact cal_082
  · exact cal_083
  · exact cal_084
  · exact cal_085
  · exact cal_086
  · exact cal_087
  · exact cal_088
  · exact cal_089
  · exact cal_090
  · exact cal_091
  · exact cal_092
  · exact cal_093
  · exact cal_094
  · exact cal_095
  · exact cal_096
  · exact cal_097
  · exact cal_098
  · exact cal_099
  · exact cal_100
  · exact cal_101
  · exact cal_102
  · exact cal_103
  · exact cal_104
  · exact cal_105
  · exact cal_106
  · exact cal_107
  · exact cal_108
  · exact cal_109
  · exact cal_110
  · exact cal_111
  · exact cal_112
  · exact cal_113
  · exact cal_114
  · exact cal_115
  · exact cal_116
  · exact cal_117
  · exact cal_118
  · exact cal_119
  · exact cal_120
  · exact cal_121
  · exact cal_122
  · exact cal_123
  · exact cal_124
  · exact cal_125
  · exact cal_126
  · exact cal_127
  · exact cal_128
  · exact cal_129
  · exact cal_130
  · exact cal_131
  · exact cal_132
  · exact cal_133
  · exact cal_134
  · exact cal_135
  · exact cal_136
  · exact cal_137
  · exact cal_138
  · exact cal_139
  · exact cal_140
  · exact cal_141
  · exact cal_142
  · exact cal_143
  · exact cal_144
  · exact cal_145
  · exact cal_146
  · exact cal_147
  · exact cal_148
  · exact cal_149
  · exact cal_150
  · exact cal_151
  · exact cal_152
  · exact cal_153
  · exact cal_154
  · exact cal_155
  · exact cal_156
  · exact cal_157
  · exact cal_158
  · exact cal_159
  · exact cal_160
  · exact cal_161
  · exact cal_162
  · exact cal_163
  · exact cal_164
  · exact cal_165
  · exact cal_166
  · exact cal_167
  · exact cal_168
  · exact cal_169
  · exact cal_170
  · exact cal_171
  · exact cal_172
  · exact cal_173
  · exact cal_174
  · exact cal_175
  · exact cal_176
  · exact cal_177
  · exact cal_178
  · exact cal_179
  · exact cal_180
  · exact cal_181
  · exact cal_182
  · exact cal_183
  · exact cal_184
  · exact cal_185
  · exact cal_186
  · exact cal_187
  · exact cal_188
  · exact cal_189
  · exact cal_190
  · exact cal_191
  · exact cal_192
  · exact cal_193
  · exact cal_194
  · exact cal_195
  · exact cal_196
  · exact cal_197
  · exact cal_198
  · exact cal_199
  · exact cal_200
  · exact cal_201
  · exact cal_202
  · exact cal_203
  · exact cal_204
  · exact cal_205
  · exact cal_206
  · exact cal_207
  · exact cal_208
  · exact cal_209
  · exact cal_210
  · exact cal_211
  · exact cal_212
  · exact cal_213
  · exact cal_214
  · exact cal_215
  · exact cal_216
  · exact cal_217
  · exact cal_218
  · exact cal_219
  · exact cal_220
  · exact cal_221
  · exact cal_222
  · exact cal_223
  · exact cal_224
  · exact cal_225
  · exact cal_226
  · exact cal_227
  · exact cal_228
  · exact cal_229
  · exact cal_230
  · exact cal_231
  · exact cal_232
  · exact cal_233
  · exact cal_234
  · exact cal_235
  · exact cal_236
  · exact cal_237
  · exact cal_238
  · exact cal_239
  · exact cal_240
  · exact cal_241
  · exact cal_242
  · exact cal_243
  · exact cal_244
  · exact cal_245
  · exact cal_246
  · exact cal_247
  · exact cal_248
  · exact cal_249
  · exact cal_250
  · exact cal_251
  · exact cal_252
  · exact cal_253
  · exact cal_254
  · exact cal_255
  · exact cal_256
  · exact cal_257
  · exact cal_258
  · exact cal_259
  · exact cal_260
  · exact cal_261
  · exact cal_262
  · exact cal_263
  · exact cal_264
  · exact cal_265
  · exact cal_266
  · exact cal_267
  · exact cal_268
  · exact cal_269
  · exact cal_270
  · exact cal_271
  · exact cal_272
  · exact cal_273
  · exact cal_274
  · exact cal_275
  · exact cal_276
  · exact cal_277
  · exact cal_278
  · exact cal_279
  · exact cal_280
  · exact cal_281
  · exact cal_282
  · exact cal_283
  · exact cal_284
  · exact cal_285
  · exact cal_286
  · exact cal_287
  · exact cal_288
  · exact cal_289
  · exact cal_290
  · exact cal_291
  · exact cal_292
  · exact cal_293
  · exact cal_294

theorem chunks_cal : ∀ c ∈ chunks, chunkCal c=true :=
  chunks_cal_of_all_checks all_checked

theorem paper_cal_of_chunks (checked : ∀ c ∈ chunks, chunkCal c=true) :
    ∀ r ∈ paperRequests, calOK r=true := by
  have init : ∀ r ∈ initialRequests, calOK r=true := by decide +kernel
  intro r mem
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk at mem
  rcases List.mem_append.mp mem with first | rest
  · exact init r first
  · obtain ⟨c,cmem,rmem⟩ := List.mem_flatMap.mp rest
    exact (chunk_sound (checked c cmem)).2 r rmem


/-! ## The certificate on the paper table -/

theorem paper_cal : ∀ r ∈ paperRequests, calOK r=true :=
  paper_cal_of_chunks chunks_cal

theorem paper_cal_mem {r : RequestRay} (mem : r∈paperRequests) :
    wideOK r=true ∧ occOK 929127497050 24719599 sixRays r=true := by
  have h := paper_cal r mem
  simpa only [calOK,Bool.and_eq_true] using h

/-! ## (i) The wide interval at the original rank -/

/-- Every paper ray satisfies the wide coefficient bounds of n-aa5560cd8f. -/
theorem paper_wide {r : RequestRay} (mem : r∈paperRequests) :
    2*r.parentBase<393217*r.sourceBase ∧ 2*r.parentStride≤393217*r.sourceStride := by
  have h := (paper_cal_mem mem).1
  simpa only [wideOK,decide_eq_true_eq] using h

/-- The source stride of every paper ray is positive. -/
theorem sourceStride_pos {r : RequestRay} (mem : r∈paperRequests) : 0<r.sourceStride := by
  have stride := (OneFamilyPaperRequestBounds.paper_ray_bounds r mem).1
  have := (paper_wide mem).2
  omega

theorem wide_quote {r : RequestRay} (mem : r∈paperRequests) (t : ℕ) :
    2*parent r t<393217*source r t := by
  obtain ⟨base,slope⟩ := paper_wide mem
  have le := Nat.mul_le_mul_right t slope
  unfold parent source
  nlinarith

/-- The wide fee is a sufficient source wallet, at every `B`. -/
theorem sourceWallet_of_wideFee {B x : ℕ} (fee : 393217*x≤2*B) : SourceWallet B x := by
  intro n _ nx unpriced
  obtain ⟨r,mem,t,sourceEq,price,_⟩ := unpriced
  have quote := wide_quote mem t
  rw [sourceEq] at quote
  have : 393217*n≤393217*x := Nat.mul_le_mul_left _ nx
  omega

/-- The wide interval under the same original `Below`, at the actual rank `V` (`V B = B`). -/
theorem label_of_wideFee {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B x : ℕ}
    (sB : Sparse B) (below : TriplingAgreementBelowWith V P B) (px : 0<x)
    (fee : 393217*x≤2*B) : P x ↔ P 1 :=
  OriginalSparseSourceWallet.label_of_sourceWallet hp sB below px (sourceWallet_of_wideFee fee)

/-- The original fee interval lies inside the wide one. -/
theorem wideFee_of_fee {B x : ℕ} (fee : 196609*x≤B) : 393217*x≤2*B := by
  omega

/-- From `B ≥ 196609*393217` on, the wide interval contains `⌊B/196609⌋+1`, which the original
fee does not pay. -/
theorem wideFee_gain {B : ℕ} (big : 196609*393217≤B) :
    B<196609*(B/196609+1) ∧ 393217*(B/196609+1)≤2*B := by
  have h1 := Nat.div_add_mod B 196609
  have h2 := Nat.mod_lt B (show 0<196609 by decide)
  constructor <;> omega

/-- Two wide-fee visits give literal `StepOn`, through the canonical producer. -/
theorem stepOn_of_wideFee_visits {F : ℕ → Prop}
    (paths : ∀ B, 0<B → Sparse B → F B →
      (∃ j, 0<shortcutStep^[j] B ∧ 393217*shortcutStep^[j] B≤2*B) ∧
      (∃ k, 0<shortcutStep^[k] (OriginalSparseFirstFailure.upper B) ∧
        393217*shortcutStep^[k] (OriginalSparseFirstFailure.upper B)≤2*B)) :
    OneFamilyResidual.StepOn F := by
  apply OriginalSparseSourceWallet.stepOn_of_sourceWallet_visits
  intro B pB sB mem
  obtain ⟨⟨j,py,fy⟩,k,pz,fz⟩ := paths B pB sB mem
  exact ⟨⟨j,py,sourceWallet_of_wideFee fy⟩,k,pz,sourceWallet_of_wideFee fz⟩

/-! ## (ii) The exact adaptive wallet at the genuine excursion parent -/

theorem bigParent_eq : ResidualBandExcursionMember.bigParent=929127497050 := by decide

/-- Every occurrence with physical parent at least `B₀` and source at most 24719599 is one of the
six rows of the note, at cofactor zero. -/
theorem occurrence_six {r : RequestRay} (mem : r∈paperRequests) {t : ℕ}
    (high : ResidualBandExcursionMember.bigParent≤parent r t) (low : source r t≤24719599) :
    t=0 ∧ r∈sixRays := by
  rw [bigParent_eq] at high
  exact occOK_sound (OneFamilyPaperRequestBounds.paper_ray_bounds r mem).1
    (sourceStride_pos mem) (paper_cal_mem mem).2 high low

/-- Conversely the six are actual paper rays: they lie in the decoded chunk 288, which holds
paper rows 18434–18497 (the note's rows 18481, 18448, 18485, 18478, 18443, 18483). -/
theorem six_mem : ∀ r ∈ sixRays, r∈paperRequests := by
  have h288 : 288<chunks.length := by rw [chunk_count]; decide
  have inChunk : ∀ r ∈ sixRays, r∈decodeChunk (chunks[288]!) := by decide +kernel
  have cmem : chunks[288]! ∈ chunks := by
    rw [getElem!_pos chunks 288 h288]; exact List.getElem_mem h288
  intro r hr
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,cmem,inChunk r hr⟩)

theorem six_parents : ∀ r ∈ sixRays,
    ResidualBandExcursionMember.bigParent≤parent r 0 ∧ source r 0≤24719599 := by
  rw [bigParent_eq]
  decide

theorem size_of_bounds {n : ℕ} (lo : 2^24≤n) (hi : n<2^25) : Nat.size n=25 :=
  le_antisymm (Nat.size_le.mpr hi) (Nat.lt_size.mpr lo)

/-- The five earlier sources and the note's first short drop clocks 24, 21, 24, 15, 15, with
their drop values; every earlier iterate stays at least the source. -/
theorem five_drop :
    (shortcutStep^[24] 18798127=16077316 ∧ ∀ j<24, 18798127 ≤ shortcutStep^[j] 18798127) ∧
    (shortcutStep^[21] 18977919=14427631 ∧ ∀ j<21, 18977919 ≤ shortcutStep^[j] 18977919) ∧
    (shortcutStep^[24] 21823471=18664777 ∧ ∀ j<24, 21823471 ≤ shortcutStep^[j] 21823471) ∧
    (shortcutStep^[15] 21948319=13183862 ∧ ∀ j<15, 21948319 ≤ shortcutStep^[j] 21948319) ∧
    (shortcutStep^[15] 24139455=14500028 ∧ ∀ j<15, 24139455 ≤ shortcutStep^[j] 24139455) := by
  decide +kernel

/-- All six sources have `Nat.size = 25`. -/
theorem six_sizes : Nat.size 18798127=25 ∧ Nat.size 18977919=25 ∧ Nat.size 21823471=25 ∧
    Nat.size 21948319=25 ∧ Nat.size 24139455=25 ∧ Nat.size 24719599=25 :=
  ⟨size_of_bounds (by decide) (by decide),size_of_bounds (by decide) (by decide),
    size_of_bounds (by decide) (by decide),size_of_bounds (by decide) (by decide),
    size_of_bounds (by decide) (by decide),size_of_bounds (by decide) (by decide)⟩

/-- Each of the five drops within its own `Nat.size = 25`. -/
theorem five_drops : ∀ r ∈ sixRays, r≠ray18483 →
    drops (source r 0) (Nat.size (source r 0)) (source r 0)=true := by
  obtain ⟨s1,s2,s3,s4,s5,-⟩ := six_sizes
  intro r hr ne
  simp only [sixRays,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · change drops 18798127 (Nat.size 18798127) 18798127=true
    rw [s1]; decide +kernel
  · change drops 18977919 (Nat.size 18977919) 18977919=true
    rw [s2]; decide +kernel
  · change drops 21823471 (Nat.size 21823471) 21823471=true
    rw [s3]; decide +kernel
  · change drops 21948319 (Nat.size 21948319) 21948319=true
    rw [s4]; decide +kernel
  · change drops 24139455 (Nat.size 24139455) 24139455=true
    rw [s5]; decide +kernel
  · exact absurd rfl ne

/-- The sixth source survives its whole `Nat.size = 25` prefix test; its first drop is at clock
32, to 20068120. -/
theorem sixth_survives :
    Nat.size 24719599=25 ∧ drops 24719599 (Nat.size 24719599) 24719599=false ∧
    shortcutStep^[32] 24719599=20068120 ∧ ∀ j<32, 24719599 ≤ shortcutStep^[j] 24719599 := by
  rw [six_sizes.2.2.2.2.2]
  exact ⟨rfl,by decide +kernel,by decide +kernel⟩

/-- `SourceWallet B₀ 24719598`. -/
theorem sourceWallet_bigParent :
    SourceWallet ResidualBandExcursionMember.bigParent 24719598 := by
  intro n _ nx ⟨r,mem,t,sourceEq,price,live⟩
  obtain ⟨rfl,six⟩ := occurrence_six mem price (by omega)
  by_cases last : r=ray18483
  · subst last
    have : n=24719599 := sourceEq.symm
    omega
  · have := five_drops r six last
    rw [sourceEq,live] at this
    exact Bool.false_ne_true this

/-- `UnpricedSource B₀ 24719599`: row 18483 at cofactor 0, physical parent 1706691565450. -/
theorem unpriced_bigParent :
    UnpricedSource ResidualBandExcursionMember.bigParent 24719599 :=
  ⟨ray18483,six_mem ray18483 (by simp [sixRays]),0,rfl,
    (six_parents ray18483 (by simp [sixRays])).1,sixth_survives.2.1⟩

theorem sourceWallet_mono {B x y : ℕ} (w : SourceWallet B x) (le : y≤x) : SourceWallet B y :=
  fun n pn ny => w n pn (ny.trans le)

/-- The adaptive wallet at `B₀` is exactly `[1, 24719598]`: `J(B₀) = 24719599`. -/
theorem sourceWallet_bigParent_iff (x : ℕ) :
    SourceWallet ResidualBandExcursionMember.bigParent x ↔ x≤24719598 := by
  constructor
  · intro w
    by_contra h
    exact w 24719599 (by decide) (by omega) unpriced_bigParent
  · exact sourceWallet_mono sourceWallet_bigParent

/-! ## The lower-arm receipt at clock 106 -/

theorem lower_receipt : shortcutStep^[106] ResidualBandExcursionMember.bigParent=17980729 := by
  rw [bigParent_eq]
  decide +kernel

theorem lower_receipt_pos : 0<shortcutStep^[106] ResidualBandExcursionMember.bigParent := by
  rw [lower_receipt]
  decide

/-- The price: the receipt is paid by the adaptive wallet. -/
theorem lower_receipt_price :
    SourceWallet ResidualBandExcursionMember.bigParent
      (shortcutStep^[106] ResidualBandExcursionMember.bigParent) := by
  rw [lower_receipt]
  exact sourceWallet_mono sourceWallet_bigParent (by decide)

/-- Relation to the old cutoff: the receipt exceeds `B₀/196609 = 4725762` and the wide cutoff
`2B₀/393217 = 4725774`, so neither fee pays it. -/
theorem lower_receipt_cutoffs :
    ResidualBandExcursionMember.bigParent/196609=4725762 ∧
    2*ResidualBandExcursionMember.bigParent/393217=4725774 ∧
    ResidualBandExcursionMember.bigParent<
      196609*shortcutStep^[106] ResidualBandExcursionMember.bigParent ∧
    2*ResidualBandExcursionMember.bigParent<
      393217*shortcutStep^[106] ResidualBandExcursionMember.bigParent := by
  rw [lower_receipt,bigParent_eq]
  decide

/-- Before clock 106 the lower arm never enters the adaptive wallet. -/
theorem lower_first_entry :
    ∀ j<106, 24719598<shortcutStep^[j] ResidualBandExcursionMember.bigParent := by
  rw [bigParent_eq]
  decide +kernel

theorem lower_prefix_below_square :
    ∀ j≤106, shortcutStep^[j] ResidualBandExcursionMember.bigParent<
      ResidualBandExcursionMember.bigParent^2 := by
  rw [bigParent_eq]
  decide +kernel

/-- The old fee, and the wide fee of (i), pay the lower arm first at clock 173 (to 4443950). -/
theorem lower_old_clock :
    shortcutStep^[173] ResidualBandExcursionMember.bigParent=4443950 ∧
    196609*4443950≤ResidualBandExcursionMember.bigParent ∧
    ∀ j<173, 2*ResidualBandExcursionMember.bigParent<
      393217*shortcutStep^[j] ResidualBandExcursionMember.bigParent := by
  rw [bigParent_eq]
  decide +kernel

/-- The lower arm label at `B₀` from the original `Below` alone, through the clock-106 receipt. -/
theorem lower_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P ResidualBandExcursionMember.bigParent) :
    P ResidualBandExcursionMember.bigParent ↔ P 1 :=
  (TriplingR3NativeAdapter.labels hp 106 _).trans
    (OriginalSparseSourceWallet.label_of_sourceWallet hp ResidualBandExcursionMember.big_sparse
      below lower_receipt_pos lower_receipt_price)

#print axioms paper_wide
#print axioms sourceStride_pos
#print axioms wide_quote
#print axioms sourceWallet_of_wideFee
#print axioms label_of_wideFee
#print axioms wideFee_of_fee
#print axioms wideFee_gain
#print axioms stepOn_of_wideFee_visits
#print axioms cofactor_interval
#print axioms occurrence_six
#print axioms six_mem
#print axioms six_parents
#print axioms five_drop
#print axioms six_sizes
#print axioms five_drops
#print axioms sixth_survives
#print axioms sourceWallet_bigParent
#print axioms unpriced_bigParent
#print axioms sourceWallet_bigParent_iff
#print axioms lower_receipt
#print axioms lower_receipt_pos
#print axioms lower_receipt_price
#print axioms lower_receipt_cutoffs
#print axioms lower_first_entry
#print axioms lower_prefix_below_square
#print axioms lower_old_clock
#print axioms lower_label

end CollatzConjecture.OriginalSparseSourceWalletCalibration
