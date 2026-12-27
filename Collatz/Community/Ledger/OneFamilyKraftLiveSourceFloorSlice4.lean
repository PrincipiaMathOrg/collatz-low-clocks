import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorCore

/-! # Kraft live-source coverage, chunks 200..249 (part lean-c60f6270955c)

Each decoded chunk `i` of `TriplingMersenneSupport.chunks` is certified by
`OneFamilyKraftLiveSourceFloorSplit.chunk_of_checks` with its own literal drop certificates
(ray, residue mod the 2^27 period, clock). These are kernel computations. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
open OneFamilyKraftLiveSourceFloorSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk_200 : ChunkSafe 200 :=
  chunk_of_checks 200 [⟨⟨539679,497664,36883738,34012224⟩,584875,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_201 : ChunkSafe 201 :=
  chunk_of_checks 201 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_202 : ChunkSafe 202 :=
  chunk_of_checks 202 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_203 : ChunkSafe 203 :=
  chunk_of_checks 203 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_204 : ChunkSafe 204 :=
  chunk_of_checks 204 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_205 : ChunkSafe 205 :=
  chunk_of_checks 205 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_206 : ChunkSafe 206 :=
  chunk_of_checks 206 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_207 : ChunkSafe 207 :=
  chunk_of_checks 207 [⟨⟨646687,497664,11049274,8503056⟩,2088906,24⟩,
    ⟨⟨812575,497664,13883626,8503056⟩,7681311,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_208 : ChunkSafe 208 :=
  chunk_of_checks 208 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_209 : ChunkSafe 209 :=
  chunk_of_checks 209 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_210 : ChunkSafe 210 :=
  chunk_of_checks 210 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_211 : ChunkSafe 211 :=
  chunk_of_checks 211 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_212 : ChunkSafe 212 :=
  chunk_of_checks 212 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_213 : ChunkSafe 213 :=
  chunk_of_checks 213 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_214 : ChunkSafe 214 :=
  chunk_of_checks 214 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_215 : ChunkSafe 215 :=
  chunk_of_checks 215 [⟨⟨881791,497664,45198730,25509168⟩,5869671,32⟩,
    ⟨⟨513151,497664,26303050,25509168⟩,4626915,32⟩,
    ⟨⟨679039,497664,34806106,25509168⟩,1830712,32⟩,
    ⟨⟨844927,497664,43309162,25509168⟩,7423117,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_216 : ChunkSafe 216 :=
  chunk_of_checks 216 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_217 : ChunkSafe 217 :=
  chunk_of_checks 217 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_218 : ChunkSafe 218 :=
  chunk_of_checks 218 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_219 : ChunkSafe 219 :=
  chunk_of_checks 219 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_220 : ChunkSafe 220 :=
  chunk_of_checks 220 [⟨⟨633535,497664,4810906,3779136⟩,905285,21⟩,
    ⟨⟨799423,497664,6070618,3779136⟩,206234,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_221 : ChunkSafe 221 :=
  chunk_of_checks 221 [⟨⟨817855,497664,27947674,17006112⟩,3747178,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_222 : ChunkSafe 222 :=
  chunk_of_checks 222 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_223 : ChunkSafe 223 :=
  chunk_of_checks 223 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_224 : ChunkSafe 224 :=
  chunk_of_checks 224 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_225 : ChunkSafe 225 :=
  chunk_of_checks 225 [⟨⟨757807,497664,159850,104976⟩,1878103,16⟩,
    ⟨⟨868399,497664,183178,104976⟩,5606373,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_226 : ChunkSafe 226 :=
  chunk_of_checks 226 [⟨⟨753199,497664,34317658,22674816⟩,687447,24⟩,
    ⟨⟨919087,497664,41875930,22674816⟩,1036972,24⟩,
    ⟨⟨677935,497664,143002,104976⟩,6642004,16⟩,
    ⟨⟨843823,497664,177994,104976⟩,3845801,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_227 : ChunkSafe 227 :=
  chunk_of_checks 227 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_228 : ChunkSafe 228 :=
  chunk_of_checks 228 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_229 : ChunkSafe 229 :=
  chunk_of_checks 229 [⟨⟨1045659,995328,80397370,76527504⟩,6882250,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_230 : ChunkSafe 230 :=
  chunk_of_checks 230 [⟨⟨1615003,995328,124172362,76527504⟩,2808769,13⟩,
    ⟨⟨1563559,995328,13357450,8503056⟩,2730741,21⟩,
    ⟨⟨1526695,995328,13042522,8503056⟩,7701768,21⟩,
    ⟨⟨1858471,995328,15876874,8503056⟩,4905565,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_231 : ChunkSafe 231 :=
  chunk_of_checks 231 [⟨⟨1166247,995328,9963226,8503056⟩,383312,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_232 : ChunkSafe 232 :=
  chunk_of_checks 232 [⟨⟨1817511,995328,15526954,8503056⟩,4836523,21⟩,
    ⟨⟨1335279,995328,11407258,8503056⟩,4355076,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_233 : ChunkSafe 233 :=
  chunk_of_checks 233 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_234 : ChunkSafe 234 :=
  chunk_of_checks 234 [⟨⟨1277631,995328,32744314,25509168⟩,2123170,27⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_235 : ChunkSafe 235 :=
  chunk_of_checks 235 [⟨⟨1084959,995328,18537562,17006112⟩,3460924,24⟩,
    ⟨⟨1527327,995328,26095834,17006112⟩,2528856,24⟩,
    ⟨⟨1859103,995328,31764538,17006112⟩,3926957,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_236 : ChunkSafe 236 :=
  chunk_of_checks 236 [⟨⟨1330719,995328,22736602,17006112⟩,3875176,24⟩,
    ⟨⟨1441311,995328,24626170,17006112⟩,1545007,24⟩,
    ⟨⟨1072671,995328,18327610,17006112⟩,923629,24⟩,
    ⟨⟨1736223,995328,29665018,17006112⟩,3719831,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_237 : ChunkSafe 237 :=
  chunk_of_checks 237 [⟨⟨1412799,995328,36208522,25509168⟩,673287,27⟩,
    ⟨⟨1399551,995328,35868970,25509168⟩,5187017,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_238 : ChunkSafe 238 :=
  chunk_of_checks 238 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_239 : ChunkSafe 239 :=
  chunk_of_checks 239 [⟨⟨1666591,995328,28475290,17006112⟩,1924738,24⟩,
    ⟨⟨1711231,995328,87714010,51018336⟩,138632,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_240 : ChunkSafe 240 :=
  chunk_of_checks 240 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_241 : ChunkSafe 241 :=
  chunk_of_checks 241 [⟨⟨1548847,995328,4410586,2834352⟩,3144912,21⟩,
    ⟨⟨1880623,995328,5355370,2834352⟩,348709,21⟩,
    ⟨⟨1585711,995328,4515562,2834352⟩,6562493,21⟩,
    ⟨⟨1917487,995328,5460346,2834352⟩,3766290,21⟩,
    ⟨⟨1327087,995328,11337274,8503056⟩,2663546,21⟩,
    ⟨⟨1990639,995328,17005978,8503056⟩,5459748,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_242 : ChunkSafe 242 :=
  chunk_of_checks 242 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_243 : ChunkSafe 243 :=
  chunk_of_checks 243 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_244 : ChunkSafe 244 :=
  chunk_of_checks 244 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_245 : ChunkSafe 245 :=
  chunk_of_checks 245 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_246 : ChunkSafe 246 :=
  chunk_of_checks 246 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_247 : ChunkSafe 247 :=
  chunk_of_checks 247 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_248 : ChunkSafe 248 :=
  chunk_of_checks 248 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_249 : ChunkSafe 249 :=
  chunk_of_checks 249 []
    (by decide +kernel) (by decide +kernel)

theorem span4 : Span 200 250 := by
  have s : Span 200 201 := span_single chunk_200
  have s : Span 200 202 := span_join s (span_single chunk_201)
  have s : Span 200 203 := span_join s (span_single chunk_202)
  have s : Span 200 204 := span_join s (span_single chunk_203)
  have s : Span 200 205 := span_join s (span_single chunk_204)
  have s : Span 200 206 := span_join s (span_single chunk_205)
  have s : Span 200 207 := span_join s (span_single chunk_206)
  have s : Span 200 208 := span_join s (span_single chunk_207)
  have s : Span 200 209 := span_join s (span_single chunk_208)
  have s : Span 200 210 := span_join s (span_single chunk_209)
  have s : Span 200 211 := span_join s (span_single chunk_210)
  have s : Span 200 212 := span_join s (span_single chunk_211)
  have s : Span 200 213 := span_join s (span_single chunk_212)
  have s : Span 200 214 := span_join s (span_single chunk_213)
  have s : Span 200 215 := span_join s (span_single chunk_214)
  have s : Span 200 216 := span_join s (span_single chunk_215)
  have s : Span 200 217 := span_join s (span_single chunk_216)
  have s : Span 200 218 := span_join s (span_single chunk_217)
  have s : Span 200 219 := span_join s (span_single chunk_218)
  have s : Span 200 220 := span_join s (span_single chunk_219)
  have s : Span 200 221 := span_join s (span_single chunk_220)
  have s : Span 200 222 := span_join s (span_single chunk_221)
  have s : Span 200 223 := span_join s (span_single chunk_222)
  have s : Span 200 224 := span_join s (span_single chunk_223)
  have s : Span 200 225 := span_join s (span_single chunk_224)
  have s : Span 200 226 := span_join s (span_single chunk_225)
  have s : Span 200 227 := span_join s (span_single chunk_226)
  have s : Span 200 228 := span_join s (span_single chunk_227)
  have s : Span 200 229 := span_join s (span_single chunk_228)
  have s : Span 200 230 := span_join s (span_single chunk_229)
  have s : Span 200 231 := span_join s (span_single chunk_230)
  have s : Span 200 232 := span_join s (span_single chunk_231)
  have s : Span 200 233 := span_join s (span_single chunk_232)
  have s : Span 200 234 := span_join s (span_single chunk_233)
  have s : Span 200 235 := span_join s (span_single chunk_234)
  have s : Span 200 236 := span_join s (span_single chunk_235)
  have s : Span 200 237 := span_join s (span_single chunk_236)
  have s : Span 200 238 := span_join s (span_single chunk_237)
  have s : Span 200 239 := span_join s (span_single chunk_238)
  have s : Span 200 240 := span_join s (span_single chunk_239)
  have s : Span 200 241 := span_join s (span_single chunk_240)
  have s : Span 200 242 := span_join s (span_single chunk_241)
  have s : Span 200 243 := span_join s (span_single chunk_242)
  have s : Span 200 244 := span_join s (span_single chunk_243)
  have s : Span 200 245 := span_join s (span_single chunk_244)
  have s : Span 200 246 := span_join s (span_single chunk_245)
  have s : Span 200 247 := span_join s (span_single chunk_246)
  have s : Span 200 248 := span_join s (span_single chunk_247)
  have s : Span 200 249 := span_join s (span_single chunk_248)
  have s : Span 200 250 := span_join s (span_single chunk_249)
  exact s

#print axioms span4
end CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
