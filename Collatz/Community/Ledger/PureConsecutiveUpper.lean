import Collatz.Community.Ledger.PureOriginalClassPayments
import Collatz.Community.Ledger.PureStrongHandoffBook

namespace CollatzConjecture.PureConsecutiveUpper
open Function MixedLateSquare TriplingNineStackedThree EvenCoverActualParent
open PureOriginalClassLift
open private label positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 220000
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

def horizon (t : ℕ) := exponent t + exponent t/9

def caller (t q : ℕ) := source t + 2^horizon t*(576*q)

def Certified (t : ℕ) : Prop :=
  ∃ p j, 15*p≤exponent t ∧ 9*j≤exponent t ∧
    196609*shortcutStep^[p+exponent t] (9*source t-1)<81000*source t ∧
    fee*shortcutStep^[j+exponent t] (9*source t-1)<81000*source t

def test (t p j : ℕ) : Bool :=
  let u := 3^(7*MixedLateSquare.grade t+6)-17
  decide (15*(8*p)≤exponent t ∧ 9*(8*j)≤exponent t ∧
    196609*PurePackedSteps.steps p u<81000*source t ∧
    fee*PurePackedSteps.steps j u<81000*source t)

theorem certify (t p j : ℕ) (h : test t p j=true) : Certified t := by
  unfold test at h
  obtain ⟨pc,jc,ph,jh⟩:=of_decide_eq_true h
  obtain ⟨_,u⟩:=MixedLateMargins.exit (MixedLateSquare.grade t)
  change shortcutStep^[exponent t] (9*source t-1)=_ at u
  refine ⟨8*p,8*j,pc,jc,?_,?_⟩
  · rw [iterate_add_apply,u,←PurePackedSteps.steps_eq]
    exact ph
  · rw [iterate_add_apply,u,←PurePackedSteps.steps_eq]
    exact jh

theorem uniform {t : ℕ} (cert : Certified t) :
    ∃ p j, 15*p≤exponent t ∧ 9*j≤exponent t ∧ ∀ q,
      let b:=caller t q
      196609*shortcutStep^[p+exponent t] (9*b-1)<81000*b ∧
      fee*shortcutStep^[j+exponent t] (9*b-1)<81000*b := by
  obtain ⟨p,j,pc,jc,ph,jh⟩:=cert
  have large : 6≤exponent t := by
    unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a
    omega
  refine ⟨p,j,pc,jc,?_⟩
  intro q
  have lift (k F : ℕ) (early : 6≤k) (last : k≤horizon t)
      (cash : F*shortcutStep^[k] (9*source t-1)<81000*source t) :
      F*shortcutStep^[k] (9*caller t q-1)<81000*caller t q := by
    have sh := PureCurrentIndices.shape t
    rw [sh] at cash
    unfold caller
    rw [sh]
    exact HeightThreePhysicalLift.lift_upper (PureCurrentIndices.centre t) k (horizon t)
      F 81000 (576*q) early last cash
  unfold horizon at lift
  exact ⟨lift (p+exponent t) _ (by omega) (by omega) ph,
    lift (j+exponent t) _ (by omega) (by omega) jh⟩

theorem price (t q : ℕ) : W (caller t q)=81000*caller t q := by
  have e : caller t q=HeightThreeNormalForm.source (PureCurrentIndices.centre t+2^horizon t*q) := by
    unfold caller HeightThreeNormalForm.source
    rw [PureCurrentIndices.shape t]
    ring
  rw [e,HeightThreeNormalForm.price]

theorem upperPay {t : ℕ} (cert : Certified t) (q : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (caller t q)) :
    P (9*caller t q-1) ↔ P 1 := by
  let b:=caller t q
  have bp : 0<b := by unfold b caller;rw [PureCurrentIndices.shape t];omega
  obtain ⟨_,j,_,_,all⟩:=uniform cert
  let k:=j+exponent t
  let z:=shortcutStep^[k] (9*b-1)
  have zp : 0<z := positive _ _ (by omega)
  have cash : fee*z<81000*b := (all q).2
  refine (label inv k (9*b-1)).trans (wallet inv below zp ?_)
  intro f fit
  rw [ExactEvenGatePrice.price,price]
  have h:=Nat.mul_le_mul_left ExactEvenGatePrice.rate fit.le
  refine h.trans_lt ?_
  rw [←Nat.mul_assoc]
  exact cash

#print axioms certify
#print axioms uniform
#print axioms upperPay
end CollatzConjecture.PureConsecutiveUpper

namespace CollatzConjecture.PureConsecutiveUpper192
open PureConsecutiveUpper
set_option exponentiation.threshold 220000
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private theorem row192 : Certified 192 := certify 192 72 126 (by decide +kernel)
private theorem row193 : Certified 193 := certify 193 73 136 (by decide +kernel)
private theorem row194 : Certified 194 := certify 194 66 123 (by decide +kernel)
private theorem row195 : Certified 195 := certify 195 58 113 (by decide +kernel)
private theorem row196 : Certified 196 := certify 196 71 124 (by decide +kernel)
private theorem row197 : Certified 197 := certify 197 77 132 (by decide +kernel)
private theorem row198 : Certified 198 := certify 198 61 127 (by decide +kernel)
private theorem row199 : Certified 199 := certify 199 88 140 (by decide +kernel)
private theorem row200 : Certified 200 := certify 200 84 136 (by decide +kernel)
private theorem row201 : Certified 201 := certify 201 73 118 (by decide +kernel)
private theorem row202 : Certified 202 := certify 202 67 117 (by decide +kernel)
private theorem row203 : Certified 203 := certify 203 80 143 (by decide +kernel)
private theorem row204 : Certified 204 := certify 204 66 113 (by decide +kernel)
private theorem row205 : Certified 205 := certify 205 85 142 (by decide +kernel)
private theorem row206 : Certified 206 := certify 206 79 144 (by decide +kernel)
private theorem row207 : Certified 207 := certify 207 77 140 (by decide +kernel)
private theorem row208 : Certified 208 := certify 208 87 146 (by decide +kernel)
private theorem row209 : Certified 209 := certify 209 53 101 (by decide +kernel)
private theorem row210 : Certified 210 := certify 210 72 135 (by decide +kernel)
private theorem row211 : Certified 211 := certify 211 69 129 (by decide +kernel)
private theorem row212 : Certified 212 := certify 212 75 142 (by decide +kernel)
private theorem row213 : Certified 213 := certify 213 67 120 (by decide +kernel)
private theorem row214 : Certified 214 := certify 214 54 99 (by decide +kernel)
private theorem row215 : Certified 215 := certify 215 53 114 (by decide +kernel)
private theorem row216 : Certified 216 := certify 216 90 149 (by decide +kernel)
private theorem row217 : Certified 217 := certify 217 105 148 (by decide +kernel)
private theorem row218 : Certified 218 := certify 218 85 134 (by decide +kernel)
private theorem row219 : Certified 219 := certify 219 69 123 (by decide +kernel)
private theorem row220 : Certified 220 := certify 220 70 110 (by decide +kernel)
private theorem row221 : Certified 221 := certify 221 92 162 (by decide +kernel)
private theorem row222 : Certified 222 := certify 222 89 153 (by decide +kernel)
private theorem row223 : Certified 223 := certify 223 83 135 (by decide +kernel)
private theorem row224 : Certified 224 := certify 224 91 149 (by decide +kernel)
private theorem row225 : Certified 225 := certify 225 89 127 (by decide +kernel)
private theorem row226 : Certified 226 := certify 226 96 146 (by decide +kernel)
private theorem row227 : Certified 227 := certify 227 77 138 (by decide +kernel)
private theorem row228 : Certified 228 := certify 228 99 167 (by decide +kernel)
private theorem row229 : Certified 229 := certify 229 84 140 (by decide +kernel)
private theorem row230 : Certified 230 := certify 230 80 128 (by decide +kernel)
private theorem row231 : Certified 231 := certify 231 73 126 (by decide +kernel)
private theorem row232 : Certified 232 := certify 232 98 164 (by decide +kernel)
private theorem row233 : Certified 233 := certify 233 88 158 (by decide +kernel)
private theorem row234 : Certified 234 := certify 234 132 196 (by decide +kernel)
private theorem row235 : Certified 235 := certify 235 67 160 (by decide +kernel)
private theorem row236 : Certified 236 := certify 236 118 174 (by decide +kernel)
private theorem row237 : Certified 237 := certify 237 84 138 (by decide +kernel)
private theorem row238 : Certified 238 := certify 238 89 145 (by decide +kernel)
private theorem row239 : Certified 239 := certify 239 98 157 (by decide +kernel)
private theorem row240 : Certified 240 := certify 240 77 136 (by decide +kernel)
private theorem row241 : Certified 241 := certify 241 77 134 (by decide +kernel)
private theorem row242 : Certified 242 := certify 242 89 137 (by decide +kernel)
private theorem row243 : Certified 243 := certify 243 123 213 (by decide +kernel)
private theorem row244 : Certified 244 := certify 244 106 165 (by decide +kernel)
private theorem row245 : Certified 245 := certify 245 93 152 (by decide +kernel)
private theorem row246 : Certified 246 := certify 246 87 132 (by decide +kernel)
private theorem row247 : Certified 247 := certify 247 83 132 (by decide +kernel)
private theorem row248 : Certified 248 := certify 248 78 116 (by decide +kernel)
private theorem row249 : Certified 249 := certify 249 72 135 (by decide +kernel)
private theorem row250 : Certified 250 := certify 250 77 136 (by decide +kernel)
private theorem row251 : Certified 251 := certify 251 101 166 (by decide +kernel)
private theorem row252 : Certified 252 := certify 252 102 145 (by decide +kernel)
private theorem row253 : Certified 253 := certify 253 69 113 (by decide +kernel)
private theorem row254 : Certified 254 := certify 254 80 131 (by decide +kernel)
private theorem row255 : Certified 255 := certify 255 73 132 (by decide +kernel)

private theorem group192 (i : Fin 64) : Certified (192+i.val) := by
  fin_cases i
  · exact row192
  · exact row193
  · exact row194
  · exact row195
  · exact row196
  · exact row197
  · exact row198
  · exact row199
  · exact row200
  · exact row201
  · exact row202
  · exact row203
  · exact row204
  · exact row205
  · exact row206
  · exact row207
  · exact row208
  · exact row209
  · exact row210
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row215
  · exact row216
  · exact row217
  · exact row218
  · exact row219
  · exact row220
  · exact row221
  · exact row222
  · exact row223
  · exact row224
  · exact row225
  · exact row226
  · exact row227
  · exact row228
  · exact row229
  · exact row230
  · exact row231
  · exact row232
  · exact row233
  · exact row234
  · exact row235
  · exact row236
  · exact row237
  · exact row238
  · exact row239
  · exact row240
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247
  · exact row248
  · exact row249
  · exact row250
  · exact row251
  · exact row252
  · exact row253
  · exact row254
  · exact row255

private theorem row256 : Certified 256 := certify 256 85 134 (by decide +kernel)
private theorem row257 : Certified 257 := certify 257 85 134 (by decide +kernel)
private theorem row258 : Certified 258 := certify 258 84 137 (by decide +kernel)
private theorem row259 : Certified 259 := certify 259 100 166 (by decide +kernel)
private theorem row260 : Certified 260 := certify 260 119 173 (by decide +kernel)
private theorem row261 : Certified 261 := certify 261 86 155 (by decide +kernel)
private theorem row262 : Certified 262 := certify 262 95 157 (by decide +kernel)
private theorem row263 : Certified 263 := certify 263 83 132 (by decide +kernel)
private theorem row264 : Certified 264 := certify 264 94 163 (by decide +kernel)
private theorem row265 : Certified 265 := certify 265 133 209 (by decide +kernel)
private theorem row266 : Certified 266 := certify 266 104 164 (by decide +kernel)
private theorem row267 : Certified 267 := certify 267 95 159 (by decide +kernel)
private theorem row268 : Certified 268 := certify 268 82 141 (by decide +kernel)
private theorem row269 : Certified 269 := certify 269 96 152 (by decide +kernel)
private theorem row270 : Certified 270 := certify 270 99 159 (by decide +kernel)
private theorem row271 : Certified 271 := certify 271 82 143 (by decide +kernel)
private theorem row272 : Certified 272 := certify 272 102 148 (by decide +kernel)
private theorem row273 : Certified 273 := certify 273 110 175 (by decide +kernel)
private theorem row274 : Certified 274 := certify 274 103 192 (by decide +kernel)
private theorem row275 : Certified 275 := certify 275 101 162 (by decide +kernel)
private theorem row276 : Certified 276 := certify 276 126 175 (by decide +kernel)
private theorem row277 : Certified 277 := certify 277 86 141 (by decide +kernel)
private theorem row278 : Certified 278 := certify 278 99 146 (by decide +kernel)
private theorem row279 : Certified 279 := certify 279 116 171 (by decide +kernel)
private theorem row280 : Certified 280 := certify 280 87 127 (by decide +kernel)
private theorem row281 : Certified 281 := certify 281 124 168 (by decide +kernel)
private theorem row282 : Certified 282 := certify 282 82 130 (by decide +kernel)
private theorem row283 : Certified 283 := certify 283 96 158 (by decide +kernel)
private theorem row284 : Certified 284 := certify 284 106 183 (by decide +kernel)
private theorem row285 : Certified 285 := certify 285 86 128 (by decide +kernel)
private theorem row286 : Certified 286 := certify 286 113 180 (by decide +kernel)
private theorem row287 : Certified 287 := certify 287 128 179 (by decide +kernel)
private theorem row288 : Certified 288 := certify 288 113 165 (by decide +kernel)
private theorem row289 : Certified 289 := certify 289 105 152 (by decide +kernel)
private theorem row290 : Certified 290 := certify 290 84 141 (by decide +kernel)
private theorem row291 : Certified 291 := certify 291 106 161 (by decide +kernel)
private theorem row292 : Certified 292 := certify 292 121 166 (by decide +kernel)
private theorem row293 : Certified 293 := certify 293 90 156 (by decide +kernel)
private theorem row294 : Certified 294 := certify 294 106 149 (by decide +kernel)
private theorem row295 : Certified 295 := certify 295 118 177 (by decide +kernel)
private theorem row296 : Certified 296 := certify 296 123 182 (by decide +kernel)
private theorem row297 : Certified 297 := certify 297 114 162 (by decide +kernel)
private theorem row298 : Certified 298 := certify 298 121 185 (by decide +kernel)
private theorem row299 : Certified 299 := certify 299 97 163 (by decide +kernel)
private theorem row300 : Certified 300 := certify 300 111 141 (by decide +kernel)
private theorem row301 : Certified 301 := certify 301 92 141 (by decide +kernel)
private theorem row302 : Certified 302 := certify 302 115 166 (by decide +kernel)
private theorem row303 : Certified 303 := certify 303 106 154 (by decide +kernel)
private theorem row304 : Certified 304 := certify 304 114 156 (by decide +kernel)
private theorem row305 : Certified 305 := certify 305 110 174 (by decide +kernel)
private theorem row306 : Certified 306 := certify 306 113 158 (by decide +kernel)
private theorem row307 : Certified 307 := certify 307 130 191 (by decide +kernel)
private theorem row308 : Certified 308 := certify 308 113 169 (by decide +kernel)
private theorem row309 : Certified 309 := certify 309 114 163 (by decide +kernel)
private theorem row310 : Certified 310 := certify 310 96 152 (by decide +kernel)
private theorem row311 : Certified 311 := certify 311 110 166 (by decide +kernel)
private theorem row312 : Certified 312 := certify 312 91 132 (by decide +kernel)
private theorem row313 : Certified 313 := certify 313 112 166 (by decide +kernel)
private theorem row314 : Certified 314 := certify 314 135 195 (by decide +kernel)
private theorem row315 : Certified 315 := certify 315 155 217 (by decide +kernel)
private theorem row316 : Certified 316 := certify 316 117 172 (by decide +kernel)
private theorem row317 : Certified 317 := certify 317 127 193 (by decide +kernel)
private theorem row318 : Certified 318 := certify 318 119 182 (by decide +kernel)
private theorem row319 : Certified 319 := certify 319 115 168 (by decide +kernel)

private theorem group256 (i : Fin 64) : Certified (256+i.val) := by
  fin_cases i
  · exact row256
  · exact row257
  · exact row258
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271
  · exact row272
  · exact row273
  · exact row274
  · exact row275
  · exact row276
  · exact row277
  · exact row278
  · exact row279
  · exact row280
  · exact row281
  · exact row282
  · exact row283
  · exact row284
  · exact row285
  · exact row286
  · exact row287
  · exact row288
  · exact row289
  · exact row290
  · exact row291
  · exact row292
  · exact row293
  · exact row294
  · exact row295
  · exact row296
  · exact row297
  · exact row298
  · exact row299
  · exact row300
  · exact row301
  · exact row302
  · exact row303
  · exact row304
  · exact row305
  · exact row306
  · exact row307
  · exact row308
  · exact row309
  · exact row310
  · exact row311
  · exact row312
  · exact row313
  · exact row314
  · exact row315
  · exact row316
  · exact row317
  · exact row318
  · exact row319

private theorem row320 : Certified 320 := certify 320 132 188 (by decide +kernel)
private theorem row321 : Certified 321 := certify 321 135 207 (by decide +kernel)
private theorem row322 : Certified 322 := certify 322 88 139 (by decide +kernel)
private theorem row323 : Certified 323 := certify 323 109 156 (by decide +kernel)
private theorem row324 : Certified 324 := certify 324 123 185 (by decide +kernel)
private theorem row325 : Certified 325 := certify 325 101 174 (by decide +kernel)
private theorem row326 : Certified 326 := certify 326 104 174 (by decide +kernel)
private theorem row327 : Certified 327 := certify 327 146 211 (by decide +kernel)
private theorem row328 : Certified 328 := certify 328 128 174 (by decide +kernel)
private theorem row329 : Certified 329 := certify 329 127 169 (by decide +kernel)
private theorem row330 : Certified 330 := certify 330 140 193 (by decide +kernel)
private theorem row331 : Certified 331 := certify 331 121 174 (by decide +kernel)
private theorem row332 : Certified 332 := certify 332 118 178 (by decide +kernel)
private theorem row333 : Certified 333 := certify 333 121 180 (by decide +kernel)
private theorem row334 : Certified 334 := certify 334 119 172 (by decide +kernel)
private theorem row335 : Certified 335 := certify 335 118 173 (by decide +kernel)
private theorem row336 : Certified 336 := certify 336 128 182 (by decide +kernel)
private theorem row337 : Certified 337 := certify 337 103 165 (by decide +kernel)
private theorem row338 : Certified 338 := certify 338 100 147 (by decide +kernel)
private theorem row339 : Certified 339 := certify 339 118 168 (by decide +kernel)
private theorem row340 : Certified 340 := certify 340 118 168 (by decide +kernel)
private theorem row341 : Certified 341 := certify 341 101 147 (by decide +kernel)
private theorem row342 : Certified 342 := certify 342 121 173 (by decide +kernel)
private theorem row343 : Certified 343 := certify 343 132 172 (by decide +kernel)
private theorem row344 : Certified 344 := certify 344 120 162 (by decide +kernel)
private theorem row345 : Certified 345 := certify 345 132 186 (by decide +kernel)
private theorem row346 : Certified 346 := certify 346 121 166 (by decide +kernel)
private theorem row347 : Certified 347 := certify 347 129 192 (by decide +kernel)
private theorem row348 : Certified 348 := certify 348 120 189 (by decide +kernel)
private theorem row349 : Certified 349 := certify 349 124 186 (by decide +kernel)
private theorem row350 : Certified 350 := certify 350 129 187 (by decide +kernel)
private theorem row351 : Certified 351 := certify 351 127 180 (by decide +kernel)
private theorem row352 : Certified 352 := certify 352 128 181 (by decide +kernel)
private theorem row353 : Certified 353 := certify 353 133 187 (by decide +kernel)
private theorem row354 : Certified 354 := certify 354 160 204 (by decide +kernel)
private theorem row355 : Certified 355 := certify 355 110 172 (by decide +kernel)
private theorem row356 : Certified 356 := certify 356 143 188 (by decide +kernel)
private theorem row357 : Certified 357 := certify 357 125 189 (by decide +kernel)
private theorem row358 : Certified 358 := certify 358 138 196 (by decide +kernel)
private theorem row359 : Certified 359 := certify 359 126 168 (by decide +kernel)
private theorem row360 : Certified 360 := certify 360 134 180 (by decide +kernel)
private theorem row361 : Certified 361 := certify 361 129 194 (by decide +kernel)
private theorem row362 : Certified 362 := certify 362 150 214 (by decide +kernel)
private theorem row363 : Certified 363 := certify 363 148 203 (by decide +kernel)
private theorem row364 : Certified 364 := certify 364 118 172 (by decide +kernel)
private theorem row365 : Certified 365 := certify 365 126 177 (by decide +kernel)
private theorem row366 : Certified 366 := certify 366 133 178 (by decide +kernel)
private theorem row367 : Certified 367 := certify 367 111 170 (by decide +kernel)
private theorem row368 : Certified 368 := certify 368 135 191 (by decide +kernel)
private theorem row369 : Certified 369 := certify 369 115 171 (by decide +kernel)
private theorem row370 : Certified 370 := certify 370 152 209 (by decide +kernel)
private theorem row371 : Certified 371 := certify 371 143 184 (by decide +kernel)
private theorem row372 : Certified 372 := certify 372 148 221 (by decide +kernel)
private theorem row373 : Certified 373 := certify 373 135 198 (by decide +kernel)
private theorem row374 : Certified 374 := certify 374 158 211 (by decide +kernel)
private theorem row375 : Certified 375 := certify 375 155 198 (by decide +kernel)
private theorem row376 : Certified 376 := certify 376 118 163 (by decide +kernel)
private theorem row377 : Certified 377 := certify 377 122 174 (by decide +kernel)
private theorem row378 : Certified 378 := certify 378 118 176 (by decide +kernel)
private theorem row379 : Certified 379 := certify 379 123 185 (by decide +kernel)
private theorem row380 : Certified 380 := certify 380 124 182 (by decide +kernel)
private theorem row381 : Certified 381 := certify 381 142 193 (by decide +kernel)
private theorem row382 : Certified 382 := certify 382 144 192 (by decide +kernel)
private theorem row383 : Certified 383 := certify 383 175 236 (by decide +kernel)

private theorem group320 (i : Fin 64) : Certified (320+i.val) := by
  fin_cases i
  · exact row320
  · exact row321
  · exact row322
  · exact row323
  · exact row324
  · exact row325
  · exact row326
  · exact row327
  · exact row328
  · exact row329
  · exact row330
  · exact row331
  · exact row332
  · exact row333
  · exact row334
  · exact row335
  · exact row336
  · exact row337
  · exact row338
  · exact row339
  · exact row340
  · exact row341
  · exact row342
  · exact row343
  · exact row344
  · exact row345
  · exact row346
  · exact row347
  · exact row348
  · exact row349
  · exact row350
  · exact row351
  · exact row352
  · exact row353
  · exact row354
  · exact row355
  · exact row356
  · exact row357
  · exact row358
  · exact row359
  · exact row360
  · exact row361
  · exact row362
  · exact row363
  · exact row364
  · exact row365
  · exact row366
  · exact row367
  · exact row368
  · exact row369
  · exact row370
  · exact row371
  · exact row372
  · exact row373
  · exact row374
  · exact row375
  · exact row376
  · exact row377
  · exact row378
  · exact row379
  · exact row380
  · exact row381
  · exact row382
  · exact row383

private theorem row384 : Certified 384 := certify 384 186 250 (by decide +kernel)
private theorem row385 : Certified 385 := certify 385 158 207 (by decide +kernel)
private theorem row386 : Certified 386 := certify 386 148 207 (by decide +kernel)
private theorem row387 : Certified 387 := certify 387 145 193 (by decide +kernel)
private theorem row388 : Certified 388 := certify 388 127 179 (by decide +kernel)
private theorem row389 : Certified 389 := certify 389 155 224 (by decide +kernel)
private theorem row390 : Certified 390 := certify 390 133 197 (by decide +kernel)
private theorem row391 : Certified 391 := certify 391 148 197 (by decide +kernel)
private theorem row392 : Certified 392 := certify 392 139 186 (by decide +kernel)
private theorem row393 : Certified 393 := certify 393 167 220 (by decide +kernel)
private theorem row394 : Certified 394 := certify 394 135 182 (by decide +kernel)
private theorem row395 : Certified 395 := certify 395 151 195 (by decide +kernel)
private theorem row396 : Certified 396 := certify 396 134 202 (by decide +kernel)
private theorem row397 : Certified 397 := certify 397 146 216 (by decide +kernel)
private theorem row398 : Certified 398 := certify 398 120 175 (by decide +kernel)
private theorem row399 : Certified 399 := certify 399 156 216 (by decide +kernel)
private theorem row400 : Certified 400 := certify 400 130 190 (by decide +kernel)
private theorem row401 : Certified 401 := certify 401 161 217 (by decide +kernel)
private theorem row402 : Certified 402 := certify 402 124 171 (by decide +kernel)
private theorem row403 : Certified 403 := certify 403 123 177 (by decide +kernel)
private theorem row404 : Certified 404 := certify 404 141 203 (by decide +kernel)
private theorem row405 : Certified 405 := certify 405 176 236 (by decide +kernel)
private theorem row406 : Certified 406 := certify 406 143 203 (by decide +kernel)
private theorem row407 : Certified 407 := certify 407 145 195 (by decide +kernel)
private theorem row408 : Certified 408 := certify 408 134 191 (by decide +kernel)
private theorem row409 : Certified 409 := certify 409 140 205 (by decide +kernel)
private theorem row410 : Certified 410 := certify 410 149 218 (by decide +kernel)
private theorem row411 : Certified 411 := certify 411 145 188 (by decide +kernel)
private theorem row412 : Certified 412 := certify 412 162 205 (by decide +kernel)
private theorem row413 : Certified 413 := certify 413 129 179 (by decide +kernel)
private theorem row414 : Certified 414 := certify 414 141 197 (by decide +kernel)
private theorem row415 : Certified 415 := certify 415 155 209 (by decide +kernel)
private theorem row416 : Certified 416 := certify 416 162 210 (by decide +kernel)
private theorem row417 : Certified 417 := certify 417 159 238 (by decide +kernel)
private theorem row418 : Certified 418 := certify 418 166 219 (by decide +kernel)
private theorem row419 : Certified 419 := certify 419 133 181 (by decide +kernel)
private theorem row420 : Certified 420 := certify 420 130 193 (by decide +kernel)
private theorem row421 : Certified 421 := certify 421 175 239 (by decide +kernel)
private theorem row422 : Certified 422 := certify 422 131 202 (by decide +kernel)
private theorem row423 : Certified 423 := certify 423 141 190 (by decide +kernel)
private theorem row424 : Certified 424 := certify 424 163 225 (by decide +kernel)
private theorem row425 : Certified 425 := certify 425 145 199 (by decide +kernel)
private theorem row426 : Certified 426 := certify 426 145 212 (by decide +kernel)
private theorem row427 : Certified 427 := certify 427 119 159 (by decide +kernel)
private theorem row428 : Certified 428 := certify 428 133 187 (by decide +kernel)
private theorem row429 : Certified 429 := certify 429 142 209 (by decide +kernel)
private theorem row430 : Certified 430 := certify 430 150 209 (by decide +kernel)
private theorem row431 : Certified 431 := certify 431 135 197 (by decide +kernel)
private theorem row432 : Certified 432 := certify 432 145 193 (by decide +kernel)
private theorem row433 : Certified 433 := certify 433 133 200 (by decide +kernel)
private theorem row434 : Certified 434 := certify 434 151 184 (by decide +kernel)
private theorem row435 : Certified 435 := certify 435 154 233 (by decide +kernel)
private theorem row436 : Certified 436 := certify 436 133 208 (by decide +kernel)
private theorem row437 : Certified 437 := certify 437 168 205 (by decide +kernel)
private theorem row438 : Certified 438 := certify 438 166 217 (by decide +kernel)
private theorem row439 : Certified 439 := certify 439 173 220 (by decide +kernel)
private theorem row440 : Certified 440 := certify 440 140 179 (by decide +kernel)
private theorem row441 : Certified 441 := certify 441 148 215 (by decide +kernel)
private theorem row442 : Certified 442 := certify 442 168 219 (by decide +kernel)
private theorem row443 : Certified 443 := certify 443 161 229 (by decide +kernel)
private theorem row444 : Certified 444 := certify 444 139 188 (by decide +kernel)
private theorem row445 : Certified 445 := certify 445 163 214 (by decide +kernel)
private theorem row446 : Certified 446 := certify 446 162 249 (by decide +kernel)
private theorem row447 : Certified 447 := certify 447 151 222 (by decide +kernel)

private theorem group384 (i : Fin 64) : Certified (384+i.val) := by
  fin_cases i
  · exact row384
  · exact row385
  · exact row386
  · exact row387
  · exact row388
  · exact row389
  · exact row390
  · exact row391
  · exact row392
  · exact row393
  · exact row394
  · exact row395
  · exact row396
  · exact row397
  · exact row398
  · exact row399
  · exact row400
  · exact row401
  · exact row402
  · exact row403
  · exact row404
  · exact row405
  · exact row406
  · exact row407
  · exact row408
  · exact row409
  · exact row410
  · exact row411
  · exact row412
  · exact row413
  · exact row414
  · exact row415
  · exact row416
  · exact row417
  · exact row418
  · exact row419
  · exact row420
  · exact row421
  · exact row422
  · exact row423
  · exact row424
  · exact row425
  · exact row426
  · exact row427
  · exact row428
  · exact row429
  · exact row430
  · exact row431
  · exact row432
  · exact row433
  · exact row434
  · exact row435
  · exact row436
  · exact row437
  · exact row438
  · exact row439
  · exact row440
  · exact row441
  · exact row442
  · exact row443
  · exact row444
  · exact row445
  · exact row446
  · exact row447

private theorem row448 : Certified 448 := certify 448 153 215 (by decide +kernel)
private theorem row449 : Certified 449 := certify 449 146 202 (by decide +kernel)
private theorem row450 : Certified 450 := certify 450 165 214 (by decide +kernel)
private theorem row451 : Certified 451 := certify 451 134 210 (by decide +kernel)
private theorem row452 : Certified 452 := certify 452 140 183 (by decide +kernel)
private theorem row453 : Certified 453 := certify 453 180 239 (by decide +kernel)
private theorem row454 : Certified 454 := certify 454 158 212 (by decide +kernel)
private theorem row455 : Certified 455 := certify 455 134 177 (by decide +kernel)
private theorem row456 : Certified 456 := certify 456 153 215 (by decide +kernel)
private theorem row457 : Certified 457 := certify 457 138 195 (by decide +kernel)
private theorem row458 : Certified 458 := certify 458 172 235 (by decide +kernel)
private theorem row459 : Certified 459 := certify 459 165 219 (by decide +kernel)
private theorem row460 : Certified 460 := certify 460 148 216 (by decide +kernel)
private theorem row461 : Certified 461 := certify 461 144 193 (by decide +kernel)
private theorem row462 : Certified 462 := certify 462 212 255 (by decide +kernel)
private theorem row463 : Certified 463 := certify 463 176 223 (by decide +kernel)
private theorem row464 : Certified 464 := certify 464 146 213 (by decide +kernel)
private theorem row465 : Certified 465 := certify 465 164 213 (by decide +kernel)
private theorem row466 : Certified 466 := certify 466 170 216 (by decide +kernel)
private theorem row467 : Certified 467 := certify 467 169 223 (by decide +kernel)
private theorem row468 : Certified 468 := certify 468 180 246 (by decide +kernel)
private theorem row469 : Certified 469 := certify 469 158 220 (by decide +kernel)
private theorem row470 : Certified 470 := certify 470 172 221 (by decide +kernel)
private theorem row471 : Certified 471 := certify 471 162 226 (by decide +kernel)
private theorem row472 : Certified 472 := certify 472 185 248 (by decide +kernel)
private theorem row473 : Certified 473 := certify 473 150 206 (by decide +kernel)
private theorem row474 : Certified 474 := certify 474 186 252 (by decide +kernel)
private theorem row475 : Certified 475 := certify 475 157 202 (by decide +kernel)
private theorem row476 : Certified 476 := certify 476 165 215 (by decide +kernel)
private theorem row477 : Certified 477 := certify 477 170 244 (by decide +kernel)
private theorem row478 : Certified 478 := certify 478 168 226 (by decide +kernel)
private theorem row479 : Certified 479 := certify 479 149 222 (by decide +kernel)
private theorem row480 : Certified 480 := certify 480 153 209 (by decide +kernel)
private theorem row481 : Certified 481 := certify 481 194 260 (by decide +kernel)
private theorem row482 : Certified 482 := certify 482 146 208 (by decide +kernel)
private theorem row483 : Certified 483 := certify 483 185 231 (by decide +kernel)
private theorem row484 : Certified 484 := certify 484 178 236 (by decide +kernel)
private theorem row485 : Certified 485 := certify 485 166 222 (by decide +kernel)
private theorem row486 : Certified 486 := certify 486 192 247 (by decide +kernel)
private theorem row487 : Certified 487 := certify 487 188 241 (by decide +kernel)
private theorem row488 : Certified 488 := certify 488 175 241 (by decide +kernel)
private theorem row489 : Certified 489 := certify 489 200 262 (by decide +kernel)
private theorem row490 : Certified 490 := certify 490 183 235 (by decide +kernel)
private theorem row491 : Certified 491 := certify 491 176 219 (by decide +kernel)
private theorem row492 : Certified 492 := certify 492 157 225 (by decide +kernel)
private theorem row493 : Certified 493 := certify 493 195 253 (by decide +kernel)
private theorem row494 : Certified 494 := certify 494 148 189 (by decide +kernel)
private theorem row495 : Certified 495 := certify 495 181 251 (by decide +kernel)
private theorem row496 : Certified 496 := certify 496 174 229 (by decide +kernel)
private theorem row497 : Certified 497 := certify 497 154 207 (by decide +kernel)
private theorem row498 : Certified 498 := certify 498 190 246 (by decide +kernel)
private theorem row499 : Certified 499 := certify 499 215 270 (by decide +kernel)
private theorem row500 : Certified 500 := certify 500 159 235 (by decide +kernel)
private theorem row501 : Certified 501 := certify 501 170 220 (by decide +kernel)
private theorem row502 : Certified 502 := certify 502 212 269 (by decide +kernel)
private theorem row503 : Certified 503 := certify 503 159 222 (by decide +kernel)
private theorem row504 : Certified 504 := certify 504 162 227 (by decide +kernel)
private theorem row505 : Certified 505 := certify 505 168 236 (by decide +kernel)
private theorem row506 : Certified 506 := certify 506 177 236 (by decide +kernel)
private theorem row507 : Certified 507 := certify 507 153 209 (by decide +kernel)
private theorem row508 : Certified 508 := certify 508 156 206 (by decide +kernel)
private theorem row509 : Certified 509 := certify 509 164 218 (by decide +kernel)
private theorem row510 : Certified 510 := certify 510 183 234 (by decide +kernel)
private theorem row511 : Certified 511 := certify 511 177 230 (by decide +kernel)

private theorem group448 (i : Fin 64) : Certified (448+i.val) := by
  fin_cases i
  · exact row448
  · exact row449
  · exact row450
  · exact row451
  · exact row452
  · exact row453
  · exact row454
  · exact row455
  · exact row456
  · exact row457
  · exact row458
  · exact row459
  · exact row460
  · exact row461
  · exact row462
  · exact row463
  · exact row464
  · exact row465
  · exact row466
  · exact row467
  · exact row468
  · exact row469
  · exact row470
  · exact row471
  · exact row472
  · exact row473
  · exact row474
  · exact row475
  · exact row476
  · exact row477
  · exact row478
  · exact row479
  · exact row480
  · exact row481
  · exact row482
  · exact row483
  · exact row484
  · exact row485
  · exact row486
  · exact row487
  · exact row488
  · exact row489
  · exact row490
  · exact row491
  · exact row492
  · exact row493
  · exact row494
  · exact row495
  · exact row496
  · exact row497
  · exact row498
  · exact row499
  · exact row500
  · exact row501
  · exact row502
  · exact row503
  · exact row504
  · exact row505
  · exact row506
  · exact row507
  · exact row508
  · exact row509
  · exact row510
  · exact row511

private theorem row512 : Certified 512 := certify 512 140 196 (by decide +kernel)
private theorem row513 : Certified 513 := certify 513 192 240 (by decide +kernel)
private theorem row514 : Certified 514 := certify 514 186 251 (by decide +kernel)
private theorem row515 : Certified 515 := certify 515 183 231 (by decide +kernel)
private theorem row516 : Certified 516 := certify 516 187 248 (by decide +kernel)
private theorem row517 : Certified 517 := certify 517 149 200 (by decide +kernel)
private theorem row518 : Certified 518 := certify 518 170 217 (by decide +kernel)
private theorem row519 : Certified 519 := certify 519 212 258 (by decide +kernel)
private theorem row520 : Certified 520 := certify 520 190 258 (by decide +kernel)
private theorem row521 : Certified 521 := certify 521 173 246 (by decide +kernel)
private theorem row522 : Certified 522 := certify 522 188 239 (by decide +kernel)
private theorem row523 : Certified 523 := certify 523 190 255 (by decide +kernel)
private theorem row524 : Certified 524 := certify 524 189 242 (by decide +kernel)
private theorem row525 : Certified 525 := certify 525 195 238 (by decide +kernel)
private theorem row526 : Certified 526 := certify 526 191 245 (by decide +kernel)
private theorem row527 : Certified 527 := certify 527 170 235 (by decide +kernel)
private theorem row528 : Certified 528 := certify 528 180 251 (by decide +kernel)
private theorem row529 : Certified 529 := certify 529 193 257 (by decide +kernel)
private theorem row530 : Certified 530 := certify 530 202 259 (by decide +kernel)
private theorem row531 : Certified 531 := certify 531 184 237 (by decide +kernel)
private theorem row532 : Certified 532 := certify 532 179 231 (by decide +kernel)
private theorem row533 : Certified 533 := certify 533 226 280 (by decide +kernel)
private theorem row534 : Certified 534 := certify 534 169 233 (by decide +kernel)
private theorem row535 : Certified 535 := certify 535 198 251 (by decide +kernel)
private theorem row536 : Certified 536 := certify 536 156 206 (by decide +kernel)
private theorem row537 : Certified 537 := certify 537 206 246 (by decide +kernel)
private theorem row538 : Certified 538 := certify 538 206 266 (by decide +kernel)
private theorem row539 : Certified 539 := certify 539 223 266 (by decide +kernel)
private theorem row540 : Certified 540 := certify 540 197 260 (by decide +kernel)
private theorem row541 : Certified 541 := certify 541 201 268 (by decide +kernel)
private theorem row542 : Certified 542 := certify 542 198 264 (by decide +kernel)
private theorem row543 : Certified 543 := certify 543 164 210 (by decide +kernel)
private theorem row544 : Certified 544 := certify 544 234 282 (by decide +kernel)
private theorem row545 : Certified 545 := certify 545 189 250 (by decide +kernel)
private theorem row546 : Certified 546 := certify 546 224 271 (by decide +kernel)
private theorem row547 : Certified 547 := certify 547 201 263 (by decide +kernel)
private theorem row548 : Certified 548 := certify 548 186 262 (by decide +kernel)
private theorem row549 : Certified 549 := certify 549 217 257 (by decide +kernel)
private theorem row550 : Certified 550 := certify 550 179 234 (by decide +kernel)
private theorem row551 : Certified 551 := certify 551 182 238 (by decide +kernel)
private theorem row552 : Certified 552 := certify 552 194 258 (by decide +kernel)
private theorem row553 : Certified 553 := certify 553 194 261 (by decide +kernel)
private theorem row554 : Certified 554 := certify 554 183 251 (by decide +kernel)
private theorem row555 : Certified 555 := certify 555 206 278 (by decide +kernel)
private theorem row556 : Certified 556 := certify 556 167 214 (by decide +kernel)
private theorem row557 : Certified 557 := certify 557 221 275 (by decide +kernel)
private theorem row558 : Certified 558 := certify 558 196 249 (by decide +kernel)
private theorem row559 : Certified 559 := certify 559 158 214 (by decide +kernel)
private theorem row560 : Certified 560 := certify 560 180 225 (by decide +kernel)
private theorem row561 : Certified 561 := certify 561 180 235 (by decide +kernel)
private theorem row562 : Certified 562 := certify 562 207 257 (by decide +kernel)
private theorem row563 : Certified 563 := certify 563 180 245 (by decide +kernel)
private theorem row564 : Certified 564 := certify 564 262 295 (by decide +kernel)
private theorem row565 : Certified 565 := certify 565 181 252 (by decide +kernel)
private theorem row566 : Certified 566 := certify 566 193 239 (by decide +kernel)
private theorem row567 : Certified 567 := certify 567 207 250 (by decide +kernel)
private theorem row568 : Certified 568 := certify 568 248 294 (by decide +kernel)
private theorem row569 : Certified 569 := certify 569 200 254 (by decide +kernel)
private theorem row570 : Certified 570 := certify 570 176 216 (by decide +kernel)
private theorem row571 : Certified 571 := certify 571 216 268 (by decide +kernel)
private theorem row572 : Certified 572 := certify 572 205 249 (by decide +kernel)
private theorem row573 : Certified 573 := certify 573 164 220 (by decide +kernel)
private theorem row574 : Certified 574 := certify 574 225 271 (by decide +kernel)
private theorem row575 : Certified 575 := certify 575 180 232 (by decide +kernel)

private theorem group512 (i : Fin 64) : Certified (512+i.val) := by
  fin_cases i
  · exact row512
  · exact row513
  · exact row514
  · exact row515
  · exact row516
  · exact row517
  · exact row518
  · exact row519
  · exact row520
  · exact row521
  · exact row522
  · exact row523
  · exact row524
  · exact row525
  · exact row526
  · exact row527
  · exact row528
  · exact row529
  · exact row530
  · exact row531
  · exact row532
  · exact row533
  · exact row534
  · exact row535
  · exact row536
  · exact row537
  · exact row538
  · exact row539
  · exact row540
  · exact row541
  · exact row542
  · exact row543
  · exact row544
  · exact row545
  · exact row546
  · exact row547
  · exact row548
  · exact row549
  · exact row550
  · exact row551
  · exact row552
  · exact row553
  · exact row554
  · exact row555
  · exact row556
  · exact row557
  · exact row558
  · exact row559
  · exact row560
  · exact row561
  · exact row562
  · exact row563
  · exact row564
  · exact row565
  · exact row566
  · exact row567
  · exact row568
  · exact row569
  · exact row570
  · exact row571
  · exact row572
  · exact row573
  · exact row574
  · exact row575

private theorem row576 : Certified 576 := certify 576 185 252 (by decide +kernel)
private theorem row577 : Certified 577 := certify 577 203 250 (by decide +kernel)
private theorem row578 : Certified 578 := certify 578 208 266 (by decide +kernel)
private theorem row579 : Certified 579 := certify 579 256 301 (by decide +kernel)
private theorem row580 : Certified 580 := certify 580 247 300 (by decide +kernel)
private theorem row581 : Certified 581 := certify 581 207 258 (by decide +kernel)
private theorem row582 : Certified 582 := certify 582 179 248 (by decide +kernel)
private theorem row583 : Certified 583 := certify 583 230 277 (by decide +kernel)
private theorem row584 : Certified 584 := certify 584 186 249 (by decide +kernel)
private theorem row585 : Certified 585 := certify 585 241 293 (by decide +kernel)
private theorem row586 : Certified 586 := certify 586 200 254 (by decide +kernel)
private theorem row587 : Certified 587 := certify 587 210 261 (by decide +kernel)
private theorem row588 : Certified 588 := certify 588 196 256 (by decide +kernel)
private theorem row589 : Certified 589 := certify 589 204 268 (by decide +kernel)
private theorem row590 : Certified 590 := certify 590 190 244 (by decide +kernel)
private theorem row591 : Certified 591 := certify 591 187 253 (by decide +kernel)
private theorem row592 : Certified 592 := certify 592 205 260 (by decide +kernel)
private theorem row593 : Certified 593 := certify 593 206 264 (by decide +kernel)
private theorem row594 : Certified 594 := certify 594 209 264 (by decide +kernel)
private theorem row595 : Certified 595 := certify 595 213 285 (by decide +kernel)
private theorem row596 : Certified 596 := certify 596 208 266 (by decide +kernel)
private theorem row597 : Certified 597 := certify 597 199 261 (by decide +kernel)
private theorem row598 : Certified 598 := certify 598 233 299 (by decide +kernel)
private theorem row599 : Certified 599 := certify 599 210 260 (by decide +kernel)
private theorem row600 : Certified 600 := certify 600 164 221 (by decide +kernel)
private theorem row601 : Certified 601 := certify 601 233 285 (by decide +kernel)
private theorem row602 : Certified 602 := certify 602 201 255 (by decide +kernel)
private theorem row603 : Certified 603 := certify 603 234 296 (by decide +kernel)
private theorem row604 : Certified 604 := certify 604 193 251 (by decide +kernel)
private theorem row605 : Certified 605 := certify 605 208 252 (by decide +kernel)
private theorem row606 : Certified 606 := certify 606 208 259 (by decide +kernel)
private theorem row607 : Certified 607 := certify 607 226 315 (by decide +kernel)
private theorem row608 : Certified 608 := certify 608 216 266 (by decide +kernel)
private theorem row609 : Certified 609 := certify 609 222 267 (by decide +kernel)
private theorem row610 : Certified 610 := certify 610 195 246 (by decide +kernel)
private theorem row611 : Certified 611 := certify 611 238 296 (by decide +kernel)
private theorem row612 : Certified 612 := certify 612 235 289 (by decide +kernel)
private theorem row613 : Certified 613 := certify 613 208 270 (by decide +kernel)
private theorem row614 : Certified 614 := certify 614 208 274 (by decide +kernel)
private theorem row615 : Certified 615 := certify 615 196 246 (by decide +kernel)
private theorem row616 : Certified 616 := certify 616 219 279 (by decide +kernel)
private theorem row617 : Certified 617 := certify 617 256 318 (by decide +kernel)
private theorem row618 : Certified 618 := certify 618 195 267 (by decide +kernel)
private theorem row619 : Certified 619 := certify 619 184 234 (by decide +kernel)
private theorem row620 : Certified 620 := certify 620 232 295 (by decide +kernel)
private theorem row621 : Certified 621 := certify 621 201 249 (by decide +kernel)
private theorem row622 : Certified 622 := certify 622 250 307 (by decide +kernel)
private theorem row623 : Certified 623 := certify 623 216 281 (by decide +kernel)
private theorem row624 : Certified 624 := certify 624 198 253 (by decide +kernel)
private theorem row625 : Certified 625 := certify 625 233 298 (by decide +kernel)
private theorem row626 : Certified 626 := certify 626 231 277 (by decide +kernel)
private theorem row627 : Certified 627 := certify 627 238 301 (by decide +kernel)
private theorem row628 : Certified 628 := certify 628 282 350 (by decide +kernel)
private theorem row629 : Certified 629 := certify 629 197 262 (by decide +kernel)
private theorem row630 : Certified 630 := certify 630 249 317 (by decide +kernel)
private theorem row631 : Certified 631 := certify 631 198 251 (by decide +kernel)
private theorem row632 : Certified 632 := certify 632 207 249 (by decide +kernel)
private theorem row633 : Certified 633 := certify 633 243 293 (by decide +kernel)
private theorem row634 : Certified 634 := certify 634 236 283 (by decide +kernel)
private theorem row635 : Certified 635 := certify 635 221 277 (by decide +kernel)
private theorem row636 : Certified 636 := certify 636 194 244 (by decide +kernel)
private theorem row637 : Certified 637 := certify 637 218 268 (by decide +kernel)
private theorem row638 : Certified 638 := certify 638 226 274 (by decide +kernel)
private theorem row639 : Certified 639 := certify 639 257 315 (by decide +kernel)

private theorem group576 (i : Fin 64) : Certified (576+i.val) := by
  fin_cases i
  · exact row576
  · exact row577
  · exact row578
  · exact row579
  · exact row580
  · exact row581
  · exact row582
  · exact row583
  · exact row584
  · exact row585
  · exact row586
  · exact row587
  · exact row588
  · exact row589
  · exact row590
  · exact row591
  · exact row592
  · exact row593
  · exact row594
  · exact row595
  · exact row596
  · exact row597
  · exact row598
  · exact row599
  · exact row600
  · exact row601
  · exact row602
  · exact row603
  · exact row604
  · exact row605
  · exact row606
  · exact row607
  · exact row608
  · exact row609
  · exact row610
  · exact row611
  · exact row612
  · exact row613
  · exact row614
  · exact row615
  · exact row616
  · exact row617
  · exact row618
  · exact row619
  · exact row620
  · exact row621
  · exact row622
  · exact row623
  · exact row624
  · exact row625
  · exact row626
  · exact row627
  · exact row628
  · exact row629
  · exact row630
  · exact row631
  · exact row632
  · exact row633
  · exact row634
  · exact row635
  · exact row636
  · exact row637
  · exact row638
  · exact row639

private theorem row640 : Certified 640 := certify 640 231 295 (by decide +kernel)
private theorem row641 : Certified 641 := certify 641 209 254 (by decide +kernel)
private theorem row642 : Certified 642 := certify 642 197 238 (by decide +kernel)
private theorem row643 : Certified 643 := certify 643 257 298 (by decide +kernel)
private theorem row644 : Certified 644 := certify 644 212 267 (by decide +kernel)
private theorem row645 : Certified 645 := certify 645 230 282 (by decide +kernel)
private theorem row646 : Certified 646 := certify 646 223 264 (by decide +kernel)
private theorem row647 : Certified 647 := certify 647 257 323 (by decide +kernel)
private theorem row648 : Certified 648 := certify 648 216 279 (by decide +kernel)
private theorem row649 : Certified 649 := certify 649 235 302 (by decide +kernel)
private theorem row650 : Certified 650 := certify 650 205 258 (by decide +kernel)
private theorem row651 : Certified 651 := certify 651 222 295 (by decide +kernel)
private theorem row652 : Certified 652 := certify 652 240 301 (by decide +kernel)
private theorem row653 : Certified 653 := certify 653 244 302 (by decide +kernel)
private theorem row654 : Certified 654 := certify 654 224 272 (by decide +kernel)
private theorem row655 : Certified 655 := certify 655 227 264 (by decide +kernel)
private theorem row656 : Certified 656 := certify 656 249 318 (by decide +kernel)
private theorem row657 : Certified 657 := certify 657 254 304 (by decide +kernel)
private theorem row658 : Certified 658 := certify 658 245 302 (by decide +kernel)
private theorem row659 : Certified 659 := certify 659 230 271 (by decide +kernel)
private theorem row660 : Certified 660 := certify 660 250 310 (by decide +kernel)
private theorem row661 : Certified 661 := certify 661 244 298 (by decide +kernel)
private theorem row662 : Certified 662 := certify 662 217 255 (by decide +kernel)
private theorem row663 : Certified 663 := certify 663 222 303 (by decide +kernel)
private theorem row664 : Certified 664 := certify 664 224 278 (by decide +kernel)
private theorem row665 : Certified 665 := certify 665 254 317 (by decide +kernel)
private theorem row666 : Certified 666 := certify 666 258 327 (by decide +kernel)
private theorem row667 : Certified 667 := certify 667 229 295 (by decide +kernel)
private theorem row668 : Certified 668 := certify 668 220 276 (by decide +kernel)
private theorem row669 : Certified 669 := certify 669 208 273 (by decide +kernel)
private theorem row670 : Certified 670 := certify 670 249 310 (by decide +kernel)
private theorem row671 : Certified 671 := certify 671 248 293 (by decide +kernel)
private theorem row672 : Certified 672 := certify 672 222 282 (by decide +kernel)
private theorem row673 : Certified 673 := certify 673 244 314 (by decide +kernel)
private theorem row674 : Certified 674 := certify 674 264 310 (by decide +kernel)
private theorem row675 : Certified 675 := certify 675 212 287 (by decide +kernel)
private theorem row676 : Certified 676 := certify 676 240 283 (by decide +kernel)
private theorem row677 : Certified 677 := certify 677 261 311 (by decide +kernel)
private theorem row678 : Certified 678 := certify 678 230 289 (by decide +kernel)
private theorem row679 : Certified 679 := certify 679 249 286 (by decide +kernel)
private theorem row680 : Certified 680 := certify 680 246 317 (by decide +kernel)
private theorem row681 : Certified 681 := certify 681 235 282 (by decide +kernel)
private theorem row682 : Certified 682 := certify 682 237 293 (by decide +kernel)
private theorem row683 : Certified 683 := certify 683 240 302 (by decide +kernel)
private theorem row684 : Certified 684 := certify 684 217 271 (by decide +kernel)
private theorem row685 : Certified 685 := certify 685 225 280 (by decide +kernel)
private theorem row686 : Certified 686 := certify 686 253 310 (by decide +kernel)
private theorem row687 : Certified 687 := certify 687 273 329 (by decide +kernel)
private theorem row688 : Certified 688 := certify 688 254 319 (by decide +kernel)
private theorem row689 : Certified 689 := certify 689 300 337 (by decide +kernel)
private theorem row690 : Certified 690 := certify 690 246 309 (by decide +kernel)
private theorem row691 : Certified 691 := certify 691 206 282 (by decide +kernel)
private theorem row692 : Certified 692 := certify 692 236 290 (by decide +kernel)
private theorem row693 : Certified 693 := certify 693 218 262 (by decide +kernel)
private theorem row694 : Certified 694 := certify 694 234 282 (by decide +kernel)
private theorem row695 : Certified 695 := certify 695 238 285 (by decide +kernel)
private theorem row696 : Certified 696 := certify 696 229 277 (by decide +kernel)
private theorem row697 : Certified 697 := certify 697 242 296 (by decide +kernel)
private theorem row698 : Certified 698 := certify 698 244 290 (by decide +kernel)
private theorem row699 : Certified 699 := certify 699 243 289 (by decide +kernel)
private theorem row700 : Certified 700 := certify 700 256 322 (by decide +kernel)
private theorem row701 : Certified 701 := certify 701 261 313 (by decide +kernel)
private theorem row702 : Certified 702 := certify 702 268 340 (by decide +kernel)
private theorem row703 : Certified 703 := certify 703 251 304 (by decide +kernel)

private theorem group640 (i : Fin 64) : Certified (640+i.val) := by
  fin_cases i
  · exact row640
  · exact row641
  · exact row642
  · exact row643
  · exact row644
  · exact row645
  · exact row646
  · exact row647
  · exact row648
  · exact row649
  · exact row650
  · exact row651
  · exact row652
  · exact row653
  · exact row654
  · exact row655
  · exact row656
  · exact row657
  · exact row658
  · exact row659
  · exact row660
  · exact row661
  · exact row662
  · exact row663
  · exact row664
  · exact row665
  · exact row666
  · exact row667
  · exact row668
  · exact row669
  · exact row670
  · exact row671
  · exact row672
  · exact row673
  · exact row674
  · exact row675
  · exact row676
  · exact row677
  · exact row678
  · exact row679
  · exact row680
  · exact row681
  · exact row682
  · exact row683
  · exact row684
  · exact row685
  · exact row686
  · exact row687
  · exact row688
  · exact row689
  · exact row690
  · exact row691
  · exact row692
  · exact row693
  · exact row694
  · exact row695
  · exact row696
  · exact row697
  · exact row698
  · exact row699
  · exact row700
  · exact row701
  · exact row702
  · exact row703

private theorem row704 : Certified 704 := certify 704 264 322 (by decide +kernel)
private theorem row705 : Certified 705 := certify 705 239 286 (by decide +kernel)
private theorem row706 : Certified 706 := certify 706 205 265 (by decide +kernel)
private theorem row707 : Certified 707 := certify 707 261 324 (by decide +kernel)
private theorem row708 : Certified 708 := certify 708 241 293 (by decide +kernel)
private theorem row709 : Certified 709 := certify 709 240 306 (by decide +kernel)
private theorem row710 : Certified 710 := certify 710 188 232 (by decide +kernel)
private theorem row711 : Certified 711 := certify 711 258 319 (by decide +kernel)
private theorem row712 : Certified 712 := certify 712 261 313 (by decide +kernel)
private theorem row713 : Certified 713 := certify 713 256 297 (by decide +kernel)
private theorem row714 : Certified 714 := certify 714 249 317 (by decide +kernel)
private theorem row715 : Certified 715 := certify 715 275 332 (by decide +kernel)
private theorem row716 : Certified 716 := certify 716 262 323 (by decide +kernel)
private theorem row717 : Certified 717 := certify 717 245 310 (by decide +kernel)
private theorem row718 : Certified 718 := certify 718 237 296 (by decide +kernel)
private theorem row719 : Certified 719 := certify 719 219 265 (by decide +kernel)
private theorem row720 : Certified 720 := certify 720 228 282 (by decide +kernel)
private theorem row721 : Certified 721 := certify 721 242 304 (by decide +kernel)
private theorem row722 : Certified 722 := certify 722 265 317 (by decide +kernel)
private theorem row723 : Certified 723 := certify 723 267 319 (by decide +kernel)
private theorem row724 : Certified 724 := certify 724 224 280 (by decide +kernel)
private theorem row725 : Certified 725 := certify 725 250 312 (by decide +kernel)
private theorem row726 : Certified 726 := certify 726 252 305 (by decide +kernel)
private theorem row727 : Certified 727 := certify 727 251 313 (by decide +kernel)
private theorem row728 : Certified 728 := certify 728 269 326 (by decide +kernel)
private theorem row729 : Certified 729 := certify 729 252 294 (by decide +kernel)
private theorem row730 : Certified 730 := certify 730 244 294 (by decide +kernel)
private theorem row731 : Certified 731 := certify 731 247 298 (by decide +kernel)
private theorem row732 : Certified 732 := certify 732 296 350 (by decide +kernel)
private theorem row733 : Certified 733 := certify 733 298 346 (by decide +kernel)
private theorem row734 : Certified 734 := certify 734 256 310 (by decide +kernel)
private theorem row735 : Certified 735 := certify 735 261 323 (by decide +kernel)
private theorem row736 : Certified 736 := certify 736 246 296 (by decide +kernel)
private theorem row737 : Certified 737 := certify 737 245 305 (by decide +kernel)
private theorem row738 : Certified 738 := certify 738 243 316 (by decide +kernel)
private theorem row739 : Certified 739 := certify 739 235 285 (by decide +kernel)
private theorem row740 : Certified 740 := certify 740 277 333 (by decide +kernel)
private theorem row741 : Certified 741 := certify 741 241 302 (by decide +kernel)
private theorem row742 : Certified 742 := certify 742 270 327 (by decide +kernel)
private theorem row743 : Certified 743 := certify 743 249 300 (by decide +kernel)
private theorem row744 : Certified 744 := certify 744 250 302 (by decide +kernel)
private theorem row745 : Certified 745 := certify 745 226 277 (by decide +kernel)
private theorem row746 : Certified 746 := certify 746 249 302 (by decide +kernel)
private theorem row747 : Certified 747 := certify 747 265 334 (by decide +kernel)
private theorem row748 : Certified 748 := certify 748 265 324 (by decide +kernel)
private theorem row749 : Certified 749 := certify 749 243 296 (by decide +kernel)
private theorem row750 : Certified 750 := certify 750 259 306 (by decide +kernel)
private theorem row751 : Certified 751 := certify 751 300 361 (by decide +kernel)
private theorem row752 : Certified 752 := certify 752 289 349 (by decide +kernel)
private theorem row753 : Certified 753 := certify 753 261 316 (by decide +kernel)
private theorem row754 : Certified 754 := certify 754 251 292 (by decide +kernel)
private theorem row755 : Certified 755 := certify 755 252 318 (by decide +kernel)
private theorem row756 : Certified 756 := certify 756 263 317 (by decide +kernel)
private theorem row757 : Certified 757 := certify 757 236 294 (by decide +kernel)
private theorem row758 : Certified 758 := certify 758 264 336 (by decide +kernel)
private theorem row759 : Certified 759 := certify 759 260 311 (by decide +kernel)
private theorem row760 : Certified 760 := certify 760 237 294 (by decide +kernel)
private theorem row761 : Certified 761 := certify 761 245 287 (by decide +kernel)
private theorem row762 : Certified 762 := certify 762 245 295 (by decide +kernel)
private theorem row763 : Certified 763 := certify 763 273 319 (by decide +kernel)
private theorem row764 : Certified 764 := certify 764 274 323 (by decide +kernel)
private theorem row765 : Certified 765 := certify 765 267 339 (by decide +kernel)
private theorem row766 : Certified 766 := certify 766 284 350 (by decide +kernel)
private theorem row767 : Certified 767 := certify 767 286 347 (by decide +kernel)

private theorem group704 (i : Fin 64) : Certified (704+i.val) := by
  fin_cases i
  · exact row704
  · exact row705
  · exact row706
  · exact row707
  · exact row708
  · exact row709
  · exact row710
  · exact row711
  · exact row712
  · exact row713
  · exact row714
  · exact row715
  · exact row716
  · exact row717
  · exact row718
  · exact row719
  · exact row720
  · exact row721
  · exact row722
  · exact row723
  · exact row724
  · exact row725
  · exact row726
  · exact row727
  · exact row728
  · exact row729
  · exact row730
  · exact row731
  · exact row732
  · exact row733
  · exact row734
  · exact row735
  · exact row736
  · exact row737
  · exact row738
  · exact row739
  · exact row740
  · exact row741
  · exact row742
  · exact row743
  · exact row744
  · exact row745
  · exact row746
  · exact row747
  · exact row748
  · exact row749
  · exact row750
  · exact row751
  · exact row752
  · exact row753
  · exact row754
  · exact row755
  · exact row756
  · exact row757
  · exact row758
  · exact row759
  · exact row760
  · exact row761
  · exact row762
  · exact row763
  · exact row764
  · exact row765
  · exact row766
  · exact row767

theorem certificates (t : ℕ) (lo : 192≤t) (hi : t<768) : Certified t := by
  by_cases part192 : t<256
  · have h := group192 ⟨t-192,by omega⟩
    change Certified (192+(t-192)) at h
    rwa [Nat.add_sub_of_le (by omega : 192≤t)] at h
  by_cases part256 : t<320
  · have h := group256 ⟨t-256,by omega⟩
    change Certified (256+(t-256)) at h
    rwa [Nat.add_sub_of_le (by omega : 256≤t)] at h
  by_cases part320 : t<384
  · have h := group320 ⟨t-320,by omega⟩
    change Certified (320+(t-320)) at h
    rwa [Nat.add_sub_of_le (by omega : 320≤t)] at h
  by_cases part384 : t<448
  · have h := group384 ⟨t-384,by omega⟩
    change Certified (384+(t-384)) at h
    rwa [Nat.add_sub_of_le (by omega : 384≤t)] at h
  by_cases part448 : t<512
  · have h := group448 ⟨t-448,by omega⟩
    change Certified (448+(t-448)) at h
    rwa [Nat.add_sub_of_le (by omega : 448≤t)] at h
  by_cases part512 : t<576
  · have h := group512 ⟨t-512,by omega⟩
    change Certified (512+(t-512)) at h
    rwa [Nat.add_sub_of_le (by omega : 512≤t)] at h
  by_cases part576 : t<640
  · have h := group576 ⟨t-576,by omega⟩
    change Certified (576+(t-576)) at h
    rwa [Nat.add_sub_of_le (by omega : 576≤t)] at h
  by_cases part640 : t<704
  · have h := group640 ⟨t-640,by omega⟩
    change Certified (640+(t-640)) at h
    rwa [Nat.add_sub_of_le (by omega : 640≤t)] at h
  have h := group704 ⟨t-704,by omega⟩
  change Certified (704+(t-704)) at h
  rwa [Nat.add_sub_of_le (by omega : 704≤t)] at h

#print axioms certificates
end CollatzConjecture.PureConsecutiveUpper192
