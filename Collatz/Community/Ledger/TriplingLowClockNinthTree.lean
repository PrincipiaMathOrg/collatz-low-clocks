import Collatz.Community.Ledger.TriplingLowClockNinthData1
import Collatz.Community.Ledger.TriplingLowClockNinthData2
import Collatz.Community.Ledger.TriplingLowClockNinthData3
import Collatz.Community.Ledger.TriplingLowClockNinthData4
import Collatz.Community.Ledger.TriplingLowClockNinthData5
import Collatz.Community.Ledger.TriplingLowClockNinthData6

/-! This extends Sven's `TriplingLowClockRank` and `TriplingLowClockTree`
certificate. The accepted dictionaries, original interval cover, and tower-fork
argument supply the starting certificate. Nineteen replacement subtrees add
the exclusion `3520 mod 4608` to the 27 original residue classes. -/
namespace CollatzConjecture.TriplingLowClockNinthTree
open TriplingLowClockListRank (NCover nSafe)
open TriplingLowClockNinthRank (banned)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def c12 : NCover := .three c13 c14 c15
theorem h12 : nSafe banned 38 38 c12 27 864=true := three h13 h14 h15

def c17 : NCover := .three c18 c19 c20
theorem h17 : nSafe banned 38 38 c17 603 864=true := three h18 h19 h20

def c11 : NCover := .three c12 c16 c17
theorem h11 : nSafe banned 38 38 c11 27 288=true := three h12 h16 h17

def c10 : NCover := .two c11 c21
theorem h10 : nSafe banned 38 38 c10 27 144=true := two h11 h21

def c25 : NCover := .three c26 c27 c28
theorem h25 : nSafe banned 38 38 c25 219 864=true := three h26 h27 h28

def c24 : NCover := .two c25 c29
theorem h24 : nSafe banned 38 38 c24 219 432=true := two h25 h29

def c22 : NCover := .three c23 c24 c30
theorem h22 : nSafe banned 38 38 c22 75 144=true := three h23 h24 h30

def c39 : NCover := .two c40 c41
theorem h39 : nSafe banned 38 38 c39 1563 10368=true := two h40 h41

def c38 : NCover := .two c39 c42
theorem h38 : nSafe banned 38 38 c38 1563 5184=true := two h39 h42

def c37 : NCover := .two c38 c43
theorem h37 : nSafe banned 38 38 c37 1563 2592=true := two h38 h43

def c35 : NCover := .three c36 c37 c44
theorem h35 : nSafe banned 38 38 c35 699 864=true := three h36 h37 h44

def c33 : NCover := .two c34 c35
theorem h33 : nSafe banned 38 38 c33 267 432=true := two h34 h35

def c31 : NCover := .three c32 c33 c45
theorem h31 : nSafe banned 38 38 c31 123 144=true := three h32 h33 h45

def c9 : NCover := .three c10 c22 c31
theorem h9 : nSafe banned 38 38 c9 27 48=true := three h10 h22 h31

def c48 : NCover := .two c49 c50
theorem h48 : nSafe banned 38 38 c48 43 432=true := two h49 h50

def c51 : NCover := .three c52 c53 c54
theorem h51 : nSafe banned 38 38 c51 187 432=true := three h52 h53 h54

def c47 : NCover := .three c48 c51 c55
theorem h47 : nSafe banned 38 38 c47 43 144=true := three h48 h51 h55

def c46 : NCover := .three c47 c56 c57
theorem h46 : nSafe banned 38 38 c46 43 48=true := three h47 h56 h57

def c7 : NCover := .three c8 c9 c46
theorem h7 : nSafe banned 38 38 c7 11 16=true := three h8 h9 h46

def c5 : NCover := .two c6 c7
theorem h5 : nSafe banned 38 38 c5 3 8=true := two h6 h7

def c65 : NCover := .three c66 c67 c68
theorem h65 : nSafe banned 38 38 c65 295 864=true := three h66 h67 h68

def c64 : NCover := .two c65 c69
theorem h64 : nSafe banned 38 38 c64 295 432=true := two h65 h69

def c61 : NCover := .three c62 c63 c64
theorem h61 : nSafe banned 38 38 c61 7 144=true := three h62 h63 h64

def c60 : NCover := .three c61 c70 c71
theorem h60 : nSafe banned 38 38 c60 7 48=true := three h61 h70 h71

def c77 : NCover := .three c78 c79 c80
theorem h77 : nSafe banned 38 38 c77 135 288=true := three h78 h79 h80

def c76 : NCover := .two c77 c81
theorem h76 : nSafe banned 38 38 c76 135 144=true := two h77 h81

def c73 : NCover := .three c74 c75 c76
theorem h73 : nSafe banned 38 38 c73 39 48=true := three h74 h75 h76

def c59 : NCover := .three c60 c72 c73
theorem h59 : nSafe banned 38 38 c59 7 16=true := three h60 h72 h73

def c86 : NCover := .three c87 c88 c89
theorem h86 : nSafe banned 38 38 c86 15 864=true := three h87 h88 h89

def c91 : NCover := .three c92 c93 c94
theorem h91 : nSafe banned 38 38 c91 303 1728=true := three h92 h93 h94

def c90 : NCover := .two c91 c95
theorem h90 : nSafe banned 38 38 c90 303 864=true := two h91 h95

def c85 : NCover := .three c86 c90 c96
theorem h85 : nSafe banned 38 38 c85 15 288=true := three h86 h90 h96

def c100 : NCover := .three c101 c102 c103
theorem h100 : nSafe banned 38 38 c100 1023 1728=true := three h101 h102 h103

def c98 : NCover := .two c99 c100
theorem h98 : nSafe banned 38 38 c98 159 864=true := two h99 h100

def c127 : NCover := .two c128 c129
theorem h127 : nSafe banned 38 38 c127 4194303 339738624=true := two h128 h129

def c126 : NCover := .two c127 c130
theorem h126 : nSafe banned 38 38 c126 4194303 169869312=true := two h127 h130

def c125 : NCover := .two c126 c131
theorem h125 : nSafe banned 38 38 c125 4194303 84934656=true := two h126 h131

def c124 : NCover := .two c125 c132
theorem h124 : nSafe banned 38 38 c124 4194303 42467328=true := two h125 h132

def c123 : NCover := .two c124 c133
theorem h123 : nSafe banned 38 38 c123 4194303 21233664=true := two h124 h133

def c122 : NCover := .two c123 c134
theorem h122 : nSafe banned 38 38 c122 4194303 10616832=true := two h123 h134

def c121 : NCover := .two c122 c135
theorem h121 : nSafe banned 38 38 c121 4194303 5308416=true := two h122 h135

def c119 : NCover := .two c120 c121
theorem h119 : nSafe banned 38 38 c119 1540095 2654208=true := two h120 h121

def c117 : NCover := .two c118 c119
theorem h117 : nSafe banned 38 38 c117 212991 1327104=true := two h118 h119

def c116 : NCover := .two c117 c136
theorem h116 : nSafe banned 38 38 c116 212991 663552=true := two h117 h136

def c115 : NCover := .two c116 c137
theorem h115 : nSafe banned 38 38 c115 212991 331776=true := two h116 h137

def c113 : NCover := .two c114 c115
theorem h113 : nSafe banned 38 38 c113 47103 165888=true := two h114 h115

def c112 : NCover := .two c113 c138
theorem h112 : nSafe banned 38 38 c112 47103 82944=true := two h113 h138

def c110 : NCover := .two c111 c112
theorem h110 : nSafe banned 38 38 c110 5631 41472=true := two h111 h112

def c109 : NCover := .two c110 c139
theorem h109 : nSafe banned 38 38 c109 5631 20736=true := two h110 h139

def c108 : NCover := .two c109 c140
theorem h108 : nSafe banned 38 38 c108 5631 10368=true := two h109 h140

def c106 : NCover := .two c107 c108
theorem h106 : nSafe banned 38 38 c106 447 5184=true := two h107 h108

def c105 : NCover := .two c106 c141
theorem h105 : nSafe banned 38 38 c105 447 2592=true := two h106 h141

def c142 : NCover := .two c143 c144
theorem h142 : nSafe banned 38 38 c142 1311 2592=true := two h143 h144

def c104 : NCover := .three c105 c142 c145
theorem h104 : nSafe banned 38 38 c104 447 864=true := three h105 h142 h145

def c185 : NCover := .two c186 c187
theorem h185 : nSafe banned 38 38 c185 75161927679 86973087744=true := two h186 h187

def c183 : NCover := .two c184 c185
theorem h183 : nSafe banned 38 38 c183 31675383807 43486543872=true := two h184 h185

def c181 : NCover := .two c182 c183
theorem h181 : nSafe banned 38 38 c181 9932111871 21743271936=true := two h182 h183

def c180 : NCover := .two c181 c188
theorem h180 : nSafe banned 38 38 c180 9932111871 10871635968=true := two h181 h188

def c178 : NCover := .two c179 c180
theorem h178 : nSafe banned 38 38 c178 4496293887 5435817984=true := two h179 h180

def c176 : NCover := .two c177 c178
theorem h176 : nSafe banned 38 38 c176 1778384895 2717908992=true := two h177 h178

def c174 : NCover := .two c175 c176
theorem h174 : nSafe banned 38 38 c174 419430399 1358954496=true := two h175 h176

def c173 : NCover := .two c174 c189
theorem h173 : nSafe banned 38 38 c173 419430399 679477248=true := two h174 h189

def c171 : NCover := .two c172 c173
theorem h171 : nSafe banned 38 38 c171 79691775 339738624=true := two h172 h173

def c170 : NCover := .two c171 c190
theorem h170 : nSafe banned 38 38 c170 79691775 169869312=true := two h171 h190

def c169 : NCover := .two c170 c191
theorem h169 : nSafe banned 38 38 c169 79691775 84934656=true := two h170 h191

def c167 : NCover := .two c168 c169
theorem h167 : nSafe banned 38 38 c167 37224447 42467328=true := two h168 h169

def c165 : NCover := .two c166 c167
theorem h165 : nSafe banned 38 38 c165 15990783 21233664=true := two h166 h167

def c163 : NCover := .two c164 c165
theorem h163 : nSafe banned 38 38 c163 5373951 10616832=true := two h164 h165

def c161 : NCover := .two c162 c163
theorem h161 : nSafe banned 38 38 c161 65535 5308416=true := two h162 h163

def c160 : NCover := .two c161 c192
theorem h160 : nSafe banned 38 38 c160 65535 2654208=true := two h161 h192

def c159 : NCover := .two c160 c193
theorem h159 : nSafe banned 38 38 c159 65535 1327104=true := two h160 h193

def c158 : NCover := .two c159 c194
theorem h158 : nSafe banned 38 38 c158 65535 663552=true := two h159 h194

def c157 : NCover := .two c158 c195
theorem h157 : nSafe banned 38 38 c157 65535 331776=true := two h158 h195

def c156 : NCover := .two c157 c196
theorem h156 : nSafe banned 38 38 c156 65535 165888=true := two h157 h196

def c155 : NCover := .two c156 c197
theorem h155 : nSafe banned 38 38 c155 65535 82944=true := two h156 h197

def c153 : NCover := .two c154 c155
theorem h153 : nSafe banned 38 38 c153 24063 41472=true := two h154 h155

def c151 : NCover := .two c152 c153
theorem h151 : nSafe banned 38 38 c151 3327 20736=true := two h152 h153

def c150 : NCover := .two c151 c198
theorem h150 : nSafe banned 38 38 c150 3327 10368=true := two h151 h198

def c149 : NCover := .two c150 c199
theorem h149 : nSafe banned 38 38 c149 3327 5184=true := two h150 h199

def c147 : NCover := .two c148 c149
theorem h147 : nSafe banned 38 38 c147 735 2592=true := two h148 h149

def c201 : NCover := .two c202 c203
theorem h201 : nSafe banned 38 38 c201 2463 2592=true := two h202 h203

def c146 : NCover := .three c147 c200 c201
theorem h146 : nSafe banned 38 38 c146 735 864=true := three h147 h200 h201

def c97 : NCover := .three c98 c104 c146
theorem h97 : nSafe banned 38 38 c97 159 288=true := three h98 h104 h146

def c84 : NCover := .two c85 c97
theorem h84 : nSafe banned 38 38 c84 15 144=true := two h85 h97

def c206 : NCover := .two c207 c208
theorem h206 : nSafe banned 38 38 c206 63 1296=true := two h207 h208

def c209 : NCover := .two c210 c211
theorem h209 : nSafe banned 38 38 c209 495 1296=true := two h210 h211

def c213 : NCover := .two c214 c215
theorem h213 : nSafe banned 38 38 c213 927 2592=true := two h214 h215

def c212 : NCover := .two c213 c216
theorem h212 : nSafe banned 38 38 c212 927 1296=true := two h213 h216

def c205 : NCover := .three c206 c209 c212
theorem h205 : nSafe banned 38 38 c205 63 432=true := three h206 h209 h212

def c221 : NCover := .two c222 c223
theorem h221 : nSafe banned 38 38 c221 639 5184=true := two h222 h223

def c220 : NCover := .three c221 c224 c225
theorem h220 : nSafe banned 38 38 c220 639 1728=true := three h221 h224 h225

def c226 : NCover := .three c227 c228 c229
theorem h226 : nSafe banned 38 38 c226 1503 1728=true := three h227 h228 h229

def c219 : NCover := .two c220 c226
theorem h219 : nSafe banned 38 38 c219 639 864=true := two h220 h226

def c217 : NCover := .two c218 c219
theorem h217 : nSafe banned 38 38 c217 207 432=true := two h218 h219

def c232 : NCover := .two c233 c234
theorem h232 : nSafe banned 38 38 c232 351 2592=true := two h233 h234

def c238 : NCover := .two c239 c240
theorem h238 : nSafe banned 38 38 c238 1215 20736=true := two h239 h240

def c237 : NCover := .two c238 c241
theorem h237 : nSafe banned 38 38 c237 1215 10368=true := two h238 h241

def c243 : NCover := .two c244 c245
theorem h243 : nSafe banned 38 38 c243 6399 20736=true := two h244 h245

def c242 : NCover := .two c243 c246
theorem h242 : nSafe banned 38 38 c242 6399 10368=true := two h243 h246

def c236 : NCover := .two c237 c242
theorem h236 : nSafe banned 38 38 c236 1215 5184=true := two h237 h242

def c251 : NCover := .two c252 c253
theorem h251 : nSafe banned 38 38 c251 19359 20736=true := two h252 h253

def c249 : NCover := .two c250 c251
theorem h249 : nSafe banned 38 38 c249 8991 10368=true := two h250 h251

def c247 : NCover := .two c248 c249
theorem h247 : nSafe banned 38 38 c247 3807 5184=true := two h248 h249

def c235 : NCover := .two c236 c247
theorem h235 : nSafe banned 38 38 c235 1215 2592=true := two h236 h247

def c254 : NCover := .two c255 c256
theorem h254 : nSafe banned 38 38 c254 2079 2592=true := two h255 h256

def c231 : NCover := .three c232 c235 c254
theorem h231 : nSafe banned 38 38 c231 351 864=true := three h232 h235 h254

def c257 : NCover := .three c258 c259 c260
theorem h257 : nSafe banned 38 38 c257 783 864=true := three h258 h259 h260

def c230 : NCover := .two c231 c257
theorem h230 : nSafe banned 38 38 c230 351 432=true := two h231 h257

def c204 : NCover := .three c205 c217 c230
theorem h204 : nSafe banned 38 38 c204 63 144=true := three h205 h217 h230

def c262 : NCover := .three c263 c264 c265
theorem h262 : nSafe banned 38 38 c262 111 288=true := three h263 h264 h265

def c267 : NCover := .three c268 c269 c270
theorem h267 : nSafe banned 38 38 c267 255 864=true := three h268 h269 h270

def c271 : NCover := .three c272 c273 c274
theorem h271 : nSafe banned 38 38 c271 543 864=true := three h272 h273 h274

def c275 : NCover := .three c276 c277 c278
theorem h275 : nSafe banned 38 38 c275 831 864=true := three h276 h277 h278

def c266 : NCover := .three c267 c271 c275
theorem h266 : nSafe banned 38 38 c266 255 288=true := three h267 h271 h275

def c261 : NCover := .two c262 c266
theorem h261 : nSafe banned 38 38 c261 111 144=true := two h262 h266

def c83 : NCover := .three c84 c204 c261
theorem h83 : nSafe banned 38 38 c83 15 48=true := three h84 h204 h261

def c290 : NCover := .three c291 c292 c293
theorem h290 : nSafe banned 38 38 c290 13039 41472=true := three h291 h292 h293

def c289 : NCover := .two c290 c294
theorem h289 : nSafe banned 38 38 c289 13039 20736=true := two h290 h294

def c287 : NCover := .two c288 c289
theorem h287 : nSafe banned 38 38 c287 2671 10368=true := two h288 h289

def c286 : NCover := .two c287 c295
theorem h286 : nSafe banned 38 38 c286 2671 5184=true := two h287 h295

def c284 : NCover := .two c285 c286
theorem h284 : nSafe banned 38 38 c284 79 2592=true := two h285 h286

def c300 : NCover := .two c301 c302
theorem h300 : nSafe banned 38 38 c300 6559 20736=true := two h301 h302

def c299 : NCover := .two c300 c303
theorem h299 : nSafe banned 38 38 c299 6559 10368=true := two h300 h303

def c297 : NCover := .two c298 c299
theorem h297 : nSafe banned 38 38 c297 1375 5184=true := two h298 h299

def c307 : NCover := .two c308 c309
theorem h307 : nSafe banned 38 38 c307 9151 20736=true := two h308 h309

def c306 : NCover := .two c307 c310
theorem h306 : nSafe banned 38 38 c306 9151 10368=true := two h307 h310

def c304 : NCover := .two c305 c306
theorem h304 : nSafe banned 38 38 c304 3967 5184=true := two h305 h306

def c296 : NCover := .two c297 c304
theorem h296 : nSafe banned 38 38 c296 1375 2592=true := two h297 h304

def c283 : NCover := .two c284 c296
theorem h283 : nSafe banned 38 38 c283 79 1296=true := two h284 h296

def c315 : NCover := .two c316 c317
theorem h315 : nSafe banned 38 38 c315 2239 5184=true := two h316 h317

def c314 : NCover := .two c315 c318
theorem h314 : nSafe banned 38 38 c314 2239 2592=true := two h315 h318

def c312 : NCover := .two c313 c314
theorem h312 : nSafe banned 38 38 c312 943 1296=true := two h313 h314

def c282 : NCover := .three c283 c311 c312
theorem h282 : nSafe banned 38 38 c282 79 432=true := three h283 h311 h312

def c321 : NCover := .two c322 c323
theorem h321 : nSafe banned 38 38 c321 223 2592=true := two h322 h323

def c320 : NCover := .two c321 c324
theorem h320 : nSafe banned 38 38 c320 223 1296=true := two h321 h324

def c327 : NCover := .two c328 c329
theorem h327 : nSafe banned 38 38 c327 1951 2592=true := two h328 h329

def c325 : NCover := .two c326 c327
theorem h325 : nSafe banned 38 38 c325 655 1296=true := two h326 h327

def c335 : NCover := .two c336 c337
theorem h335 : nSafe banned 38 38 c335 11455 20736=true := two h336 h337

def c333 : NCover := .two c334 c335
theorem h333 : nSafe banned 38 38 c333 1087 10368=true := two h334 h335

def c332 : NCover := .two c333 c338
theorem h332 : nSafe banned 38 38 c332 1087 5184=true := two h333 h338

def c341 : NCover := .two c342 c343
theorem h341 : nSafe banned 38 38 c341 8863 10368=true := two h342 h343

def c339 : NCover := .two c340 c341
theorem h339 : nSafe banned 38 38 c339 3679 5184=true := two h340 h341

def c331 : NCover := .two c332 c339
theorem h331 : nSafe banned 38 38 c331 1087 2592=true := two h332 h339

def c330 : NCover := .two c331 c344
theorem h330 : nSafe banned 38 38 c330 1087 1296=true := two h331 h344

def c319 : NCover := .three c320 c325 c330
theorem h319 : nSafe banned 38 38 c319 223 432=true := three h320 h325 h330

def c349 : NCover := .two c350 c351
theorem h349 : nSafe banned 38 38 c349 1663 5184=true := two h350 h351

def c353 : NCover := .three c354 c355 c356
theorem h353 : nSafe banned 38 38 c353 4255 10368=true := three h354 h355 h356

def c352 : NCover := .two c353 c357
theorem h352 : nSafe banned 38 38 c352 4255 5184=true := two h353 h357

def c348 : NCover := .two c349 c352
theorem h348 : nSafe banned 38 38 c348 1663 2592=true := two h349 h352

def c346 : NCover := .two c347 c348
theorem h346 : nSafe banned 38 38 c346 367 1296=true := two h347 h348

def c366 : NCover := .three c367 c368 c369
theorem h366 : nSafe banned 38 38 c366 13759 124416=true := three h367 h368 h369

def c365 : NCover := .three c366 c370 c371
theorem h365 : nSafe banned 38 38 c365 13759 41472=true := three h366 h370 h371

def c364 : NCover := .two c365 c372
theorem h364 : nSafe banned 38 38 c364 13759 20736=true := two h365 h372

def c362 : NCover := .two c363 c364
theorem h362 : nSafe banned 38 38 c362 3391 10368=true := two h363 h364

def c361 : NCover := .two c362 c373
theorem h361 : nSafe banned 38 38 c361 3391 5184=true := two h362 h373

def c359 : NCover := .two c360 c361
theorem h359 : nSafe banned 38 38 c359 799 2592=true := two h360 h361

def c379 : NCover := .three c380 c381 c382
theorem h379 : nSafe banned 38 38 c379 17647 20736=true := three h380 h381 h382

def c377 : NCover := .two c378 c379
theorem h377 : nSafe banned 38 38 c377 7279 10368=true := two h378 h379

def c375 : NCover := .two c376 c377
theorem h375 : nSafe banned 38 38 c375 2095 5184=true := two h376 h377

def c374 : NCover := .two c375 c383
theorem h374 : nSafe banned 38 38 c374 2095 2592=true := two h375 h383

def c358 : NCover := .two c359 c374
theorem h358 : nSafe banned 38 38 c358 799 1296=true := two h359 h374

def c388 : NCover := .three c389 c390 c391
theorem h388 : nSafe banned 38 38 c388 3823 10368=true := three h389 h390 h391

def c387 : NCover := .two c388 c392
theorem h387 : nSafe banned 38 38 c387 3823 5184=true := two h388 h392

def c385 : NCover := .two c386 c387
theorem h385 : nSafe banned 38 38 c385 1231 2592=true := two h386 h387

def c398 : NCover := .three c399 c400 c401
theorem h398 : nSafe banned 38 38 c398 18079 31104=true := three h399 h400 h401

def c396 : NCover := .three c397 c398 c402
theorem h396 : nSafe banned 38 38 c396 7711 10368=true := three h397 h398 h402

def c394 : NCover := .two c395 c396
theorem h394 : nSafe banned 38 38 c394 2527 5184=true := two h395 h396

def c427 : NCover := .two c428 c429
theorem h427 : nSafe banned 38 38 c427 85722559 509607936=true := two h428 h429

def c426 : NCover := .two c427 c430
theorem h426 : nSafe banned 38 38 c426 85722559 254803968=true := two h427 h430

def c425 : NCover := .two c426 c431
theorem h425 : nSafe banned 38 38 c425 85722559 127401984=true := two h426 h431

def c423 : NCover := .two c424 c425
theorem h423 : nSafe banned 38 38 c423 22021567 63700992=true := two h424 h425

def c422 : NCover := .two c423 c432
theorem h422 : nSafe banned 38 38 c422 22021567 31850496=true := two h423 h432

def c420 : NCover := .two c421 c422
theorem h420 : nSafe banned 38 38 c420 6096319 15925248=true := two h421 h422

def c433 : NCover := .two c434 c435
theorem h433 : nSafe banned 38 38 c433 14058943 15925248=true := two h434 h435

def c419 : NCover := .two c420 c433
theorem h419 : nSafe banned 38 38 c419 6096319 7962624=true := two h420 h433

def c417 : NCover := .two c418 c419
theorem h417 : nSafe banned 38 38 c417 2115007 3981312=true := two h418 h419

def c415 : NCover := .two c416 c417
theorem h415 : nSafe banned 38 38 c415 124351 1990656=true := two h416 h417

def c414 : NCover := .two c415 c436
theorem h414 : nSafe banned 38 38 c414 124351 995328=true := two h415 h436

def c413 : NCover := .two c414 c437
theorem h413 : nSafe banned 38 38 c413 124351 497664=true := two h414 h437

def c412 : NCover := .three c413 c438 c439
theorem h412 : nSafe banned 38 38 c412 124351 165888=true := three h413 h438 h439

def c410 : NCover := .two c411 c412
theorem h410 : nSafe banned 38 38 c410 41407 82944=true := two h411 h412

def c441 : NCover := .three c442 c443 c444
theorem h441 : nSafe banned 38 38 c441 82879 165888=true := three h442 h443 h444

def c440 : NCover := .two c441 c445
theorem h440 : nSafe banned 38 38 c440 82879 82944=true := two h441 h445

def c409 : NCover := .two c410 c440
theorem h409 : nSafe banned 38 38 c409 41407 41472=true := two h410 h440

def c407 : NCover := .two c408 c409
theorem h407 : nSafe banned 38 38 c407 20671 20736=true := two h408 h409

def c405 : NCover := .two c406 c407
theorem h405 : nSafe banned 38 38 c405 10303 10368=true := two h406 h407

def c403 : NCover := .two c404 c405
theorem h403 : nSafe banned 38 38 c403 5119 5184=true := two h404 h405

def c393 : NCover := .two c394 c403
theorem h393 : nSafe banned 38 38 c393 2527 2592=true := two h394 h403

def c384 : NCover := .two c385 c393
theorem h384 : nSafe banned 38 38 c384 1231 1296=true := two h385 h393

def c345 : NCover := .three c346 c358 c384
theorem h345 : nSafe banned 38 38 c345 367 432=true := three h346 h358 h384

def c281 : NCover := .three c282 c319 c345
theorem h281 : nSafe banned 38 38 c281 79 144=true := three h282 h319 h345

def c448 : NCover := .three c449 c450 c451
theorem h448 : nSafe banned 38 38 c448 127 864=true := three h449 h450 h451

def c447 : NCover := .two c448 c452
theorem h447 : nSafe banned 38 38 c447 127 432=true := two h448 h452

def c455 : NCover := .three c456 c457 c458
theorem h455 : nSafe banned 38 38 c455 703 864=true := three h456 h457 h458

def c453 : NCover := .two c454 c455
theorem h453 : nSafe banned 38 38 c453 271 432=true := two h454 h455

def c446 : NCover := .three c447 c453 c459
theorem h446 : nSafe banned 38 38 c446 127 144=true := three h447 h453 h459

def c279 : NCover := .three c280 c281 c446
theorem h279 : nSafe banned 38 38 c279 31 48=true := three h280 h281 h446

def c82 : NCover := .three c83 c279 c460
theorem h82 : nSafe banned 38 38 c82 15 16=true := three h83 h279 h460

def c58 : NCover := .two c59 c82
theorem h58 : nSafe banned 38 38 c58 7 8=true := two h59 h82

def c4 : NCover := .two c5 c58
theorem h4 : nSafe banned 38 38 c4 3 4=true := two h5 h58

def c3 : NCover := .two c4 c461
theorem h3 : nSafe banned 38 38 c3 3 2=true := two h4 h461

def c1 : NCover := .two c2 c3
theorem h1 : nSafe banned 38 38 c1 2 1=true := two h2 h3

/-- Every original or replacement leaf respects the entire 28-class price rule. -/
theorem certificate : nSafe banned 38 38 c1 2 1=true := h1

theorem interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n, P n↔P (shortcutStep n))
    (price : TriplingLowClockNinthRank.Prices V) {B n : ℕ}
    (below : TriplingAgreementBelowWith V P B) (pos : 0<n) (fee : 38*n<V B) : P n↔P 1 :=
  TriplingLowClockListRank.interval_of certificate hp price below pos fee

open TriplingLowClockNinthRank (Free rank)

/-- This one rank charges the entire ninth-exponent depth-six clock-two profile. -/
theorem ninth {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {B : ℕ}
    (mark : B%4608=3520) (pos : 0<B) (below : TriplingAgreementBelowWith rank P B) :
    P B↔P (9*B-1) :=
  TriplingLowClockRank.charged hp pos (TriplingLowClockNinthRank.marked_price mark).ge
    (fun _ pn fee => interval hp (TriplingLowClockListRank.prices banned) below pn fee)

theorem agreement {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (callback : ∀ b,0<b → b%9=1 → Free b → TriplingAgreementBelowWith rank P b → (P b↔P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b↔P (9*b-1) :=
  TriplingLowClockListRank.agreement_of certificate hp callback pos adm

/-- The sole remaining mathematical premise is comparison at the free admitted
parents under induction at this rank. -/
theorem collatz
    (callback : ∀ b,0<b → b%9=1 → Free b →
      TriplingAgreementBelowWith rank ReachesOne b → (ReachesOne b↔ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  TriplingLowClockListRank.collatz_of certificate callback n pos

#print axioms certificate
#print axioms interval
#print axioms ninth
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingLowClockNinthTree
