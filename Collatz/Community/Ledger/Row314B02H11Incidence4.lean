import Collatz.Community.Ledger.Row314RegisteredPathCover
import Collatz.Community.Ledger.Row314B02Height11FiveOffers
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F30
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Common34F37
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F43
import Collatz.Community.Ledger.Row314Common34F47
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet002
import Collatz.Community.Ledger.Row314Exact30ComplementWallet018
import Collatz.Community.Ledger.Row314Exact30ComplementWallet029
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Exact30ComplementWallet078
import Collatz.Community.Ledger.Row314Exact30ComplementWallet091
import Collatz.Community.Ledger.Row314Exact30ComplementWallet126
import Collatz.Community.Ledger.Row314Exact30ComplementWallet140
import Collatz.Community.Ledger.Row314Exact30ComplementWallet172
import Collatz.Community.Ledger.Row314Exact30ComplementWallet180
import Collatz.Community.Ledger.Row314Exact30ComplementWallet200
import Collatz.Community.Ledger.Row314Exact30ComplementWallet214
import Collatz.Community.Ledger.Row314Exact30PositiveWallet000
import Collatz.Community.Ledger.Row314Exact62Wallet17
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314B02H11Incidence4
open Row314B02OddPaths
open Row314RegisteredPathCover (Loan Leaf Required terminal ends cover)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 4096
private inductive Slot where
  | w0 | w3 | w4 | w6 | w9 | w10 | w14 | w18 | w20 | w21 | w22 | w23 | w25 | w27 | w32 | w34 | w35 | w37 | w39 | w48 | w51 | w54 | w57 | w60 | w61 | w71 | w73 | w82 | w83 | w86 | w87 | w91 | w92 | w98 | w107 | w108 | w110 | w111 | w120 | w129 | w140 | w149 | w150 | w152 | w170 | w174 | w186 | w195 | w206 | w219 | w222 | w225 | w228 | w246 | w252 | w260 | w296 | w302 | w304 | w309 | w321 | w328 | w337 | w342 | w354 | w371 | w374 | w375 | w398 | w410 | w427 | w458 | w463 | w487 | w497 | w499 | w500 | w502 | w518 | w554 | w555 | w582 | w585 | w628 | w668 | w682 | w713 | w722 | w787 | w867 | w909 | w979 | w997 | w1024 | w1236 | w1283 | w1292 | w1325 | w1344 | w1349 | w1365 | w1490 | w1571 | w1672 | w1713 | w1717 | w1873 | w2020 | w2133 | w2241 | w2271 | w2297 | w2604 | w2656 | w2721 | w2943 | w3016 | w3117 | w3187 | w3266 | w3426 | w3552 | w3703 | w3794 | w4004 | w4319 | w4513 | w4543 | w4615 | w4711 | w5089 | w5243 | w5894 | w6605 | w7036 | w7168 | w7686 | w7703 | w9613 | w10237 | w10390 | w10756 | w11018 | w11174 | w11175 | w11176 | w11177 | w11178
private def book : Slot → Line
  | .w0 => (269733682,301989888)
  | .w3 => (6246272818,14495514624)
  | .w4 => (122253161266,154618822656)
  | .w6 => (498520882,38654705664)
  | .w9 => (372019762,1207959552)
  | .w10 => (290319321394,309237645312)
  | .w14 => (1627863346,2415919104)
  | .w18 => (2600556850,38654705664)
  | .w20 => (454445362,603979776)
  | .w21 => (100590856498,309237645312)
  | .w22 => (161613874,301989888)
  | .w23 => (1843185970,9663676416)
  | .w25 => (28010759986,38654705664)
  | .w27 => (1414434610,14495514624)
  | .w32 => (37674436402,38654705664)
  | .w34 => (3999368242,4831838208)
  | .w35 => (22383350578,38654705664)
  | .w37 => (16391605042,38654705664)
  | .w39 => (63657547570,154618822656)
  | .w48 => (975999538,1207959552)
  | .w51 => (21108399922,77309411328)
  | .w54 => (825412402,1207959552)
  | .w57 => (412706098,603979776)
  | .w60 => (1460530,603979776)
  | .w61 => (11078111026,14495514624)
  | .w71 => (33142546738,38654705664)
  | .w73 => (81030578482,154618822656)
  | .w82 => (70029874,1207959552)
  | .w83 => (363824434,603979776)
  | .w86 => (674009650,1207959552)
  | .w87 => (578518066,1207959552)
  | .w91 => (152455474,603979776)
  | .w92 => (1493970994,4831838208)
  | .w98 => (2949771826,4831838208)
  | .w107 => (5431025458,14495514624)
  | .w108 => (18347083570,38654705664)
  | .w110 => (11984080690,28991029248)
  | .w111 => (143387140402,154618822656)
  | .w120 => (11934093106,38654705664)
  | .w129 => (19517672242,77309411328)
  | .w140 => (28799456050,57982058496)
  | .w149 => (96301573426,154618822656)
  | .w150 => (214237057330,309237645312)
  | .w152 => (179519390002,463856467968)
  | .w170 => (9824523058,28991029248)
  | .w174 => (152455474,339738624)
  | .w186 => (797778226,3057647616)
  | .w195 => (27844853554,38654705664)
  | .w206 => (5640606514,7247757312)
  | .w219 => (5042746162,19327352832)
  | .w222 => (414337330,8153726976)
  | .w225 => (28965468466,77309411328)
  | .w228 => (50960129842,309237645312)
  | .w246 => (16048424242,19327352832)
  | .w252 => (47992418866,57982058496)
  | .w260 => (808768306,7247757312)
  | .w296 => (249260338,19327352832)
  | .w302 => (13894730290,38654705664)
  | .w304 => (11032602418,19327352832)
  | .w309 => (12836611378,77309411328)
  | .w321 => (294156082,603979776)
  | .w328 => (110936277298,154618822656)
  | .w337 => (729231922,2415919104)
  | .w342 => (4179501874,38654705664)
  | .w354 => (895361842,1207959552)
  | .w371 => (4845318706,8153726976)
  | .w374 => (6033134386,6115295232)
  | .w375 => (1840362476338,2473901162496)
  | .w398 => (654015538,2415919104)
  | .w410 => (5255340850,38654705664)
  | .w427 => (631542322,1207959552)
  | .w458 => (37025155378,77309411328)
  | .w463 => (47681708338,48922361856)
  | .w487 => (267076974898,618475290624)
  | .w497 => (31129325362,19327352832)
  | .w499 => (5704726834,9663676416)
  | .w500 => (35092661554,38654705664)
  | .w502 => (64611458866,77309411328)
  | .w518 => (21647757106,28991029248)
  | .w554 => (22964711986,24461180928)
  | .w555 => (401573170,1207959552)
  | .w582 => (107067702322,154618822656)
  | .w585 => (437068594,1019215872)
  | .w628 => (297017026354,618475290624)
  | .w668 => (1016603460658,2087354105856)
  | .w682 => (93473074,38654705664)
  | .w713 => (3224687410,7247757312)
  | .w722 => (32997606706,38654705664)
  | .w787 => (119679593266,309237645312)
  | .w867 => (637502770,9663676416)
  | .w909 => (28743899698,77309411328)
  | .w979 => (11669414194,27518828544)
  | .w997 => (3029483314,38654705664)
  | .w1024 => (9757149490,38654705664)
  | .w1236 => (72793043506,73383542784)
  | .w1283 => (6222652210,38654705664)
  | .w1292 => (6233596210,27518828544)
  | .w1325 => (633916712242,927712935936)
  | .w1344 => (2521372978,9663676416)
  | .w1349 => (110486753074,173946175488)
  | .w1365 => (1596202472242,1855425871872)
  | .w1490 => (63453975346,77309411328)
  | .w1571 => (835683634,4831838208)
  | .w1672 => (1412819112754,1855425871872)
  | .w1713 => (7563227698,24461180928)
  | .w1717 => (30095672626,38654705664)
  | .w1873 => (210370876210,463856467968)
  | .w2020 => (217548082,4831838208)
  | .w2133 => (2701884466,9663676416)
  | .w2241 => (431550157618,463856467968)
  | .w2271 => (34830791218,73383542784)
  | .w2297 => (14915418418,154618822656)
  | .w2604 => (687233470258,3710851743744)
  | .w2656 => (226085446450,309237645312)
  | .w2721 => (43461082162,77309411328)
  | .w2943 => (12485185670962,14843406974976)
  | .w3016 => (43265106226,82556485632)
  | .w3117 => (769083208498,309237645312)
  | .w3187 => (3185142828850,14843406974976)
  | .w3266 => (348436878130,463856467968)
  | .w3426 => (36168500530,38654705664)
  | .w3552 => (37104177970,231928233984)
  | .w3703 => (102956847922,57982058496)
  | .w3794 => (414310938418,463856467968)
  | .w4004 => (548873229106,1855425871872)
  | .w4319 => (901743922,9663676416)
  | .w4513 => (1845440188210,1855425871872)
  | .w4543 => (184238198578,1236950581248)
  | .w4615 => (1791118070578,1855425871872)
  | .w4711 => (241244766514,495338913792)
  | .w5089 => (136739100466,260919263232)
  | .w5243 => (30384902962,57982058496)
  | .w5894 => (10609191730,32614907904)
  | .w6605 => (224929011520306,237494511599616)
  | .w7036 => (747792946,309237645312)
  | .w7168 => (107118528562,154618822656)
  | .w7686 => (239924378674,309237645312)
  | .w7703 => (144906105394,73383542784)
  | .w9613 => (5517154243378,7421703487488)
  | .w10237 => (1197772798258,440301256704)
  | .w10390 => (58328496377650,59373627899904)
  | .w10756 => (8508521935666,3131031158784)
  | .w11018 => (229122159989554,237494511599616)
  | .w11174 => (4555300898098,4947802324992)
  | .w11175 => (71522562610,73383542784)
  | .w11176 => (2572626023218,2783138807808)
  | .w11177 => (15163602421042,21134460321792)
  | .w11178 => (561614904370,782757789696)
private theorem provides : ∀ s, Stock (book s)
  | .w0 => CollatzConjecture.Row314Shared54Coupons.wallet24
  | .w3 => CollatzConjecture.Row314Shared54Coupons.wallet37
  | .w4 => CollatzConjecture.Row314Shared54Coupons.wallet57
  | .w6 => CollatzConjecture.Row314Shared54Coupons.wallet8
  | .w9 => CollatzConjecture.Row314Shared54Coupons.wallet7
  | .w10 => CollatzConjecture.Row314Shared54Coupons.wallet27
  | .w14 => CollatzConjecture.Row314Shared54Coupons.wallet12
  | .w18 => CollatzConjecture.Row314Shared54Coupons.wallet31
  | .w20 => CollatzConjecture.Row314Shared54Coupons.wallet0
  | .w21 => CollatzConjecture.Row314Shared54Coupons.wallet14
  | .w22 => CollatzConjecture.Row314Shared54Coupons.wallet28
  | .w23 => CollatzConjecture.Row314Shared54Coupons.wallet26
  | .w25 => CollatzConjecture.Row314Shared54Coupons.wallet151
  | .w27 => CollatzConjecture.Row314Shared54Coupons.wallet22
  | .w32 => CollatzConjecture.Row314Shared54Coupons.wallet3
  | .w34 => CollatzConjecture.Row314Shared54Coupons.wallet10
  | .w35 => CollatzConjecture.Row314Shared54Coupons.wallet186
  | .w37 => CollatzConjecture.Row314Shared54Coupons.wallet23
  | .w39 => CollatzConjecture.Row314Shared54Coupons.wallet29
  | .w48 => CollatzConjecture.Row314Shared54Coupons.wallet35
  | .w51 => CollatzConjecture.Row314Shared54Coupons.wallet127
  | .w54 => CollatzConjecture.Row314Shared54Coupons.wallet33
  | .w57 => CollatzConjecture.Row314Shared54Coupons.wallet73
  | .w60 => CollatzConjecture.Row314Shared54Coupons.wallet5
  | .w61 => CollatzConjecture.Row314Shared54Coupons.wallet20
  | .w71 => CollatzConjecture.Row314Shared54Coupons.wallet18
  | .w73 => CollatzConjecture.Row314Shared54Coupons.wallet19
  | .w82 => CollatzConjecture.Row314Shared54Coupons.wallet49
  | .w83 => CollatzConjecture.Row314Shared54Coupons.wallet36
  | .w86 => CollatzConjecture.Row314Shared54Coupons.wallet13
  | .w87 => CollatzConjecture.Row314Shared54Coupons.wallet44
  | .w91 => CollatzConjecture.Row314Shared54Coupons.wallet93
  | .w92 => CollatzConjecture.Row314Shared54Coupons.wallet9
  | .w98 => CollatzConjecture.Row314Shared54Coupons.wallet54
  | .w107 => CollatzConjecture.Row314Shared54Coupons.wallet200
  | .w108 => CollatzConjecture.Row314Shared54Coupons.wallet38
  | .w110 => CollatzConjecture.Row314Shared54Coupons.wallet144
  | .w111 => CollatzConjecture.Row314Shared54Coupons.wallet75
  | .w120 => CollatzConjecture.Row314Shared54Coupons.wallet158
  | .w129 => CollatzConjecture.Row314Shared54Coupons.wallet25
  | .w140 => CollatzConjecture.Row314Shared54Coupons.wallet318
  | .w149 => CollatzConjecture.Row314Shared54Coupons.wallet43
  | .w150 => CollatzConjecture.Row314Shared54Coupons.wallet190
  | .w152 => CollatzConjecture.Row314Shared54Coupons.wallet16
  | .w170 => CollatzConjecture.Row314Shared54Coupons.wallet324
  | .w174 => CollatzConjecture.Row314Shared54Coupons.wallet401
  | .w186 => CollatzConjecture.Row314Shared54Coupons.wallet119
  | .w195 => CollatzConjecture.Row314Shared54Coupons.wallet178
  | .w206 => CollatzConjecture.Row314Shared54Coupons.wallet524
  | .w219 => CollatzConjecture.Row314Shared54Coupons.wallet74
  | .w222 => CollatzConjecture.Row314Shared54Coupons.wallet71
  | .w225 => CollatzConjecture.Row314Shared54Coupons.wallet21
  | .w228 => CollatzConjecture.Row314Shared54Coupons.wallet92
  | .w246 => CollatzConjecture.Row314Shared54Coupons.wallet260
  | .w252 => CollatzConjecture.Row314Shared54Coupons.wallet513
  | .w260 => CollatzConjecture.Row314Shared54Coupons.wallet68
  | .w296 => CollatzConjecture.Row314Common34Coupons.wallet390
  | .w302 => CollatzConjecture.Row314Shared54Coupons.wallet40
  | .w304 => CollatzConjecture.Row314Shared54Coupons.wallet193
  | .w309 => CollatzConjecture.Row314Shared54Coupons.wallet341
  | .w321 => CollatzConjecture.Row314Shared54Coupons.wallet216
  | .w328 => CollatzConjecture.Row314Shared54Coupons.wallet436
  | .w337 => CollatzConjecture.Row314Shared54Coupons.wallet109
  | .w342 => CollatzConjecture.Row314Common34Coupons.wallet149
  | .w354 => CollatzConjecture.Row314Shared54Coupons.wallet254
  | .w371 => CollatzConjecture.Row314Shared54Coupons.wallet221
  | .w374 => CollatzConjecture.Row314Shared54Coupons.wallet409
  | .w375 => CollatzConjecture.Row314Shared54Coupons.wallet382
  | .w398 => CollatzConjecture.Row314Shared54Coupons.wallet242
  | .w410 => CollatzConjecture.Row314Common34Coupons.wallet493
  | .w427 => CollatzConjecture.Row314Shared54Coupons.wallet66
  | .w458 => CollatzConjecture.Row314Shared54Coupons.wallet542
  | .w463 => CollatzConjecture.Row314Shared54Coupons.wallet222
  | .w487 => CollatzConjecture.Row314Shared54Coupons.wallet274
  | .w497 => CollatzConjecture.Row314Shared54Coupons.wallet176
  | .w499 => CollatzConjecture.Row314Shared54Coupons.wallet331
  | .w500 => CollatzConjecture.Row314Common34Coupons.wallet174
  | .w502 => CollatzConjecture.Row314Shared54Coupons.wallet101
  | .w518 => CollatzConjecture.Row314Shared54Coupons.wallet167
  | .w554 => CollatzConjecture.Row314Shared54Coupons.wallet217
  | .w555 => CollatzConjecture.Row314Shared54Coupons.wallet111
  | .w582 => CollatzConjecture.Row314Shared54Coupons.wallet536
  | .w585 => CollatzConjecture.Row314Shared54Coupons.wallet410
  | .w628 => CollatzConjecture.Row314Common34Coupons.wallet1142
  | .w668 => CollatzConjecture.Row314Shared54Coupons.wallet166
  | .w682 => CollatzConjecture.Row314Shared54Coupons.wallet293
  | .w713 => CollatzConjecture.Row314Shared54Coupons.wallet334
  | .w722 => CollatzConjecture.Row314Shared54Coupons.wallet262
  | .w787 => CollatzConjecture.Row314Common34Coupons.wallet669
  | .w867 => CollatzConjecture.Row314Shared54Coupons.wallet594
  | .w909 => CollatzConjecture.Row314Shared54Coupons.wallet376
  | .w979 => CollatzConjecture.Row314Shared54Coupons.wallet195
  | .w997 => CollatzConjecture.Row314Shared54Coupons.wallet164
  | .w1024 => CollatzConjecture.Row314Shared54Coupons.wallet333
  | .w1236 => CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet44
  | .w1283 => CollatzConjecture.Row314Shared54Coupons.wallet434
  | .w1292 => CollatzConjecture.Row314Shared54Coupons.wallet393
  | .w1325 => CollatzConjecture.Row314Common34Coupons.wallet975
  | .w1344 => CollatzConjecture.Row314Shared54Coupons.wallet152
  | .w1349 => CollatzConjecture.Row314Common34Coupons.wallet927
  | .w1365 => CollatzConjecture.Row314Common34Coupons.wallet1384
  | .w1490 => CollatzConjecture.Row314Common34Coupons.wallet481
  | .w1571 => CollatzConjecture.Row314Common34Coupons.wallet938
  | .w1672 => CollatzConjecture.Row314Exact30ComplementWallets.ray454
  | .w1713 => CollatzConjecture.Row314Shared54Coupons.wallet220
  | .w1717 => CollatzConjecture.Row314Common34Coupons.wallet418
  | .w1873 => CollatzConjecture.Row314Common34Coupons.wallet526
  | .w2020 => CollatzConjecture.Row314Shared54Coupons.wallet590
  | .w2133 => CollatzConjecture.Row314Shared54Coupons.wallet121
  | .w2241 => CollatzConjecture.Row314Shared54Coupons.wallet155
  | .w2271 => CollatzConjecture.Row314Common34Coupons.wallet1398
  | .w2297 => CollatzConjecture.Row314Shared54Coupons.wallet314
  | .w2604 => CollatzConjecture.Row314Common34Coupons.wallet1383
  | .w2656 => CollatzConjecture.Row314Common34Coupons.wallet395
  | .w2721 => CollatzConjecture.Row314Shared54Coupons.wallet62
  | .w2943 => CollatzConjecture.Row314Shared54Coupons.wallet396
  | .w3016 => CollatzConjecture.Row314Common34Coupons.wallet580
  | .w3117 => CollatzConjecture.Row314Exact30ComplementWallets.ray56
  | .w3187 => CollatzConjecture.Row314Common34Coupons.wallet914
  | .w3266 => CollatzConjecture.Row314Common34Coupons.wallet133
  | .w3426 => CollatzConjecture.Row314Common34Coupons.wallet716
  | .w3552 => CollatzConjecture.Row314Exact30PositiveWallets.ray5
  | .w3703 => CollatzConjecture.Row314Common34Coupons.wallet946
  | .w3794 => CollatzConjecture.Row314Common34Coupons.wallet1192
  | .w4004 => CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet6
  | .w4319 => CollatzConjecture.Row314Exact30ComplementWallets.ray1883
  | .w4513 => CollatzConjecture.Row314Common34Coupons.wallet379
  | .w4543 => CollatzConjecture.Row314Exact30ComplementWallets.ray2184
  | .w4615 => CollatzConjecture.Row314Common34Coupons.wallet1535
  | .w4711 => CollatzConjecture.Row314Exact30PositiveWallets.ray7
  | .w5089 => CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet131
  | .w5243 => CollatzConjecture.Row314Common34Coupons.wallet1226
  | .w5894 => CollatzConjecture.Row314Exact62Coupons.wallet423
  | .w6605 => CollatzConjecture.Row314Exact30ComplementWallets.ray3036
  | .w7036 => CollatzConjecture.Row314Common34Coupons.wallet1356
  | .w7168 => CollatzConjecture.Row314Exact62Coupons.wallet425
  | .w7686 => CollatzConjecture.Row314Exact30ComplementWallets.ray704
  | .w7703 => CollatzConjecture.Row314Exact30ComplementWallets.ray737
  | .w9613 => CollatzConjecture.Row314Exact30ComplementWallets.ray3378
  | .w10237 => CollatzConjecture.Row314Exact30ComplementWallets.ray4137
  | .w10390 => CollatzConjecture.Row314Exact30ComplementWallets.ray4331
  | .w10756 => CollatzConjecture.Row314Exact30ComplementWallets.ray4822
  | .w11018 => CollatzConjecture.Row314Exact30ComplementWallets.ray5142
  | .w11174 => CollatzConjecture.Row314B02Height11FiveOffers.wallet0
  | .w11175 => CollatzConjecture.Row314B02Height11FiveOffers.wallet1
  | .w11176 => CollatzConjecture.Row314B02Height11FiveOffers.wallet2
  | .w11177 => CollatzConjecture.Row314B02Height11FiveOffers.wallet3
  | .w11178 => CollatzConjecture.Row314B02Height11FiveOffers.wallet4
def buyer : Line := (30698418567827602,61628086298345472)
private def shifted : Line := (277210763761209490,61628086298345472)
private abbrev Pattern := ℕ → ℕ → ℕ → Loan Slot
private def t0 (r d h : ℕ) : Loan Slot := ⟨.w9,((2251799813685248*r+10128874409098686)/1,2251799813685248*d/1),h+78,false⟩
private def t1 (r d h : ℕ) : Loan Slot := ⟨.w1490,((211106232532992*r+949581975853001)/1,211106232532992*d/1),h+79,false⟩
private def t2 (r d h : ℕ) : Loan Slot := ⟨.w9,((11399736556781568*r+51277426696062098)/1,11399736556781568*d/1),h+74,true⟩
private def t3 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+243092985818368472)/1,54043195528445952*d/1),h+81,false⟩
private def t4 (r d h : ℕ) : Loan Slot := ⟨.w375,((8796093022208*r+39565915660541)/1,8796093022208*d/1),h+81,false⟩
private def t5 (r d h : ℕ) : Loan Slot := ⟨.w14,((3377699720527872*r+15193311613648029)/1,3377699720527872*d/1),h+78,true⟩
private def t6 (r d h : ℕ) : Loan Slot := ⟨.w111,((105553116266496*r+474790987926500)/1,105553116266496*d/1),h+79,true⟩
private def t7 (r d h : ℕ) : Loan Slot := ⟨.w9,((6597069766656*r+29674436745406)/1,6597069766656*d/1),h+68,true⟩
private def t8 (r d h : ℕ) : Loan Slot := ⟨.w37,((4174708211712*r+18778354502952)/1,4174708211712*d/1),h+66,false⟩
private def t9 (r d h : ℕ) : Loan Slot := ⟨.w427,((27021597764222976*r+121546492909184236)/1,27021597764222976*d/1),h+80,true⟩
private def t10 (r d h : ℕ) : Loan Slot := ⟨.w463,((35184372088832*r+158263662642166)/1,35184372088832*d/1),h+71,true⟩
private def t11 (r d h : ℕ) : Loan Slot := ⟨.w32,((35184372088832*r+158263662642166)/1,35184372088832*d/1),h+77,true⟩
private def t12 (r d h : ℕ) : Loan Slot := ⟨.w71,((39582418599936*r+178046620472437)/1,39582418599936*d/1),h+74,false⟩
private def t13 (r d h : ℕ) : Loan Slot := ⟨.w0,((20266198323167232*r+91159869681888182)/1,20266198323167232*d/1),h+76,true⟩
private def t14 (r d h : ℕ) : Loan Slot := ⟨.w73,((2229025112064*r+10026430980946)/1,2229025112064*d/1),h+56,false⟩
private def t15 (r d h : ℕ) : Loan Slot := ⟨.w3016,((2229025112064*r+10026430980946)/1,2229025112064*d/1),h+44,false⟩
private def t16 (r d h : ℕ) : Loan Slot := ⟨.w0,((136796838681378816*r+615329120352745198)/1,136796838681378816*d/1),h+74,false⟩
private def t17 (r d h : ℕ) : Loan Slot := ⟨.w83,((7599824371187712*r+34184951130708066)/1,7599824371187712*d/1),h+74,false⟩
private def t18 (r d h : ℕ) : Loan Slot := ⟨.w321,((1424967069597696*r+6409678337007762)/1,1424967069597696*d/1),h+70,false⟩
private def t19 (r d h : ℕ) : Loan Slot := ⟨.w463,((844424930131968*r+3798327903412006)/1,844424930131968*d/1),h+74,false⟩
private def t20 (r d h : ℕ) : Loan Slot := ⟨.w9,((213986410758144*r+962537374170866)/1,213986410758144*d/1),h+54,false⟩
private def t21 (r d h : ℕ) : Loan Slot := ⟨.w2271,((562949953421312*r+2532218602274671)/1,562949953421312*d/1),h+74,true⟩
private def t22 (r d h : ℕ) : Loan Slot := ⟨.w108,((562949953421312*r+2532218602274671)/1,562949953421312*d/1),h+81,true⟩
private def t23 (r d h : ℕ) : Loan Slot := ⟨.w48,((1266637395197952*r+5697491855118010)/1,1266637395197952*d/1),h+74,true⟩
private def t24 (r d h : ℕ) : Loan Slot := ⟨.w48,((10133099161583616*r+45579934840944088)/1,10133099161583616*d/1),h+77,true⟩
private def t25 (r d h : ℕ) : Loan Slot := ⟨.w0,((81064793292668928*r+364639478727552710)/1,81064793292668928*d/1),h+78,false⟩
private def t26 (r d h : ℕ) : Loan Slot := ⟨.w83,((7599824371187712*r+34184951130708066)/1,7599824371187712*d/1),h+74,true⟩
private def t27 (r d h : ℕ) : Loan Slot := ⟨.w91,((19237055439568896*r+86530657549604793)/1,19237055439568896*d/1),h+69,false⟩
private def t28 (r d h : ℕ) : Loan Slot := ⟨.w0,((534362651099136*r+2403629376377910)/1,534362651099136*d/1),h+66,true⟩
private def t29 (r d h : ℕ) : Loan Slot := ⟨.w5243,((1855425871872*r+8345935334645)/1,1855425871872*d/1),h+67,false⟩
private def t30 (r d h : ℕ) : Loan Slot := ⟨.w7703,((35184372088832*r+158263662642165)/1,35184372088832*d/1),h+70,false⟩
private def t31 (r d h : ℕ) : Loan Slot := ⟨.w71,((1068725302198272*r+4807258752755821)/1,1068725302198272*d/1),h+74,true⟩
private def t32 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+243092985818368473)/1,54043195528445952*d/1),h+81,false⟩
private def t33 (r d h : ℕ) : Loan Slot := ⟨.w87,((40532396646334464*r+182319739363776354)/1,40532396646334464*d/1),h+79,false⟩
private def t34 (r d h : ℕ) : Loan Slot := ⟨.w9,((4809263859892224*r+21632664387401198)/1,4809263859892224*d/1),h+68,false⟩
private def t35 (r d h : ℕ) : Loan Slot := ⟨.w321,((72057594037927936*r+324123981091157963)/1,72057594037927936*d/1),h+82,false⟩
private def t36 (r d h : ℕ) : Loan Slot := ⟨.w9,((27021597764222976*r+121546492909184236)/1,27021597764222976*d/1),h+80,true⟩
private def t37 (r d h : ℕ) : Loan Slot := ⟨.w48,((211106232532992*r+949581975853001)/1,211106232532992*d/1),h+73,false⟩
private def t38 (r d h : ℕ) : Loan Slot := ⟨.w1873,((52776558133248*r+237395493963250)/1,52776558133248*d/1),h+78,false⟩
private def t39 (r d h : ℕ) : Loan Slot := ⟨.w9,((40532396646334464*r+182319739363776348)/1,40532396646334464*d/1),h+79,true⟩
private def t40 (r d h : ℕ) : Loan Slot := ⟨.w302,((158329674399744*r+712186481889751)/1,158329674399744*d/1),h+76,false⟩
private def t41 (r d h : ℕ) : Loan Slot := ⟨.w9,((6597069766656*r+29674436745406)/1,6597069766656*d/1),h+68,false⟩
private def t42 (r d h : ℕ) : Loan Slot := ⟨.w9,((15199648742375424*r+68369902261416133)/1,15199648742375424*d/1),h+76,false⟩
private def t43 (r d h : ℕ) : Loan Slot := ⟨.w83,((801543976648704*r+3605444064566866)/1,801543976648704*d/1),h+66,false⟩
private def t44 (r d h : ℕ) : Loan Slot := ⟨.w57,((5066549580791808*r+22789967420472045)/1,5066549580791808*d/1),h+75,true⟩
private def t45 (r d h : ℕ) : Loan Slot := ⟨.w3794,((412316860416*r+1854652296587)/1,412316860416*d/1),h+71,false⟩
private def t46 (r d h : ℕ) : Loan Slot := ⟨.w9,((29686813949952*r+133534965354328)/1,29686813949952*d/1),h+67,false⟩
private def t47 (r d h : ℕ) : Loan Slot := ⟨.w1365,((4398046511104*r+19782957830270)/1,4398046511104*d/1),h+78,true⟩
private def t48 (r d h : ℕ) : Loan Slot := ⟨.w9,((10567230160896*r+47532709835598)/1,10567230160896*d/1),h+56,false⟩
private def t49 (r d h : ℕ) : Loan Slot := ⟨.w14,((3377699720527872*r+15193311613648029)/1,3377699720527872*d/1),h+78,false⟩
private def t50 (r d h : ℕ) : Loan Slot := ⟨.w11018,((137438953472*r+618217432195)/1,137438953472*d/1),h+80,false⟩
private def t51 (r d h : ℕ) : Loan Slot := ⟨.w48,((1688849860263936*r+7596655806824014)/1,1688849860263936*d/1),h+76,false⟩
private def t52 (r d h : ℕ) : Loan Slot := ⟨.w206,((1125899906842624*r+5064437204549342)/1,1125899906842624*d/1),h+78,true⟩
private def t53 (r d h : ℕ) : Loan Slot := ⟨.w555,((3377699720527872*r+15193311613648028)/1,3377699720527872*d/1),h+77,true⟩
private def t54 (r d h : ℕ) : Loan Slot := ⟨.w149,((281474976710656*r+1266109301137335)/1,281474976710656*d/1),h+82,false⟩
private def t55 (r d h : ℕ) : Loan Slot := ⟨.w61,((1603087953297408*r+7210888129133732)/1,1603087953297408*d/1),h+70,false⟩
private def t56 (r d h : ℕ) : Loan Slot := ⟨.w91,((20266198323167232*r+91159869681888177)/1,20266198323167232*d/1),h+77,false⟩
private def t57 (r d h : ℕ) : Loan Slot := ⟨.w48,((13510798882111488*r+60773246454592118)/1,13510798882111488*d/1),h+79,false⟩
private def t58 (r d h : ℕ) : Loan Slot := ⟨.w82,((30399297484750848*r+136739804522832266)/1,30399297484750848*d/1),h+77,false⟩
private def t59 (r d h : ℕ) : Loan Slot := ⟨.w9,((27021597764222976*r+121546492909184236)/1,27021597764222976*d/1),h+80,false⟩
private def t60 (r d h : ℕ) : Loan Slot := ⟨.w427,((5066549580791808*r+22789967420472044)/1,5066549580791808*d/1),h+76,false⟩
private def t61 (r d h : ℕ) : Loan Slot := ⟨.w9613,((25769803776*r+115915768536)/1,25769803776*d/1),h+71,false⟩
private def t62 (r d h : ℕ) : Loan Slot := ⟨.w60,((1424967069597696*r+6409678337007762)/1,1424967069597696*d/1),h+70,true⟩
private def t63 (r d h : ℕ) : Loan Slot := ⟨.w87,((18014398509481984*r+81030995272789491)/1,18014398509481984*d/1),h+81,false⟩
private def t64 (r d h : ℕ) : Loan Slot := ⟨.w110,((801543976648704*r+3605444064566866)/1,801543976648704*d/1),h+70,false⟩
private def t65 (r d h : ℕ) : Loan Slot := ⟨.w0,((15199648742375424*r+68369902261416126)/1,15199648742375424*d/1),h+74,true⟩
private def t66 (r d h : ℕ) : Loan Slot := ⟨.w410,((1125899906842624*r+5064437204549343)/1,1125899906842624*d/1),h+82,true⟩
private def t67 (r d h : ℕ) : Loan Slot := ⟨.w22,((205195258022068224*r+922993680529117786)/1,205195258022068224*d/1),h+73,false⟩
private def t68 (r d h : ℕ) : Loan Slot := ⟨.w354,((18014398509481984*r+81030995272789490)/1,18014398509481984*d/1),h+81,true⟩
private def t69 (r d h : ℕ) : Loan Slot := ⟨.w668,((17592186044416*r+79131831321083)/1,17592186044416*d/1),h+77,false⟩
private def t70 (r d h : ℕ) : Loan Slot := ⟨.w82,((40532396646334464*r+182319739363776346)/1,40532396646334464*d/1),h+79,true⟩
private def t71 (r d h : ℕ) : Loan Slot := ⟨.w73,((1855425871872*r+8345935334645)/1,1855425871872*d/1),h+70,false⟩
private def t72 (r d h : ℕ) : Loan Slot := ⟨.w1344,((1899956092796928*r+8546237782677016)/1,1899956092796928*d/1),h+76,true⟩
private def t73 (r d h : ℕ) : Loan Slot := ⟨.w219,((1899956092796928*r+8546237782677016)/1,1899956092796928*d/1),h+77,true⟩
private def t74 (r d h : ℕ) : Loan Slot := ⟨.w83,((60798594969501696*r+273479609045664534)/1,60798594969501696*d/1),h+77,true⟩
private def t75 (r d h : ℕ) : Loan Slot := ⟨.w1283,((1565515579392*r+7041882938607)/1,1565515579392*d/1),h+63,false⟩
private def t76 (r d h : ℕ) : Loan Slot := ⟨.w98,((427972821516288*r+1925074748341732)/1,427972821516288*d/1),h+57,false⟩
private def t77 (r d h : ℕ) : Loan Slot := ⟨.w321,((17592186044416*r+79131831321083)/1,17592186044416*d/1),h+70,false⟩
private def t78 (r d h : ℕ) : Loan Slot := ⟨.w83,((64925062108545024*r+292040969229916176)/1,64925062108545024*d/1),h+66,true⟩
private def t79 (r d h : ℕ) : Loan Slot := ⟨.w0,((182395784908505088*r+820438827136993606)/1,182395784908505088*d/1),h+76,true⟩
private def t80 (r d h : ℕ) : Loan Slot := ⟨.w354,((20542695432781824*r+92403587920403166)/1,20542695432781824*d/1),h+59,false⟩
private def t81 (r d h : ℕ) : Loan Slot := ⟨.w37,((844424930131968*r+3798327903412007)/1,844424930131968*d/1),h+80,false⟩
private def t82 (r d h : ℕ) : Loan Slot := ⟨.w9,((178120883699712*r+801209792125970)/1,178120883699712*d/1),h+68,true⟩
private def t83 (r d h : ℕ) : Loan Slot := ⟨.w0,((73040694872113152*r+328546090383655698)/1,73040694872113152*d/1),h+62,true⟩
private def t84 (r d h : ℕ) : Loan Slot := ⟨.w2133,((5066549580791808*r+22789967420472044)/1,5066549580791808*d/1),h+79,false⟩
private def t85 (r d h : ℕ) : Loan Slot := ⟨.w82,((27021597764222976*r+121546492909184236)/1,27021597764222976*d/1),h+80,true⟩
private def t86 (r d h : ℕ) : Loan Slot := ⟨.w60,((203119913336832*r+913658523138752)/1,203119913336832*d/1),h+45,false⟩
private def t87 (r d h : ℕ) : Loan Slot := ⟨.w2656,((133590662774784*r+600907344094477)/1,133590662774784*d/1),h+74,false⟩
private def t88 (r d h : ℕ) : Loan Slot := ⟨.w582,((422212465065984*r+1899163951706003)/1,422212465065984*d/1),h+81,false⟩
private def t89 (r d h : ℕ) : Loan Slot := ⟨.w14,((14427791579676672*r+64897993162203594)/1,14427791579676672*d/1),h+69,false⟩
private def t90 (r d h : ℕ) : Loan Slot := ⟨.w37,((1141260857376768*r+5133532662244620)/1,1141260857376768*d/1),h+63,false⟩
private def t91 (r d h : ℕ) : Loan Slot := ⟨.w86,((40532396646334464*r+182319739363776354)/1,40532396646334464*d/1),h+79,false⟩
private def t92 (r d h : ℕ) : Loan Slot := ⟨.w86,((1202315964973056*r+5408166096850299)/1,1202315964973056*d/1),h+66,false⟩
private def t93 (r d h : ℕ) : Loan Slot := ⟨.w108,((118747255799808*r+534139861417313)/1,118747255799808*d/1),h+74,false⟩
private def t94 (r d h : ℕ) : Loan Slot := ⟨.w48,((15199648742375424*r+68369902261416124)/1,15199648742375424*d/1),h+76,true⟩
private def t95 (r d h : ℕ) : Loan Slot := ⟨.w3117,((17592186044416*r+79131831321081)/1,17592186044416*d/1),h+79,false⟩
private def t96 (r d h : ℕ) : Loan Slot := ⟨.w206,((8549802417586176*r+38458070022046574)/1,8549802417586176*d/1),h+73,true⟩
private def t97 (r d h : ℕ) : Loan Slot := ⟨.w22,((13695130288521216*r+61602391946935443)/1,13695130288521216*d/1),h+58,true⟩
private def t98 (r d h : ℕ) : Loan Slot := ⟨.w37,((1603087953297408*r+7210888129133733)/1,1603087953297408*d/1),h+73,false⟩
private def t99 (r d h : ℕ) : Loan Slot := ⟨.w83,((13510798882111488*r+60773246454592097)/1,13510798882111488*d/1),h+78,false⟩
private def t100 (r d h : ℕ) : Loan Slot := ⟨.w152,((29686813949952*r+133534965354328)/1,29686813949952*d/1),h+74,false⟩
private def t101 (r d h : ℕ) : Loan Slot := ⟨.w787,((29686813949952*r+133534965354328)/1,29686813949952*d/1),h+75,false⟩
private def t102 (r d h : ℕ) : Loan Slot := ⟨.w11175,((35184372088832*r+158263662642166)/1,35184372088832*d/1),h+70,false⟩
private def t103 (r d h : ℕ) : Loan Slot := ⟨.w22,((1266637395197952*r+5697491855118011)/1,1266637395197952*d/1),h+72,true⟩
private def t104 (r d h : ℕ) : Loan Slot := ⟨.w22,((81064793292668928*r+364639478727552738)/1,81064793292668928*d/1),h+78,false⟩
private def t105 (r d h : ℕ) : Loan Slot := ⟨.w1713,((178120883699712*r+801209792125970)/1,178120883699712*d/1),h+66,false⟩
private def t106 (r d h : ℕ) : Loan Slot := ⟨.w48,((40532396646334464*r+182319739363776354)/1,40532396646334464*d/1),h+79,false⟩
private def t107 (r d h : ℕ) : Loan Slot := ⟨.w186,((13510798882111488*r+60773246454592118)/1,13510798882111488*d/1),h+74,true⟩
private def t108 (r d h : ℕ) : Loan Slot := ⟨.w150,((84537841287168*r+380261678684786)/1,84537841287168*d/1),h+67,false⟩
private def t109 (r d h : ℕ) : Loan Slot := ⟨.w7168,((84537841287168*r+380261678684786)/1,84537841287168*d/1),h+66,false⟩
private def t110 (r d h : ℕ) : Loan Slot := ⟨.w20,((6847565144260608*r+30801195973467721)/1,6847565144260608*d/1),h+58,false⟩
private def t111 (r d h : ℕ) : Loan Slot := ⟨.w6,((1371059415023616*r+6167195031186576)/1,1371059415023616*d/1),h+49,false⟩
private def t112 (r d h : ℕ) : Loan Slot := ⟨.w296,((1371059415023616*r+6167195031186576)/1,1371059415023616*d/1),h+48,false⟩
private def t113 (r d h : ℕ) : Loan Slot := ⟨.w2604,((14843406974976*r+66767482677164)/1,14843406974976*d/1),h+76,true⟩
private def t114 (r d h : ℕ) : Loan Slot := ⟨.w2133,((2251799813685248*r+10128874409098685)/1,2251799813685248*d/1),h+81,true⟩
private def t115 (r d h : ℕ) : Loan Slot := ⟨.w83,((10820843684757504*r+48673494871652696)/1,10820843684757504*d/1),h+65,false⟩
private def t116 (r d h : ℕ) : Loan Slot := ⟨.w2297,((8916100448256*r+40105723923786)/1,8916100448256*d/1),h+58,false⟩
private def t117 (r d h : ℕ) : Loan Slot := ⟨.w2241,((70368744177664*r+316527325284333)/1,70368744177664*d/1),h+80,false⟩
private def t118 (r d h : ℕ) : Loan Slot := ⟨.w60,((14427791579676672*r+64897993162203596)/1,14427791579676672*d/1),h+67,false⟩
private def t119 (r d h : ℕ) : Loan Slot := ⟨.w500,((1068725302198272*r+4807258752755821)/1,1068725302198272*d/1),h+74,false⟩
private def t120 (r d h : ℕ) : Loan Slot := ⟨.w34,((70368744177664*r+316527325284333)/1,70368744177664*d/1),h+75,false⟩
private def t121 (r d h : ℕ) : Loan Slot := ⟨.w54,((18014398509481984*r+81030995272789438)/1,18014398509481984*d/1),h+81,false⟩
private def t122 (r d h : ℕ) : Loan Slot := ⟨.w10390,((68719476736*r+309108716097)/1,68719476736*d/1),h+77,true⟩
private def t123 (r d h : ℕ) : Loan Slot := ⟨.w9,((20266198323167232*r+91159869681888186)/1,20266198323167232*d/1),h+78,false⟩
private def t124 (r d h : ℕ) : Loan Slot := ⟨.w82,((601157982486528*r+2704083048425150)/1,601157982486528*d/1),h+65,false⟩
private def t125 (r d h : ℕ) : Loan Slot := ⟨.w61,((844424930131968*r+3798327903412007)/1,844424930131968*d/1),h+77,false⟩
private def t126 (r d h : ℕ) : Loan Slot := ⟨.w11176,((19791209299968*r+89023310236218)/1,19791209299968*d/1),h+76,true⟩
private def t127 (r d h : ℕ) : Loan Slot := ⟨.w82,((1266637395197952*r+5697491855118011)/1,1266637395197952*d/1),h+74,false⟩
private def t128 (r d h : ℕ) : Loan Slot := ⟨.w585,((7599824371187712*r+34184951130708067)/1,7599824371187712*d/1),h+70,false⟩
private def t129 (r d h : ℕ) : Loan Slot := ⟨.w86,((17099604835172352*r+76916140044093149)/1,17099604835172352*d/1),h+73,false⟩
private def t130 (r d h : ℕ) : Loan Slot := ⟨.w14,((7599824371187712*r+34184951130708068)/1,7599824371187712*d/1),h+76,false⟩
private def t131 (r d h : ℕ) : Loan Slot := ⟨.w2721,((356241767399424*r+1602419584251940)/1,356241767399424*d/1),h+75,false⟩
private def t132 (r d h : ℕ) : Loan Slot := ⟨.w57,((27021597764222976*r+121546492909184237)/1,27021597764222976*d/1),h+79,false⟩
private def t133 (r d h : ℕ) : Loan Slot := ⟨.w82,((13510798882111488*r+60773246454592119)/1,13510798882111488*d/1),h+79,false⟩
private def t134 (r d h : ℕ) : Loan Slot := ⟨.w87,((267181325549568*r+1201814688188955)/1,267181325549568*d/1),h+67,false⟩
private def t135 (r d h : ℕ) : Loan Slot := ⟨.w458,((267181325549568*r+1201814688188955)/1,267181325549568*d/1),h+73,false⟩
private def t136 (r d h : ℕ) : Loan Slot := ⟨.w7686,((59373627899904*r+267069930708656)/1,59373627899904*d/1),h+76,false⟩
private def t137 (r d h : ℕ) : Loan Slot := ⟨.w20,((51298814505517056*r+230748420132279447)/1,51298814505517056*d/1),h+72,false⟩
private def t138 (r d h : ℕ) : Loan Slot := ⟨.w111,((105553116266496*r+474790987926500)/1,105553116266496*d/1),h+79,false⟩
private def t139 (r d h : ℕ) : Loan Slot := ⟨.w14,((10133099161583616*r+45579934840944088)/1,10133099161583616*d/1),h+78,false⟩
private def t140 (r d h : ℕ) : Loan Slot := ⟨.w57,((76948221758275584*r+346122630198419162)/1,76948221758275584*d/1),h+71,true⟩
private def t141 (r d h : ℕ) : Loan Slot := ⟨.w82,((2251799813685248*r+10128874409098686)/1,2251799813685248*d/1),h+78,false⟩
private def t142 (r d h : ℕ) : Loan Slot := ⟨.w321,((81064793292668928*r+364639478727552707)/1,81064793292668928*d/1),h+79,true⟩
private def t143 (r d h : ℕ) : Loan Slot := ⟨.w11174,((309237645312*r+1390989222440)/1,309237645312*d/1),h+74,true⟩
private def t144 (r d h : ℕ) : Loan Slot := ⟨.w713,((9007199254740992*r+40515497636394745)/1,9007199254740992*d/1),h+81,false⟩
private def t145 (r d h : ℕ) : Loan Slot := ⟨.w27,((400771988324352*r+1802722032283433)/1,400771988324352*d/1),h+68,false⟩
private def t146 (r d h : ℕ) : Loan Slot := ⟨.w82,((40532396646334464*r+182319739363776346)/1,40532396646334464*d/1),h+79,false⟩
private def t147 (r d h : ℕ) : Loan Slot := ⟨.w0,((534362651099136*r+2403629376377910)/1,534362651099136*d/1),h+66,false⟩
private def t148 (r d h : ℕ) : Loan Slot := ⟨.w3187,((2087354105856*r+9389177251476)/1,2087354105856*d/1),h+72,false⟩
private def t149 (r d h : ℕ) : Loan Slot := ⟨.w51,((2783138807808*r+12518903001968)/1,2783138807808*d/1),h+68,true⟩
private def t150 (r d h : ℕ) : Loan Slot := ⟨.w83,((13510798882111488*r+60773246454592055)/1,13510798882111488*d/1),h+78,false⟩
private def t151 (r d h : ℕ) : Loan Slot := ⟨.w57,((1236950581248*r+5563956889763)/1,1236950581248*d/1),h+63,true⟩
private def t152 (r d h : ℕ) : Loan Slot := ⟨.w1344,((5066549580791808*r+22789967420472044)/1,5066549580791808*d/1),h+79,true⟩
private def t153 (r d h : ℕ) : Loan Slot := ⟨.w35,((118747255799808*r+534139861417313)/1,118747255799808*d/1),h+74,false⟩
private def t154 (r d h : ℕ) : Loan Slot := ⟨.w555,((40532396646334464*r+182319739363776347)/1,40532396646334464*d/1),h+79,false⟩
private def t155 (r d h : ℕ) : Loan Slot := ⟨.w628,((52776558133248*r+237395493963250)/1,52776558133248*d/1),h+80,true⟩
private def t156 (r d h : ℕ) : Loan Slot := ⟨.w174,((6755399441055744*r+30386623227296061)/1,6755399441055744*d/1),h+73,false⟩
private def t157 (r d h : ℕ) : Loan Slot := ⟨.w87,((6412351813189632*r+28843552516534931)/1,6412351813189632*d/1),h+70,false⟩
private def t158 (r d h : ℕ) : Loan Slot := ⟨.w371,((3799912185593856*r+17092475565354031)/1,3799912185593856*d/1),h+72,true⟩
private def t159 (r d h : ℕ) : Loan Slot := ⟨.w32,((237494511599616*r+1068279722834626)/1,237494511599616*d/1),h+75,true⟩
private def t160 (r d h : ℕ) : Loan Slot := ⟨.w60,((43283374739030016*r+194693979486610785)/1,43283374739030016*d/1),h+67,false⟩
private def t161 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+243092985818368474)/1,54043195528445952*d/1),h+81,false⟩
private def t162 (r d h : ℕ) : Loan Slot := ⟨.w6605,((206158430208*r+927326148293)/1,206158430208*d/1),h+79,false⟩
private def t163 (r d h : ℕ) : Loan Slot := ⟨.w3266,((7925422620672*r+35649532376698)/1,7925422620672*d/1),h+61,true⟩
private def t164 (r d h : ℕ) : Loan Slot := ⟨.w48,((20266198323167232*r+91159869681888168)/1,20266198323167232*d/1),h+78,false⟩
private def t165 (r d h : ℕ) : Loan Slot := ⟨.w57,((9007199254740992*r+40515497636394741)/1,9007199254740992*d/1),h+79,false⟩
private def t166 (r d h : ℕ) : Loan Slot := ⟨.w427,((3377699720527872*r+15193311613648029)/1,3377699720527872*d/1),h+77,false⟩
private def t167 (r d h : ℕ) : Loan Slot := ⟨.w9,((9007199254740992*r+40515497636394742)/1,9007199254740992*d/1),h+80,false⟩
private def t168 (r d h : ℕ) : Loan Slot := ⟨.w0,((281474976710656*r+1266109301137335)/1,281474976710656*d/1),h+73,true⟩
private def t169 (r d h : ℕ) : Loan Slot := ⟨.w0,((9007199254740992*r+40515497636394749)/1,9007199254740992*d/1),h+78,false⟩
private def t170 (r d h : ℕ) : Loan Slot := ⟨.w9,((1688849860263936*r+7596655806824014)/1,1688849860263936*d/1),h+76,false⟩
private def t171 (r d h : ℕ) : Loan Slot := ⟨.w22,((68398419340689408*r+307664560176372579)/1,68398419340689408*d/1),h+73,false⟩
private def t172 (r d h : ℕ) : Loan Slot := ⟨.w83,((30399297484750848*r+136739804522832257)/1,30399297484750848*d/1),h+76,false⟩
private def t173 (r d h : ℕ) : Loan Slot := ⟨.w10756,((1099511627776*r+4945739457565)/1,1099511627776*d/1),h+72,false⟩
private def t174 (r d h : ℕ) : Loan Slot := ⟨.w328,((1099511627776*r+4945739457567)/1,1099511627776*d/1),h+74,false⟩
private def t175 (r d h : ℕ) : Loan Slot := ⟨.w60,((457019805007872*r+2055731677062192)/1,457019805007872*d/1),h+43,false⟩
private def t176 (r d h : ℕ) : Loan Slot := ⟨.w682,((457019805007872*r+2055731677062192)/1,457019805007872*d/1),h+49,false⟩
private def t177 (r d h : ℕ) : Loan Slot := ⟨.w296,((2437438960041984*r+10963902277665024)/1,2437438960041984*d/1),h+52,true⟩
private def t178 (r d h : ℕ) : Loan Slot := ⟨.w9,((38474110879137792*r+173061315099209586)/1,38474110879137792*d/1),h+71,false⟩
private def t179 (r d h : ℕ) : Loan Slot := ⟨.w371,((7213895789838336*r+32448996581101797)/1,7213895789838336*d/1),h+65,false⟩
private def t180 (r d h : ℕ) : Loan Slot := ⟨.w22,((216172782113783808*r+972371943273473890)/1,216172782113783808*d/1),h+81,true⟩
private def t181 (r d h : ℕ) : Loan Slot := ⟨.w14,((20266198323167232*r+91159869681888175)/1,20266198323167232*d/1),h+79,true⟩
private def t182 (r d h : ℕ) : Loan Slot := ⟨.w57,((60798594969501696*r+273479609045664530)/1,60798594969501696*d/1),h+77,false⟩
private def t183 (r d h : ℕ) : Loan Slot := ⟨.w91,((6755399441055744*r+30386623227296057)/1,6755399441055744*d/1),h+77,true⟩
private def t184 (r d h : ℕ) : Loan Slot := ⟨.w9,((12173449145352192*r+54757681730609262)/1,12173449145352192*d/1),h+63,true⟩
private def t185 (r d h : ℕ) : Loan Slot := ⟨.w1672,((927712935936*r+4172967667322)/1,927712935936*d/1),h+71,true⟩
private def t186 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+243092985818368453)/1,54043195528445952*d/1),h+81,true⟩
private def t187 (r d h : ℕ) : Loan Slot := ⟨.w34,((13510798882111488*r+60773246454592122)/1,13510798882111488*d/1),h+81,false⟩
private def t188 (r d h : ℕ) : Loan Slot := ⟨.w398,((1014454095446016*r+4563140144217440)/1,1014454095446016*d/1),h+62,true⟩
private def t189 (r d h : ℕ) : Loan Slot := ⟨.w57,((8549802417586176*r+38458070022046577)/1,8549802417586176*d/1),h+71,false⟩
private def t190 (r d h : ℕ) : Loan Slot := ⟨.w86,((7599824371187712*r+34184951130708063)/1,7599824371187712*d/1),h+75,false⟩
private def t191 (r d h : ℕ) : Loan Slot := ⟨.w22,((162129586585337856*r+729278957455105354)/1,162129586585337856*d/1),h+79,true⟩
private def t192 (r d h : ℕ) : Loan Slot := ⟨.w14,((19237055439568896*r+86530657549604799)/1,19237055439568896*d/1),h+71,true⟩
private def t193 (r d h : ℕ) : Loan Slot := ⟨.w7036,((203119913336832*r+913658523138752)/1,203119913336832*d/1),h+54,true⟩
private def t194 (r d h : ℕ) : Loan Slot := ⟨.w206,((79164837199872*r+356093240944875)/1,79164837199872*d/1),h+71,true⟩
private def t195 (r d h : ℕ) : Loan Slot := ⟨.w174,((7599824371187712*r+34184951130708066)/1,7599824371187712*d/1),h+70,false⟩
private def t196 (r d h : ℕ) : Loan Slot := ⟨.w0,((158329674399744*r+712186481889750)/1,158329674399744*d/1),h+69,true⟩
private def t197 (r d h : ℕ) : Loan Slot := ⟨.w87,((9007199254740992*r+40515497636394717)/1,9007199254740992*d/1),h+80,false⟩
private def t198 (r d h : ℕ) : Loan Slot := ⟨.w4513,((35184372088832*r+158263662642166)/1,35184372088832*d/1),h+81,true⟩
private def t199 (r d h : ℕ) : Loan Slot := ⟨.w20,((9007199254740992*r+40515497636394746)/1,9007199254740992*d/1),h+79,false⟩
private def t200 (r d h : ℕ) : Loan Slot := ⟨.w11176,((19791209299968*r+89023310236218)/1,19791209299968*d/1),h+76,false⟩
private def t201 (r d h : ℕ) : Loan Slot := ⟨.w108,((267181325549568*r+1201814688188955)/1,267181325549568*d/1),h+72,false⟩
private def t202 (r d h : ℕ) : Loan Slot := ⟨.w9,((40532396646334464*r+182319739363776475)/1,40532396646334464*d/1),h+79,false⟩
private def t203 (r d h : ℕ) : Loan Slot := ⟨.w1571,((1125899906842624*r+5064437204549343)/1,1125899906842624*d/1),h+79,false⟩
private def t204 (r d h : ℕ) : Loan Slot := ⟨.w0,((121597189939003392*r+546959218091329114)/1,121597189939003392*d/1),h+77,true⟩
private def t205 (r d h : ℕ) : Loan Slot := ⟨.w1292,((7044820107264*r+31688473223732)/1,7044820107264*d/1),h+52,true⟩
private def t206 (r d h : ℕ) : Loan Slot := ⟨.w2133,((6412351813189632*r+28843552516534933)/1,6412351813189632*d/1),h+73,true⟩
private def t207 (r d h : ℕ) : Loan Slot := ⟨.w2943,((618475290624*r+2781978444881)/1,618475290624*d/1),h+75,false⟩
private def t208 (r d h : ℕ) : Loan Slot := ⟨.w186,((20266198323167232*r+91159869681888184)/1,20266198323167232*d/1),h+73,true⟩
private def t209 (r d h : ℕ) : Loan Slot := ⟨.w91,((81064793292668928*r+364639478727552709)/1,81064793292668928*d/1),h+79,false⟩
private def t210 (r d h : ℕ) : Loan Slot := ⟨.w22,((182395784908505088*r+820438827136993671)/1,182395784908505088*d/1),h+76,false⟩
private def t211 (r d h : ℕ) : Loan Slot := ⟨.w1717,((562949953421312*r+2532218602274671)/1,562949953421312*d/1),h+81,true⟩
private def t212 (r d h : ℕ) : Loan Slot := ⟨.w71,((1688849860263936*r+7596655806824014)/1,1688849860263936*d/1),h+81,false⟩
private def t213 (r d h : ℕ) : Loan Slot := ⟨.w91,((72057594037927936*r+324123981091157963)/1,72057594037927936*d/1),h+82,false⟩
private def t214 (r d h : ℕ) : Loan Slot := ⟨.w4543,((11132555231232*r+50075612007873)/1,11132555231232*d/1),h+74,false⟩
private def t215 (r d h : ℕ) : Loan Slot := ⟨.w22,((173133498956120064*r+778775917946443139)/1,173133498956120064*d/1),h+68,true⟩
private def t216 (r d h : ℕ) : Loan Slot := ⟨.w83,((40532396646334464*r+182319739363776354)/1,40532396646334464*d/1),h+78,false⟩
private def t217 (r d h : ℕ) : Loan Slot := ⟨.w0,((60798594969501696*r+273479609045664525)/1,60798594969501696*d/1),h+76,true⟩
private def t218 (r d h : ℕ) : Loan Slot := ⟨.w9,((6755399441055744*r+30386623227296058)/1,6755399441055744*d/1),h+78,false⟩
private def t219 (r d h : ℕ) : Loan Slot := ⟨.w2020,((6755399441055744*r+30386623227296059)/1,6755399441055744*d/1),h+80,true⟩
private def t220 (r d h : ℕ) : Loan Slot := ⟨.w140,((52776558133248*r+237395493963250)/1,52776558133248*d/1),h+75,false⟩
private def t221 (r d h : ℕ) : Loan Slot := ⟨.w628,((52776558133248*r+237395493963250)/1,52776558133248*d/1),h+80,false⟩
private def t222 (r d h : ℕ) : Loan Slot := ⟨.w0,((162129586585337856*r+729278957455105418)/1,162129586585337856*d/1),h+79,true⟩
private def t223 (r d h : ℕ) : Loan Slot := ⟨.w502,((39582418599936*r+178046620472437)/1,39582418599936*d/1),h+75,false⟩
private def t224 (r d h : ℕ) : Loan Slot := ⟨.w9,((25649407252758528*r+115374210066139724)/1,25649407252758528*d/1),h+72,false⟩
private def t225 (r d h : ℕ) : Loan Slot := ⟨.w398,((18014398509481984*r+81030995272789497)/1,18014398509481984*d/1),h+82,false⟩
private def t226 (r d h : ℕ) : Loan Slot := ⟨.w11177,((1099511627776*r+4945739457567)/1,1099511627776*d/1),h+70,true⟩
private def t227 (r d h : ℕ) : Loan Slot := ⟨.w11178,((1099511627776*r+4945739457567)/1,1099511627776*d/1),h+70,false⟩
private def t228 (r d h : ℕ) : Loan Slot := ⟨.w222,((5066549580791808*r+22789967420472043)/1,5066549580791808*d/1),h+74,false⟩
private def t229 (r d h : ℕ) : Loan Slot := ⟨.w0,((1125899906842624*r+5064437204549334)/1,1125899906842624*d/1),h+75,true⟩
private def t230 (r d h : ℕ) : Loan Slot := ⟨.w87,((40532396646334464*r+182319739363776056)/1,40532396646334464*d/1),h+79,true⟩
private def t231 (r d h : ℕ) : Loan Slot := ⟨.w82,((54043195528445952*r+243092985818368073)/1,54043195528445952*d/1),h+81,false⟩
private def t232 (r d h : ℕ) : Loan Slot := ⟨.w37,((1068725302198272*r+4807258752755821)/1,1068725302198272*d/1),h+74,true⟩
private def t233 (r d h : ℕ) : Loan Slot := ⟨.w9,((5066549580791808*r+22789967420472042)/1,5066549580791808*d/1),h+76,true⟩
private def t234 (r d h : ℕ) : Loan Slot := ⟨.w48,((4503599627370496*r+20257748818197370)/1,4503599627370496*d/1),h+79,true⟩
private def t235 (r d h : ℕ) : Loan Slot := ⟨.w170,((450868486864896*r+2028062286318862)/1,450868486864896*d/1),h+66,false⟩
private def t236 (r d h : ℕ) : Loan Slot := ⟨.w9,((40532396646334464*r+182319739363776348)/1,40532396646334464*d/1),h+79,false⟩
private def t237 (r d h : ℕ) : Loan Slot := ⟨.w3,((3377699720527872*r+15193311613648029)/1,3377699720527872*d/1),h+79,false⟩
private def t238 (r d h : ℕ) : Loan Slot := ⟨.w518,((8796093022208*r+39565915660541)/1,8796093022208*d/1),h+73,false⟩
private def t239 (r d h : ℕ) : Loan Slot := ⟨.w585,((4174708211712*r+18778354502952)/1,4174708211712*d/1),h+56,true⟩
private def t240 (r d h : ℕ) : Loan Slot := ⟨.w321,((2849934139195392*r+12819356674015524)/1,2849934139195392*d/1),h+71,false⟩
private def t241 (r d h : ℕ) : Loan Slot := ⟨.w427,((2028908190892032*r+9126280288434880)/1,2028908190892032*d/1),h+62,false⟩
private def t242 (r d h : ℕ) : Loan Slot := ⟨.w57,((587068342272*r+2640706101977)/1,587068342272*d/1),h+54,false⟩
private def t243 (r d h : ℕ) : Loan Slot := ⟨.w219,((422212465065984*r+1899163951706002)/1,422212465065984*d/1),h+78,true⟩
private def t244 (r d h : ℕ) : Loan Slot := ⟨.w4319,((422212465065984*r+1899163951706002)/1,422212465065984*d/1),h+77,false⟩
private def t245 (r d h : ℕ) : Loan Slot := ⟨.w83,((562949953421312*r+2532218602274671)/1,562949953421312*d/1),h+75,true⟩
private def t246 (r d h : ℕ) : Loan Slot := ⟨.w398,((712483534798848*r+3204839168503881)/1,712483534798848*d/1),h+71,false⟩
private def t247 (r d h : ℕ) : Loan Slot := ⟨.w22,((30399297484750848*r+136739804522832267)/1,30399297484750848*d/1),h+75,false⟩
private def t248 (r d h : ℕ) : Loan Slot := ⟨.w1349,((356241767399424*r+1602419584251940)/1,356241767399424*d/1),h+73,true⟩
private def t249 (r d h : ℕ) : Loan Slot := ⟨.w9,((12173449145352192*r+54757681730609262)/1,12173449145352192*d/1),h+63,false⟩
private def t250 (r d h : ℕ) : Loan Slot := ⟨.w1024,((1125899906842624*r+5064437204549343)/1,1125899906842624*d/1),h+82,false⟩
private def t251 (r d h : ℕ) : Loan Slot := ⟨.w10,((70368744177664*r+316527325284333)/1,70368744177664*d/1),h+81,true⟩
private def t252 (r d h : ℕ) : Loan Slot := ⟨.w82,((51298814505517056*r+230748420132279447)/1,51298814505517056*d/1),h+73,false⟩
private def t253 (r d h : ℕ) : Loan Slot := ⟨.w57,((5699868278390784*r+25638713348031049)/1,5699868278390784*d/1),h+72,false⟩
private def t254 (r d h : ℕ) : Loan Slot := ⟨.w9,((949978046398464*r+4273118891338508)/1,949978046398464*d/1),h+72,false⟩
private def t255 (r d h : ℕ) : Loan Slot := ⟨.w260,((9007199254740992*r+40515497636394746)/1,9007199254740992*d/1),h+81,true⟩
private def t256 (r d h : ℕ) : Loan Slot := ⟨.w87,((54043195528445952*r+243092985818368466)/1,54043195528445952*d/1),h+81,true⟩
private def t257 (r d h : ℕ) : Loan Slot := ⟨.w3,((1266637395197952*r+5697491855118011)/1,1266637395197952*d/1),h+76,false⟩
private def t258 (r d h : ℕ) : Loan Slot := ⟨.w83,((68398419340689408*r+307664560176372598)/1,68398419340689408*d/1),h+74,false⟩
private def t259 (r d h : ℕ) : Loan Slot := ⟨.w9,((45598946227126272*r+205109706784248386)/1,45598946227126272*d/1),h+76,false⟩
private def t260 (r d h : ℕ) : Loan Slot := ⟨.w86,((48693796581408768*r+219030726922437119)/1,48693796581408768*d/1),h+65,true⟩
private def t261 (r d h : ℕ) : Loan Slot := ⟨.w98,((9007199254740992*r+40515497636394748)/1,9007199254740992*d/1),h+82,false⟩
private def t262 (r d h : ℕ) : Loan Slot := ⟨.w57,((34199209670344704*r+153832280088186299)/1,34199209670344704*d/1),h+73,false⟩
private def t263 (r d h : ℕ) : Loan Slot := ⟨.w206,((2137450604396544*r+9614517505511643)/1,2137450604396544*d/1),h+71,true⟩
private def t264 (r d h : ℕ) : Loan Slot := ⟨.w585,((20266198323167232*r+91159869681888184)/1,20266198323167232*d/1),h+73,false⟩
private def t265 (r d h : ℕ) : Loan Slot := ⟨.w18,((253613523861504*r+1140785036054360)/1,253613523861504*d/1),h+64,true⟩
private def t266 (r d h : ℕ) : Loan Slot := ⟨.w4,((281474976710656*r+1266109301137335)/1,281474976710656*d/1),h+82,false⟩
private def t267 (r d h : ℕ) : Loan Slot := ⟨.w60,((18014398509481984*r+81030995272789492)/1,18014398509481984*d/1),h+80,false⟩
private def t268 (r d h : ℕ) : Loan Slot := ⟨.w337,((13510798882111488*r+60773246454592113)/1,13510798882111488*d/1),h+80,false⟩
private def t269 (r d h : ℕ) : Loan Slot := ⟨.w9,((4809263859892224*r+21632664387401196)/1,4809263859892224*d/1),h+68,false⟩
private def t270 (r d h : ℕ) : Loan Slot := ⟨.w83,((102597629011034112*r+461496840264558854)/1,102597629011034112*d/1),h+73,true⟩
private def t271 (r d h : ℕ) : Loan Slot := ⟨.w9,((28855583159353344*r+129795986324407188)/1,28855583159353344*d/1),h+69,false⟩
private def t272 (r d h : ℕ) : Loan Slot := ⟨.w20,((5699868278390784*r+25638713348031049)/1,5699868278390784*d/1),h+72,false⟩
private def t273 (r d h : ℕ) : Loan Slot := ⟨.w174,((211106232532992*r+949581975853001)/1,211106232532992*d/1),h+68,true⟩
private def t274 (r d h : ℕ) : Loan Slot := ⟨.w4615,((9393093476352*r+42251297631642)/1,9393093476352*d/1),h+68,false⟩
private def t275 (r d h : ℕ) : Loan Slot := ⟨.w867,((5410421842378752*r+24336747435826348)/1,5410421842378752*d/1),h+68,false⟩
private def t276 (r d h : ℕ) : Loan Slot := ⟨.w487,((4174708211712*r+18778354502952)/1,4174708211712*d/1),h+70,false⟩
private def t277 (r d h : ℕ) : Loan Slot := ⟨.w22,((54043195528445952*r+243092985818368471)/1,54043195528445952*d/1),h+79,true⟩
private def t278 (r d h : ℕ) : Loan Slot := ⟨.w22,((18014398509481984*r+81030995272789490)/1,18014398509481984*d/1),h+79,true⟩
private def t279 (r d h : ℕ) : Loan Slot := ⟨.w9,((18260173718028288*r+82136522595913925)/1,18260173718028288*d/1),h+62,false⟩
private def t280 (r d h : ℕ) : Loan Slot := ⟨.w91,((6755399441055744*r+30386623227296057)/1,6755399441055744*d/1),h+77,false⟩
private def t281 (r d h : ℕ) : Loan Slot := ⟨.w354,((14427791579676672*r+64897993162203594)/1,14427791579676672*d/1),h+68,false⟩
private def t282 (r d h : ℕ) : Loan Slot := ⟨.w9,((40532396646334464*r+182319739363776354)/1,40532396646334464*d/1),h+79,false⟩
private def t283 (r d h : ℕ) : Loan Slot := ⟨.w22,((91197892454252544*r+410219413568496795)/1,91197892454252544*d/1),h+75,true⟩
private def t284 (r d h : ℕ) : Loan Slot := ⟨.w374,((801543976648704*r+3605444064566865)/1,801543976648704*d/1),h+63,false⟩
private def t285 (r d h : ℕ) : Loan Slot := ⟨.w48,((38474110879137792*r+173061315099209588)/1,38474110879137792*d/1),h+71,false⟩
private def t286 (r d h : ℕ) : Loan Slot := ⟨.w4004,((22265110462464*r+100151224015746)/1,22265110462464*d/1),h+74,false⟩
private def t287 (r d h : ℕ) : Loan Slot := ⟨.w3703,((7925422620672*r+35649532376697)/1,7925422620672*d/1),h+58,false⟩
private def t288 (r d h : ℕ) : Loan Slot := ⟨.w342,((534362651099136*r+2403629376377911)/1,534362651099136*d/1),h+73,false⟩
private def t289 (r d h : ℕ) : Loan Slot := ⟨.w9,((6412351813189632*r+28843552516534930)/1,6412351813189632*d/1),h+70,false⟩
private def t290 (r d h : ℕ) : Loan Slot := ⟨.w909,((178120883699712*r+801209792125970)/1,178120883699712*d/1),h+74,false⟩
private def t291 (r d h : ℕ) : Loan Slot := ⟨.w57,((1125899906842624*r+5064437204549349)/1,1125899906842624*d/1),h+76,true⟩
private def t292 (r d h : ℕ) : Loan Slot := ⟨.w497,((316659348799488*r+1424372963779503)/1,316659348799488*d/1),h+76,true⟩
private def t293 (r d h : ℕ) : Loan Slot := ⟨.w554,((633318697598976*r+2848745927559005)/1,633318697598976*d/1),h+71,true⟩
private def t294 (r d h : ℕ) : Loan Slot := ⟨.w500,((105553116266496*r+474790987926500)/1,105553116266496*d/1),h+77,false⟩
private def t295 (r d h : ℕ) : Loan Slot := ⟨.w20,((12824703626379264*r+57687105033069862)/1,12824703626379264*d/1),h+70,false⟩
private def t296 (r d h : ℕ) : Loan Slot := ⟨.w20,((57711166318706688*r+259591972648814379)/1,57711166318706688*d/1),h+69,false⟩
private def t297 (r d h : ℕ) : Loan Slot := ⟨.w354,((27021597764222976*r+121546492909184233)/1,27021597764222976*d/1),h+80,true⟩
private def t298 (r d h : ℕ) : Loan Slot := ⟨.w82,((20266198323167232*r+91159869681888172)/1,20266198323167232*d/1),h+78,false⟩
private def t299 (r d h : ℕ) : Loan Slot := ⟨.w22,((30399297484750848*r+136739804522832258)/1,30399297484750848*d/1),h+75,true⟩
private def t300 (r d h : ℕ) : Loan Slot := ⟨.w87,((10133099161583616*r+45579934840944088)/1,10133099161583616*d/1),h+77,true⟩
private def t301 (r d h : ℕ) : Loan Slot := ⟨.w228,((3298534883328*r+14837218372703)/1,3298534883328*d/1),h+75,false⟩
private def t302 (r d h : ℕ) : Loan Slot := ⟨.w174,((72057594037927936*r+324123981091157963)/1,72057594037927936*d/1),h+78,false⟩
private def t303 (r d h : ℕ) : Loan Slot := ⟨.w60,((57711166318706688*r+259591972648814380)/1,57711166318706688*d/1),h+69,false⟩
private def t304 (r d h : ℕ) : Loan Slot := ⟨.w39,((140737488355328*r+633054650568668)/1,140737488355328*d/1),h+81,false⟩
private def t305 (r d h : ℕ) : Loan Slot := ⟨.w1325,((1236950581248*r+5563956889763)/1,1236950581248*d/1),h+72,false⟩
private def t306 (r d h : ℕ) : Loan Slot := ⟨.w27,((3799912185593856*r+17092475565354033)/1,3799912185593856*d/1),h+76,false⟩
private def t307 (r d h : ℕ) : Loan Slot := ⟨.w2133,((2251799813685248*r+10128874409098686)/1,2251799813685248*d/1),h+81,true⟩
private def t308 (r d h : ℕ) : Loan Slot := ⟨.w54,((38474110879137792*r+173061315099209586)/1,38474110879137792*d/1),h+71,false⟩
private def t309 (r d h : ℕ) : Loan Slot := ⟨.w27,((3249918613389312*r+14618536370220032)/1,3249918613389312*d/1),h+52,false⟩
private def t310 (r d h : ℕ) : Loan Slot := ⟨.w458,((267181325549568*r+1201814688188955)/1,267181325549568*d/1),h+73,true⟩
private def t311 (r d h : ℕ) : Loan Slot := ⟨.w222,((2533274790395904*r+11394983710236023)/1,2533274790395904*d/1),h+73,true⟩
private def t312 (r d h : ℕ) : Loan Slot := ⟨.w4711,((17592186044416*r+79131831321083)/1,17592186044416*d/1),h+67,true⟩
private def t313 (r d h : ℕ) : Loan Slot := ⟨.w585,((18014398509481984*r+81030995272789482)/1,18014398509481984*d/1),h+76,false⟩
private def t314 (r d h : ℕ) : Loan Slot := ⟨.w206,((1688849860263936*r+7596655806824014)/1,1688849860263936*d/1),h+77,false⟩
private def t315 (r d h : ℕ) : Loan Slot := ⟨.w22,((108086391056891904*r+486185971636736946)/1,108086391056891904*d/1),h+80,false⟩
private def t316 (r d h : ℕ) : Loan Slot := ⟨.w20,((40532396646334464*r+182319739363776368)/1,40532396646334464*d/1),h+78,false⟩
private def t317 (r d h : ℕ) : Loan Slot := ⟨.w120,((949978046398464*r+4273118891338508)/1,949978046398464*d/1),h+77,true⟩
private def t318 (r d h : ℕ) : Loan Slot := ⟨.w997,((1266637395197952*r+5697491855118011)/1,1266637395197952*d/1),h+79,false⟩
private def t319 (r d h : ℕ) : Loan Slot := ⟨.w92,((5699868278390784*r+25638713348031046)/1,5699868278390784*d/1),h+75,false⟩
private def t320 (r d h : ℕ) : Loan Slot := ⟨.w1713,((2533274790395904*r+11394983710236014)/1,2533274790395904*d/1),h+73,false⟩
private def t321 (r d h : ℕ) : Loan Slot := ⟨.w83,((34199209670344704*r+153832280088186298)/1,34199209670344704*d/1),h+73,false⟩
private def t322 (r d h : ℕ) : Loan Slot := ⟨.w9,((17099604835172352*r+76916140044093150)/1,17099604835172352*d/1),h+73,false⟩
private def t323 (r d h : ℕ) : Loan Slot := ⟨.w87,((17592186044416*r+79131831321083)/1,17592186044416*d/1),h+71,false⟩
private def t324 (r d h : ℕ) : Loan Slot := ⟨.w458,((17592186044416*r+79131831321083)/1,17592186044416*d/1),h+77,false⟩
private def t325 (r d h : ℕ) : Loan Slot := ⟨.w14,((949978046398464*r+4273118891338506)/1,949978046398464*d/1),h+73,true⟩
private def t326 (r d h : ℕ) : Loan Slot := ⟨.w34,((844424930131968*r+3798327903412006)/1,844424930131968*d/1),h+77,false⟩
private def t327 (r d h : ℕ) : Loan Slot := ⟨.w252,((844424930131968*r+3798327903412006)/1,844424930131968*d/1),h+79,true⟩
private def t328 (r d h : ℕ) : Loan Slot := ⟨.w0,((15199648742375424*r+68369902261416122)/1,15199648742375424*d/1),h+74,false⟩
private def t329 (r d h : ℕ) : Loan Slot := ⟨.w427,((45598946227126272*r+205109706784248398)/1,45598946227126272*d/1),h+76,false⟩
private def t330 (r d h : ℕ) : Loan Slot := ⟨.w87,((3799912185593856*r+17092475565354034)/1,3799912185593856*d/1),h+74,false⟩
private def t331 (r d h : ℕ) : Loan Slot := ⟨.w57,((27021597764222976*r+121546492909184245)/1,27021597764222976*d/1),h+79,false⟩
private def t332 (r d h : ℕ) : Loan Slot := ⟨.w83,((1803473947459584*r+8112249145275448)/1,1803473947459584*d/1),h+64,false⟩
private def t333 (r d h : ℕ) : Loan Slot := ⟨.w57,((2533274790395904*r+11394983710236021)/1,2533274790395904*d/1),h+74,false⟩
private def t334 (r d h : ℕ) : Loan Slot := ⟨.w174,((1424967069597696*r+6409678337007762)/1,1424967069597696*d/1),h+66,false⟩
private def t335 (r d h : ℕ) : Loan Slot := ⟨.w3426,((19791209299968*r+89023310236218)/1,19791209299968*d/1),h+73,false⟩
private def t336 (r d h : ℕ) : Loan Slot := ⟨.w337,((20266198323167232*r+91159869681888180)/1,20266198323167232*d/1),h+79,false⟩
private def t337 (r d h : ℕ) : Loan Slot := ⟨.w107,((1688849860263936*r+7596655806824014)/1,1688849860263936*d/1),h+78,false⟩
private def t338 (r d h : ℕ) : Loan Slot := ⟨.w129,((562949953421312*r+2532218602274671)/1,562949953421312*d/1),h+82,false⟩
private def t339 (r d h : ℕ) : Loan Slot := ⟨.w3,((1521681143169024*r+6844710216326160)/1,1521681143169024*d/1),h+62,false⟩
private def t340 (r d h : ℕ) : Loan Slot := ⟨.w54,((3377699720527872*r+15193311613648030)/1,3377699720527872*d/1),h+77,false⟩
private def t341 (r d h : ℕ) : Loan Slot := ⟨.w321,((45598946227126272*r+205109706784248398)/1,45598946227126272*d/1),h+75,false⟩
private def t342 (r d h : ℕ) : Loan Slot := ⟨.w722,((140737488355328*r+633054650568667)/1,140737488355328*d/1),h+79,false⟩
private def t343 (r d h : ℕ) : Loan Slot := ⟨.w83,((18014398509481984*r+81030995272789491)/1,18014398509481984*d/1),h+80,false⟩
private def t344 (r d h : ℕ) : Loan Slot := ⟨.w20,((91197892454252544*r+410219413568496797)/1,91197892454252544*d/1),h+76,false⟩
private def t345 (r d h : ℕ) : Loan Slot := ⟨.w9,((51298814505517056*r+230748420132279448)/1,51298814505517056*d/1),h+73,false⟩
private def t346 (r d h : ℕ) : Loan Slot := ⟨.w246,((211106232532992*r+949581975853001)/1,211106232532992*d/1),h+77,false⟩
private def t347 (r d h : ℕ) : Loan Slot := ⟨.w14,((20266198323167232*r+91159869681888173)/1,20266198323167232*d/1),h+79,false⟩
private def t348 (r d h : ℕ) : Loan Slot := ⟨.w83,((12824703626379264*r+57687105033069862)/1,12824703626379264*d/1),h+70,false⟩
private def t349 (r d h : ℕ) : Loan Slot := ⟨.w979,((356241767399424*r+1602419584251940)/1,356241767399424*d/1),h+64,true⟩
private def t350 (r d h : ℕ) : Loan Slot := ⟨.w20,((20266198323167232*r+91159869681888176)/1,20266198323167232*d/1),h+77,false⟩
private def t351 (r d h : ℕ) : Loan Slot := ⟨.w225,((844424930131968*r+3798327903412007)/1,844424930131968*d/1),h+81,true⟩
private def t352 (r d h : ℕ) : Loan Slot := ⟨.w87,((13510798882111488*r+60773246454592117)/1,13510798882111488*d/1),h+79,true⟩
private def t353 (r d h : ℕ) : Loan Slot := ⟨.w86,((40532396646334464*r+182319739363776353)/1,40532396646334464*d/1),h+79,false⟩
private def t354 (r d h : ℕ) : Loan Slot := ⟨.w82,((237494511599616*r+1068279722834627)/1,237494511599616*d/1),h+70,false⟩
private def t355 (r d h : ℕ) : Loan Slot := ⟨.w3552,((1565515579392*r+7041882938607)/1,1565515579392*d/1),h+64,true⟩
private def t356 (r d h : ℕ) : Loan Slot := ⟨.w22,((11399736556781568*r+51277426696062103)/1,11399736556781568*d/1),h+72,true⟩
private def t357 (r d h : ℕ) : Loan Slot := ⟨.w57,((1068725302198272*r+4807258752755821)/1,1068725302198272*d/1),h+68,false⟩
private def t358 (r d h : ℕ) : Loan Slot := ⟨.w57,((81064793292668928*r+364639478727552704)/1,81064793292668928*d/1),h+79,false⟩
private def t359 (r d h : ℕ) : Loan Slot := ⟨.w5089,((2229025112064*r+10026430980946)/1,2229025112064*d/1),h+52,true⟩
private def t360 (r d h : ℕ) : Loan Slot := ⟨.w32,((844424930131968*r+3798327903412006)/1,844424930131968*d/1),h+80,true⟩
private def t361 (r d h : ℕ) : Loan Slot := ⟨.w499,((2282521714753536*r+10267065324489240)/1,2282521714753536*d/1),h+62,true⟩
private def t362 (r d h : ℕ) : Loan Slot := ⟨.w0,((64925062108545024*r+292040969229916178)/1,64925062108545024*d/1),h+65,true⟩
private def t363 (r d h : ℕ) : Loan Slot := ⟨.w20,((4809263859892224*r+21632664387401197)/1,4809263859892224*d/1),h+67,false⟩
private def t364 (r d h : ℕ) : Loan Slot := ⟨.w304,((1202315964973056*r+5408166096850299)/1,1202315964973056*d/1),h+70,false⟩
private def t365 (r d h : ℕ) : Loan Slot := ⟨.w3,((2251799813685248*r+10128874409098686)/1,2251799813685248*d/1),h+80,false⟩
private def t366 (r d h : ℕ) : Loan Slot := ⟨.w20,((81064793292668928*r+364639478727552710)/1,81064793292668928*d/1),h+79,false⟩
private def t367 (r d h : ℕ) : Loan Slot := ⟨.w83,((91197892454252544*r+410219413568496784)/1,91197892454252544*d/1),h+76,false⟩
private def t368 (r d h : ℕ) : Loan Slot := ⟨.w83,((3206175906594816*r+14421776258267465)/1,3206175906594816*d/1),h+68,true⟩
private def t369 (r d h : ℕ) : Loan Slot := ⟨.w195,((79164837199872*r+356093240944875)/1,79164837199872*d/1),h+75,false⟩
private def t370 (r d h : ℕ) : Loan Slot := ⟨.w23,((1266637395197952*r+5697491855118008)/1,1266637395197952*d/1),h+77,true⟩
private def t371 (r d h : ℕ) : Loan Slot := ⟨.w0,((121597189939003392*r+546959218091329106)/1,121597189939003392*d/1),h+77,true⟩
private def t372 (r d h : ℕ) : Loan Slot := ⟨.w21,((169075682574336*r+760523357369573)/1,169075682574336*d/1),h+68,false⟩
private def t373 (r d h : ℕ) : Loan Slot := ⟨.w5894,((169075682574336*r+760523357369573)/1,169075682574336*d/1),h+60,true⟩
private def t374 (r d h : ℕ) : Loan Slot := ⟨.w108,((712483534798848*r+3204839168503881)/1,712483534798848*d/1),h+75,false⟩
private def t375 (r d h : ℕ) : Loan Slot := ⟨.w10237,((79164837199872*r+356093240944873)/1,79164837199872*d/1),h+69,true⟩
private def t376 (r d h : ℕ) : Loan Slot := ⟨.w20,((36028797018963968*r+162061990545578981)/1,36028797018963968*d/1),h+81,false⟩
private def t377 (r d h : ℕ) : Loan Slot := ⟨.w1236,((140737488355328*r+633054650568667)/1,140737488355328*d/1),h+72,true⟩
private def t378 (r d h : ℕ) : Loan Slot := ⟨.w585,((36028797018963968*r+162061990545578982)/1,36028797018963968*d/1),h+77,false⟩
private def t379 (r d h : ℕ) : Loan Slot := ⟨.w25,((844424930131968*r+3798327903412006)/1,844424930131968*d/1),h+80,false⟩
private def t380 (r d h : ℕ) : Loan Slot := ⟨.w86,((12173449145352192*r+54757681730609283)/1,12173449145352192*d/1),h+63,false⟩
private def t381 (r d h : ℕ) : Loan Slot := ⟨.w20,((4503599627370496*r+20257748818197371)/1,4503599627370496*d/1),h+78,false⟩
private def t382 (r d h : ℕ) : Loan Slot := ⟨.w83,((22799473113563136*r+102554853392124194)/1,22799473113563136*d/1),h+74,false⟩
private def t383 (r d h : ℕ) : Loan Slot := ⟨.w713,((150289495621632*r+676020762106287)/1,150289495621632*d/1),h+64,true⟩
private def t384 (r d h : ℕ) : Loan Slot := ⟨.w54,((40532396646334464*r+182319739363776329)/1,40532396646334464*d/1),h+79,false⟩
private def t385 (r d h : ℕ) : Loan Slot := ⟨.w60,((102597629011034112*r+461496840264558896)/1,102597629011034112*d/1),h+73,false⟩
private def t386 (r d h : ℕ) : Loan Slot := ⟨.w91,((1803473947459584*r+8112249145275449)/1,1803473947459584*d/1),h+64,false⟩
private def t387 (r d h : ℕ) : Loan Slot := ⟨.w309,((474989023199232*r+2136559445669254)/1,474989023199232*d/1),h+77,false⟩
private def t388 (r d h : ℕ) : Loan Slot := ⟨.w34,((5699868278390784*r+25638713348031049)/1,5699868278390784*d/1),h+75,false⟩
private def t389 (r d h : ℕ) : Loan Slot := ⟨.w82,((20266198323167232*r+91159869681888172)/1,20266198323167232*d/1),h+78,true⟩
private def t390 (r d h : ℕ) : Loan Slot := ⟨.w22,((112717121716224*r+507015571579715)/1,112717121716224*d/1),h+59,true⟩
private def w0 : List Pattern := [t0]
private def w1 : List Pattern := [t1,t2]
private def w2 : List Pattern := [t3,t0]
private def w3 : List Pattern := [t4,t5,t6,t7,t8]
private def w4 : List Pattern := [t3,t0,t9,t10,t11,t12,t13]
private def w5 : List Pattern := []
private def w6 : List Pattern := [t14,t15]
private def w7 : List Pattern := [t3]
private def w8 : List Pattern := [t14,t15,t16,t17,t18]
private def w9 : List Pattern := [t3,t0,t9,t10,t11,t12]
private def w10 : List Pattern := [t19]
private def w11 : List Pattern := [t1,t2,t0,t20]
private def w12 : List Pattern := [t21,t22,t23]
private def w13 : List Pattern := [t14,t15,t16,t24,t25,t26]
private def w14 : List Pattern := [t27]
private def w15 : List Pattern := [t1,t2,t28,t29]
private def w16 : List Pattern := [t4,t5,t6]
private def w17 : List Pattern := [t0,t9,t10,t30,t31]
private def w18 : List Pattern := [t14,t15,t32]
private def w19 : List Pattern := [t33,t34]
private def w20 : List Pattern := [t33,t34,t35,t36]
private def w21 : List Pattern := [t37]
private def w22 : List Pattern := [t4,t5]
private def w23 : List Pattern := [t38,t39,t40,t41,t42]
private def w24 : List Pattern := [t3,t0,t9,t10,t11,t43,t44]
private def w25 : List Pattern := [t3,t0,t9,t10,t11]
private def w26 : List Pattern := [t4,t5,t6,t7,t8,t45,t46,t47,t48]
private def w27 : List Pattern := [t1,t2,t0]
private def w28 : List Pattern := [t4,t49,t6,t42,t25]
private def w29 : List Pattern := [t3,t0,t9,t10,t30]
private def w30 : List Pattern := [t4,t5,t6,t50,t51]
private def w31 : List Pattern := [t52,t53]
private def w32 : List Pattern := [t33]
private def w33 : List Pattern := [t4,t49,t6,t7,t54]
private def w34 : List Pattern := [t3,t55]
private def w35 : List Pattern := [t4]
private def w36 : List Pattern := [t56]
private def w37 : List Pattern := [t1,t2,t28,t57]
private def w38 : List Pattern := [t38,t39,t40,t54]
private def w39 : List Pattern := [t1,t2,t0,t58]
private def w40 : List Pattern := [t33,t59]
private def w41 : List Pattern := [t38,t39,t40,t41,t60]
private def w42 : List Pattern := [t38,t39]
private def w43 : List Pattern := [t19,t61,t62]
private def w44 : List Pattern := [t4,t5,t6,t42,t25]
private def w45 : List Pattern := [t3,t0,t63]
private def w46 : List Pattern := [t4,t49,t6,t64]
private def w47 : List Pattern := [t4,t5,t6,t7,t54]
private def w48 : List Pattern := [t1,t2,t0,t9]
private def w49 : List Pattern := [t65]
private def w50 : List Pattern := [t14,t15,t16,t17]
private def w51 : List Pattern := [t3,t0,t66,t67]
private def w52 : List Pattern := [t4,t49,t6,t42]
private def w53 : List Pattern := [t68]
private def w54 : List Pattern := [t69]
private def w55 : List Pattern := [t4,t5,t6,t50]
private def w56 : List Pattern := [t21,t22,t70]
private def w57 : List Pattern := [t4,t49,t6]
private def w58 : List Pattern := [t38,t39,t40,t71]
private def w59 : List Pattern := [t72,t73]
private def w60 : List Pattern := [t3,t0,t74]
private def w61 : List Pattern := [t75]
private def w62 : List Pattern := [t3,t76]
private def w63 : List Pattern := [t77,t78]
private def w64 : List Pattern := [t79,t80]
private def w65 : List Pattern := [t38,t39,t40,t41]
private def w66 : List Pattern := [t4,t49,t6,t50]
private def w67 : List Pattern := [t14,t15,t16]
private def w68 : List Pattern := [t81]
private def w69 : List Pattern := [t82]
private def w70 : List Pattern := [t83,t84]
private def w71 : List Pattern := [t1,t2,t0,t49]
private def w72 : List Pattern := [t85]
private def w73 : List Pattern := [t86]
private def w74 : List Pattern := [t1,t2,t28,t87]
private def w75 : List Pattern := [t33,t88]
private def w76 : List Pattern := [t1,t2,t89]
private def w77 : List Pattern := [t3,t0,t20]
private def w78 : List Pattern := [t1,t2,t28,t90]
private def w79 : List Pattern := [t91]
private def w80 : List Pattern := [t1,t2,t92]
private def w81 : List Pattern := [t93,t94]
private def w82 : List Pattern := [t4,t49,t6,t50,t51]
private def w83 : List Pattern := [t77,t95]
private def w84 : List Pattern := [t96]
private def w85 : List Pattern := [t3,t76,t97]
private def w86 : List Pattern := [t3,t0,t9,t10,t11,t98]
private def w87 : List Pattern := [t4,t49,t6,t7,t8,t99]
private def w88 : List Pattern := [t100,t101]
private def w89 : List Pattern := [t3,t0,t9,t10,t102,t31]
private def w90 : List Pattern := [t3,t0,t9,t10,t11,t103,t104]
private def w91 : List Pattern := [t3,t0,t9,t105,t106]
private def w92 : List Pattern := [t14,t15,t16,t17,t18,t107]
private def w93 : List Pattern := [t108,t109]
private def w94 : List Pattern := [t110]
private def w95 : List Pattern := [t77]
private def w96 : List Pattern := [t33,t34,t35,t111,t112]
private def w97 : List Pattern := [t113,t114]
private def w98 : List Pattern := [t3,t0,t115]
private def w99 : List Pattern := [t4,t5,t116]
private def w100 : List Pattern := [t19,t117]
private def w101 : List Pattern := [t3,t0,t9,t10,t11,t103]
private def w102 : List Pattern := [t1,t2,t28,t118]
private def w103 : List Pattern := [t4,t5,t6,t119]
private def w104 : List Pattern := [t38,t39,t40,t120]
private def w105 : List Pattern := [t3,t0,t58]
private def w106 : List Pattern := [t4,t5,t6,t7,t8,t45,t46,t47,t48,t121]
private def w107 : List Pattern := [t1,t2,t28,t122]
private def w108 : List Pattern := [t3,t0,t9,t10,t11,t123,t124]
private def w109 : List Pattern := [t4,t5,t6,t7,t125]
private def w110 : List Pattern := [t79,t126]
private def w111 : List Pattern := [t83]
private def w112 : List Pattern := [t1,t2,t127]
private def w113 : List Pattern := [t128]
private def w114 : List Pattern := [t129]
private def w115 : List Pattern := [t3,t0,t9,t10,t11,t130]
private def w116 : List Pattern := [t38,t39,t131]
private def w117 : List Pattern := [t1,t2,t0,t116]
private def w118 : List Pattern := [t38,t39,t40,t132]
private def w119 : List Pattern := [t3,t0,t9,t10,t11,t123]
private def w120 : List Pattern := [t4,t49,t6,t7,t125]
private def w121 : List Pattern := [t133,t134,t135]
private def w122 : List Pattern := [t136]
private def w123 : List Pattern := [t1,t2,t0,t137]
private def w124 : List Pattern := [t4,t5,t138,t7,t125]
private def w125 : List Pattern := [t3,t0,t9]
private def w126 : List Pattern := [t139]
private def w127 : List Pattern := [t37,t140,t141]
private def w128 : List Pattern := [t1,t2,t142]
private def w129 : List Pattern := [t143]
private def w130 : List Pattern := [t144]
private def w131 : List Pattern := [t21,t22,t23,t145]
private def w132 : List Pattern := [t21,t22,t146]
private def w133 : List Pattern := [t1,t2,t147,t87]
private def w134 : List Pattern := [t14,t15,t16,t24,t148]
private def w135 : List Pattern := [t4,t49,t6,t7,t149,t150]
private def w136 : List Pattern := [t1,t2,t28,t151]
private def w137 : List Pattern := [t38,t39,t40,t41,t119]
private def w138 : List Pattern := [t152]
private def w139 : List Pattern := [t1,t2,t28,t153]
private def w140 : List Pattern := [t19,t154]
private def w141 : List Pattern := [t1,t2,t28,t153,t155,t156]
private def w142 : List Pattern := [t157]
private def w143 : List Pattern := [t65,t158,t159]
private def w144 : List Pattern := [t160]
private def w145 : List Pattern := [t38,t39,t40,t41,t64]
private def w146 : List Pattern := [t38,t39,t40,t41,t161]
private def w147 : List Pattern := [t38,t39,t40,t41,t50]
private def w148 : List Pattern := [t162,t163]
private def w149 : List Pattern := [t3,t0,t9,t10]
private def w150 : List Pattern := [t14,t15,t16,t24,t107]
private def w151 : List Pattern := [t65,t164,t165]
private def w152 : List Pattern := [t3,t166]
private def w153 : List Pattern := [t19,t167]
private def w154 : List Pattern := [t1,t2,t28,t153,t168]
private def w155 : List Pattern := [t1,t2,t28,t169]
private def w156 : List Pattern := [t170,t171,t172]
private def w157 : List Pattern := [t173,t174]
private def w158 : List Pattern := [t3,t175,t176,t177]
private def w159 : List Pattern := [t1,t2,t0,t178]
private def w160 : List Pattern := [t14,t15,t179]
private def w161 : List Pattern := [t33,t180]
private def w162 : List Pattern := [t1,t2,t28,t181]
private def w163 : List Pattern := [t1,t2,t0,t182]
private def w164 : List Pattern := [t170,t171,t183]
private def w165 : List Pattern := [t38,t39,t40,t120,t184]
private def w166 : List Pattern := [t38,t39,t40,t54,t185]
private def w167 : List Pattern := [t52,t53,t186]
private def w168 : List Pattern := [t1,t2,t28,t153,t187]
private def w169 : List Pattern := [t188]
private def w170 : List Pattern := [t1,t2,t28,t153,t189]
private def w171 : List Pattern := [t93]
private def w172 : List Pattern := [t19,t190,t191]
private def w173 : List Pattern := [t1,t2,t28,t192]
private def w174 : List Pattern := [t3,t0,t137]
private def w175 : List Pattern := [t4,t49,t6,t7,t8,t45,t46,t47,t48]
private def w176 : List Pattern := [t170,t171]
private def w177 : List Pattern := [t86,t193]
private def w178 : List Pattern := [t38,t39,t40,t194]
private def w179 : List Pattern := [t1,t2,t28,t195]
private def w180 : List Pattern := [t38,t39,t40,t196,t197]
private def w181 : List Pattern := [t1,t2,t28,t198]
private def w182 : List Pattern := [t1,t2,t28,t199]
private def w183 : List Pattern := [t79,t200]
private def w184 : List Pattern := [t1,t2,t28,t201]
private def w185 : List Pattern := [t38,t39,t40,t202]
private def w186 : List Pattern := [t3,t203]
private def w187 : List Pattern := [t1,t2,t28,t204]
private def w188 : List Pattern := [t79]
private def w189 : List Pattern := [t1,t2,t28,t153,t205]
private def w190 : List Pattern := [t1,t2,t28,t153,t206]
private def w191 : List Pattern := [t52,t53,t207]
private def w192 : List Pattern := [t1,t2,t28,t153,t208]
private def w193 : List Pattern := [t1,t2,t28,t209]
private def w194 : List Pattern := [t4,t5,t6,t63]
private def w195 : List Pattern := [t1,t2,t147,t153,t208]
private def w196 : List Pattern := [t1,t2,t28,t210]
private def w197 : List Pattern := [t1,t2,t28,t211]
private def w198 : List Pattern := [t1,t2,t28,t212]
private def w199 : List Pattern := [t1,t2,t147,t181]
private def w200 : List Pattern := [t213]
private def w201 : List Pattern := [t1,t2,t147,t214]
private def w202 : List Pattern := [t215]
private def w203 : List Pattern := [t216]
private def w204 : List Pattern := [t4,t5,t6,t7,t71]
private def w205 : List Pattern := [t1,t2,t28,t217]
private def w206 : List Pattern := [t1,t2,t28,t218]
private def w207 : List Pattern := [t38,t39,t40,t196]
private def w208 : List Pattern := [t3,t219]
private def w209 : List Pattern := [t1,t2,t28,t220]
private def w210 : List Pattern := [t4,t49,t6,t7,t71]
private def w211 : List Pattern := [t1,t2,t28,t153,t221]
private def w212 : List Pattern := [t3,t0,t20,t222]
private def w213 : List Pattern := [t170,t171,t183,t223]
private def w214 : List Pattern := [t33,t224]
private def w215 : List Pattern := [t1,t2,t28,t153,t155,t225]
private def w216 : List Pattern := [t226,t227]
private def w217 : List Pattern := [t170,t171,t183,t228]
private def w218 : List Pattern := [t4,t49,t6,t7,t229,t230,t231]
private def w219 : List Pattern := [t65,t232,t233]
private def w220 : List Pattern := [t1,t2,t147,t118]
private def w221 : List Pattern := [t234]
private def w222 : List Pattern := [t1,t2,t147,t153,t155,t156]
private def w223 : List Pattern := [t235]
private def w224 : List Pattern := [t38,t236,t40,t196,t197]
private def w225 : List Pattern := [t1,t2,t0,t237]
private def w226 : List Pattern := [t4,t49,t6,t7,t8,t45,t46,t47,t48,t121]
private def w227 : List Pattern := [t1,t2,t147,t153,t155,t238]
private def w228 : List Pattern := [t1,t2,t239]
private def w229 : List Pattern := [t1,t2,t28,t214]
private def w230 : List Pattern := [t38,t39,t240]
private def w231 : List Pattern := [t241]
private def w232 : List Pattern := [t4,t49,t6,t7,t8,t242,t243,t244]
private def w233 : List Pattern := [t38,t39,t40]
private def w234 : List Pattern := [t1,t2,t28,t245]
private def w235 : List Pattern := [t133,t246,t247,t248]
private def w236 : List Pattern := [t38,t39,t40,t120,t249]
private def w237 : List Pattern := [t79,t250]
private def w238 : List Pattern := [t162,t163,t251]
private def w239 : List Pattern := [t1,t2,t0,t252]
private def w240 : List Pattern := [t1,t2,t0,t253]
private def w241 : List Pattern := [t33,t254]
private def w242 : List Pattern := [t1,t2,t28]
private def w243 : List Pattern := [t1,t2,t28,t255]
private def w244 : List Pattern := [t1,t2,t147,t169]
private def w245 : List Pattern := [t162,t163,t256]
private def w246 : List Pattern := [t3,t0,t9,t10,t11,t12,t257]
private def w247 : List Pattern := [t133]
private def w248 : List Pattern := [t1,t2,t28,t258]
private def w249 : List Pattern := [t170,t259,t260]
private def w250 : List Pattern := [t1,t2,t28,t153,t155,t261]
private def w251 : List Pattern := [t14,t15,t262]
private def w252 : List Pattern := [t1,t2,t147,t198]
private def w253 : List Pattern := [t38,t39,t40,t41,t263]
private def w254 : List Pattern := [t1,t2,t28,t153,t155,t264]
private def w255 : List Pattern := [t27,t265]
private def w256 : List Pattern := [t4,t49,t6,t60]
private def w257 : List Pattern := [t1,t2,t266]
private def w258 : List Pattern := [t1,t2,t28,t267]
private def w259 : List Pattern := [t19,t268]
private def w260 : List Pattern := [t65,t269,t270]
private def w261 : List Pattern := [t1,t2,t0,t271]
private def w262 : List Pattern := [t272]
private def w263 : List Pattern := [t38,t39,t40,t273]
private def w264 : List Pattern := [t1,t2,t147,t122]
private def w265 : List Pattern := [t1,t2,t0,t274]
private def w266 : List Pattern := [t83,t84,t275]
private def w267 : List Pattern := [t1,t2,t28,t276]
private def w268 : List Pattern := [t277]
private def w269 : List Pattern := [t1,t2,t278]
private def w270 : List Pattern := [t1,t2,t0,t279]
private def w271 : List Pattern := [t170,t171,t280,t223]
private def w272 : List Pattern := [t1,t2,t281]
private def w273 : List Pattern := [t1,t2,t0,t66]
private def w274 : List Pattern := [t3,t282]
private def w275 : List Pattern := [t1,t2,t0,t283]
private def w276 : List Pattern := [t113,t114,t284]
private def w277 : List Pattern := [t38,t39,t40,t41,t285]
private def w278 : List Pattern := [t1,t2,t147,t286]
private def w279 : List Pattern := [t38,t39,t40,t202,t287]
private def w280 : List Pattern := [t1,t2,t28,t153,t288]
private def w281 : List Pattern := [t162,t163,t289]
private def w282 : List Pattern := [t1,t2,t147,t290]
private def w283 : List Pattern := [t38,t39,t40,t291,t292]
private def w284 : List Pattern := [t1,t2,t28,t293]
private def w285 : List Pattern := [t1,t2,t294]
private def w286 : List Pattern := [t1,t2,t28,t153,t155]
private def w287 : List Pattern := [t38,t39,t40,t41,t295]
private def w288 : List Pattern := [t3,t175,t176]
private def w289 : List Pattern := [t296]
private def w290 : List Pattern := [t1,t2,t297]
private def w291 : List Pattern := [t170,t171,t280,t298]
private def w292 : List Pattern := [t19,t299]
private def w293 : List Pattern := [t1,t2,t300]
private def w294 : List Pattern := [t38,t39,t40,t301]
private def w295 : List Pattern := [t302]
private def w296 : List Pattern := [t1,t2,t28,t303]
private def w297 : List Pattern := [t170,t259]
private def w298 : List Pattern := [t38,t39,t40,t304]
private def w299 : List Pattern := [t1,t2,t28,t305]
private def w300 : List Pattern := [t306]
private def w301 : List Pattern := [t1,t2,t0,t307]
private def w302 : List Pattern := [t308]
private def w303 : List Pattern := [t14,t15,t309]
private def w304 : List Pattern := [t1,t2,t147,t209]
private def w305 : List Pattern := [t79,t126,t310]
private def w306 : List Pattern := [t1,t2,t28,t153,t155,t311]
private def w307 : List Pattern := [t1,t2,t28,t286]
private def w308 : List Pattern := [t77,t95,t312]
private def w309 : List Pattern := [t19,t313]
private def w310 : List Pattern := [t1,t2,t28,t314]
private def w311 : List Pattern := [t315]
private def w312 : List Pattern := [t1,t2,t28,t153,t316]
private def w313 : List Pattern := [t317]
private def w314 : List Pattern := [t1,t2,t147,t195]
private def w315 : List Pattern := [t318]
private def w316 : List Pattern := [t319]
private def w317 : List Pattern := [t38]
private def w318 : List Pattern := [t38,t39,t40,t196,t197,t320]
private def w319 : List Pattern := [t1,t2,t0,t321]
private def w320 : List Pattern := [t38,t39,t40,t41,t322]
private def w321 : List Pattern := [t323,t324]
private def w322 : List Pattern := [t38,t39,t40,t120,t325]
private def w323 : List Pattern := [t326,t327,t328]
private def w324 : List Pattern := [t329]
private def w325 : List Pattern := [t3,t175]
private def w326 : List Pattern := [t1,t2,t147,t330]
private def w327 : List Pattern := [t1,t2,t147,t153,t155]
private def w328 : List Pattern := [t1,t2,t147,t153,t331]
private def w329 : List Pattern := [t65,t332]
private def w330 : List Pattern := [t333]
private def w331 : List Pattern := [t334]
private def w332 : List Pattern := [t1,t2,t28,t335]
private def w333 : List Pattern := [t1,t2,t28,t336]
private def w334 : List Pattern := [t337]
private def w335 : List Pattern := [t38,t39,t40,t338]
private def w336 : List Pattern := [t14,t15,t339]
private def w337 : List Pattern := [t38,t39,t40,t125]
private def w338 : List Pattern := [t1,t2,t28,t153,t340]
private def w339 : List Pattern := [t3,t341]
private def w340 : List Pattern := [t342]
private def w341 : List Pattern := [t38,t39,t40,t41,t343]
private def w342 : List Pattern := [t82,t344]
private def w343 : List Pattern := [t3,t345]
private def w344 : List Pattern := [t1,t2,t147,t346]
private def w345 : List Pattern := [t347]
private def w346 : List Pattern := [t38,t39,t40,t41,t348]
private def w347 : List Pattern := [t162]
private def w348 : List Pattern := [t93,t349]
private def w349 : List Pattern := [t1,t2,t147,t153,t205]
private def w350 : List Pattern := [t1,t2,t350]
private def w351 : List Pattern := [t1,t2,t0,t351]
private def w352 : List Pattern := [t352]
private def w353 : List Pattern := [t1,t2,t0,t353]
private def w354 : List Pattern := [t1,t2,t147,t305]
private def w355 : List Pattern := [t1,t2,t354]
private def w356 : List Pattern := [t38,t39,t40,t54,t355]
private def w357 : List Pattern := [t1,t2,t147,t153,t168]
private def w358 : List Pattern := [t1,t2,t28,t153,t356]
private def w359 : List Pattern := [t1,t2,t147,t153,t206]
private def w360 : List Pattern := [t357]
private def w361 : List Pattern := [t1,t2,t358]
private def w362 : List Pattern := [t14,t15,t359]
private def w363 : List Pattern := [t360]
private def w364 : List Pattern := [t83,t84,t361]
private def w365 : List Pattern := [t1,t2,t147,t153,t155,t261]
private def w366 : List Pattern := [t1,t2,t0,t362]
private def w367 : List Pattern := [t363]
private def w368 : List Pattern := [t1,t2,t147,t29]
private def w369 : List Pattern := [t364]
private def w370 : List Pattern := [t38,t39,t40,t41,t365]
private def w371 : List Pattern := [t38,t39,t40,t366]
private def w372 : List Pattern := [t37,t367]
private def w373 : List Pattern := [t14,t15,t368]
private def w374 : List Pattern := [t1,t2,t147,t153,t155,t369]
private def w375 : List Pattern := [t38,t39,t40,t370]
private def w376 : List Pattern := [t1,t2,t147,t153,t371]
private def w377 : List Pattern := [t372,t373]
private def w378 : List Pattern := [t1,t2,t28,t374]
private def w379 : List Pattern := [t1,t2,t147,t153,t155,t375]
private def w380 : List Pattern := [t1,t2,t147,t90]
private def w381 : List Pattern := [t33,t376]
private def w382 : List Pattern := [t1,t2,t147,t377]
private def w383 : List Pattern := [t14,t15,t378]
private def w384 : List Pattern := [t1,t2,t28,t290]
private def w385 : List Pattern := [t1,t2,t147,t303]
private def w386 : List Pattern := [t38,t39,t40,t379]
private def w387 : List Pattern := [t1,t2,t0,t380]
private def w388 : List Pattern := [t37,t381]
private def w389 : List Pattern := [t21,t22,t382]
private def w390 : List Pattern := [t1,t2,t383]
private def w391 : List Pattern := [t38,t39,t40,t54,t185,t384]
private def w392 : List Pattern := [t1,t2,t385]
private def w393 : List Pattern := [t1,t2,t0,t386]
private def w394 : List Pattern := [t38,t39,t40,t41,t387]
private def w395 : List Pattern := [t388]
private def w396 : List Pattern := [t170,t171,t183,t389]
private def w397 : List Pattern := [t38,t39,t40,t390]
private def leaf (r h : ℕ) (left right : List Pattern) : Row314RegisteredPathCover.Tree Slot :=
  let d := 2^h
  let b := comp shifted (r,d)
  let c := 32+h
  let ls := left.map (fun p => p r d h)
  let rs := right.map (fun p => p r d h)
  let meet := match ls.getLast? with
    | none => terminal c b
    | some l => (ends book l).2
  Row314RegisteredPathCover.Tree.leaf ⟨c,meet,ls,rs⟩
private def b0_3 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 0 4 w2 w3) (leaf 8 4 w2 w5))
private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 8 :=
  cover inv provides shifted (by decide +kernel) b0_3 0 8 (by decide +kernel)
private def b4_8 : Row314RegisteredPathCover.Tree Slot := (leaf 4 8 w5 w13)
private theorem p4_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 256 :=
  cover inv provides shifted (by decide +kernel) b4_8 4 256 (by decide +kernel)
private def b132_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 132 10 w4 w5) (Row314RegisteredPathCover.Tree.branch (leaf 644 11 w29 w13) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1668 13 w86 w44) (leaf 5764 13 w51 w68)) (Row314RegisteredPathCover.Tree.branch (leaf 3716 13 w5 w103) (leaf 7812 13 w108 w109)))))
private theorem p132_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 132 512 :=
  cover inv provides shifted (by decide +kernel) b132_9 132 512 (by decide +kernel)
private def b388_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 388 14 w72 w83) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8580 16 w5 w106) (leaf 41348 16 w5 w47)) (Row314RegisteredPathCover.Tree.branch (leaf 24964 16 w149 w150) (Row314RegisteredPathCover.Tree.branch (leaf 57732 17 w2 w3) (Row314RegisteredPathCover.Tree.branch (leaf 123268 18 w29 w194) (leaf 254340 18 w203 w204))))))
private theorem p388_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388 8192 :=
  cover inv provides shifted (by decide +kernel) b388_13 388 8192 (by decide +kernel)
private def b4484_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4484 14 w5 w47) (leaf 12676 14 w5 w106))
private theorem p4484_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4484 8192 :=
  cover inv provides shifted (by decide +kernel) b4484_13 4484 8192 (by decide +kernel)
private theorem p388_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388 4096 :=
  halves 388 4096 (p388_13 inv) (p4484_13 inv)
private def b2436_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2436 13 w5 w47) (leaf 6532 13 w5 w106))
private theorem p2436_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2436 4096 :=
  cover inv provides shifted (by decide +kernel) b2436_12 2436 4096 (by decide +kernel)
private theorem p388_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388 2048 :=
  halves 388 2048 (p388_12 inv) (p2436_12 inv)
private def b1412_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1412 11 w5 w44)
private theorem p1412_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1412 2048 :=
  cover inv provides shifted (by decide +kernel) b1412_11 1412 2048 (by decide +kernel)
private theorem p388_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388 1024 :=
  halves 388 1024 (p388_11 inv) (p1412_11 inv)
private def b900_10 : Row314RegisteredPathCover.Tree Slot := (leaf 900 10 w5 w22)
private theorem p900_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 900 1024 :=
  cover inv provides shifted (by decide +kernel) b900_10 900 1024 (by decide +kernel)
private theorem p388_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388 512 :=
  halves 388 512 (p388_10 inv) (p900_10 inv)
private theorem p132_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 132 256 :=
  halves 132 256 (p132_9 inv) (p388_9 inv)
private theorem p4_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 128 :=
  halves 4 128 (p4_8 inv) (p132_8 inv)
private def b68_7 : Row314RegisteredPathCover.Tree Slot := (leaf 68 7 w24 w5)
private theorem p68_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 68 128 :=
  cover inv provides shifted (by decide +kernel) b68_7 68 128 (by decide +kernel)
private theorem p4_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 64 :=
  halves 4 64 (p4_7 inv) (p68_7 inv)
private def b36_9 : Row314RegisteredPathCover.Tree Slot := (leaf 36 9 w24 w5)
private theorem p36_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36 512 :=
  cover inv provides shifted (by decide +kernel) b36_9 36 512 (by decide +kernel)
private def b292_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 292 13 w84 w96) (Row314RegisteredPathCover.Tree.branch (leaf 4388 14 w101 w5) (leaf 12580 14 w105 w67))) (Row314RegisteredPathCover.Tree.branch (leaf 2340 13 w101 w5) (leaf 6436 13 w105 w67)))
private theorem p292_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 292 2048 :=
  cover inv provides shifted (by decide +kernel) b292_11 292 2048 (by decide +kernel)
private def b1316_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1316 17 w111 w32) (leaf 66852 17 w174 w175)) (Row314RegisteredPathCover.Tree.branch (leaf 34084 17 w25 w5) (Row314RegisteredPathCover.Tree.branch (leaf 99620 18 w111 w96) (leaf 230692 18 w111 w175))))
private theorem p1316_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1316 32768 :=
  cover inv provides shifted (by decide +kernel) b1316_15 1316 32768 (by decide +kernel)
private def b17700_16 : Row314RegisteredPathCover.Tree Slot := (leaf 17700 16 w25 w5)
private theorem p17700_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17700 65536 :=
  cover inv provides shifted (by decide +kernel) b17700_16 17700 65536 (by decide +kernel)
private def b50468_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 50468 17 w101 w5) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 116004 19 w5 w210) (leaf 378148 19 w2 w218)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 247076 22 w246 w247) (leaf 2344228 22 w105 w256)) (leaf 1295652 21 w2 w218)) (leaf 771364 20 w25 w232)) (leaf 509220 19 w111 w32))))
private theorem p50468_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 50468 65536 :=
  cover inv provides shifted (by decide +kernel) b50468_16 50468 65536 (by decide +kernel)
private theorem p17700_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17700 32768 :=
  halves 17700 32768 (p17700_16 inv) (p50468_16 inv)
private theorem p1316_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1316 16384 :=
  halves 1316 16384 (p1316_15 inv) (p17700_15 inv)
private def b9508_14 : Row314RegisteredPathCover.Tree Slot := (leaf 9508 14 w119 w120)
private theorem p9508_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9508 16384 :=
  cover inv provides shifted (by decide +kernel) b9508_14 9508 16384 (by decide +kernel)
private theorem p1316_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1316 8192 :=
  halves 1316 8192 (p1316_14 inv) (p9508_14 inv)
private def b5412_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5412 15 w129 w96) (leaf 21796 15 w2 w135))
private theorem p5412_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5412 16384 :=
  cover inv provides shifted (by decide +kernel) b5412_14 5412 16384 (by decide +kernel)
private def b13604_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13604 15 w129 w32) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29988 18 w105 w134) (Row314RegisteredPathCover.Tree.branch (leaf 161060 19 w212 w96) (Row314RegisteredPathCover.Tree.branch (leaf 423204 20 w129 w226) (leaf 947492 20 w129 w235)))) (leaf 95524 17 w2 w135)) (leaf 62756 16 w129 w96)))
private theorem p13604_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13604 16384 :=
  cover inv provides shifted (by decide +kernel) b13604_14 13604 16384 (by decide +kernel)
private theorem p5412_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5412 8192 :=
  halves 5412 8192 (p5412_14 inv) (p13604_14 inv)
private theorem p1316_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1316 4096 :=
  halves 1316 4096 (p1316_13 inv) (p5412_13 inv)
private def b3364_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3364 12 w86 w5)
private theorem p3364_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3364 4096 :=
  cover inv provides shifted (by decide +kernel) b3364_12 3364 4096 (by decide +kernel)
private theorem p1316_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1316 2048 :=
  halves 1316 2048 (p1316_12 inv) (p3364_12 inv)
private theorem p292_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 292 1024 :=
  halves 292 1024 (p292_11 inv) (p1316_11 inv)
private def b804_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 804 12 w51 w13) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2852 14 w72 w95) (leaf 11044 14 w86 w5)) (leaf 6948 13 w72 w54)))
private theorem p804_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 804 2048 :=
  cover inv provides shifted (by decide +kernel) b804_11 804 2048 (by decide +kernel)
private def b1828_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1828 13 w51 w13) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5924 16 w129 w20) (leaf 38692 16 w72 w54)) (Row314RegisteredPathCover.Tree.branch (leaf 22308 16 w5 w134) (leaf 55076 16 w51 w52))) (Row314RegisteredPathCover.Tree.branch (leaf 14116 15 w5 w134) (leaf 30500 15 w72 w54)))) (leaf 3876 12 w90 w5))
private theorem p1828_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1828 2048 :=
  cover inv provides shifted (by decide +kernel) b1828_11 1828 2048 (by decide +kernel)
private theorem p804_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 804 1024 :=
  halves 804 1024 (p804_11 inv) (p1828_11 inv)
private theorem p292_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 292 512 :=
  halves 292 512 (p292_10 inv) (p804_10 inv)
private theorem p36_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36 256 :=
  halves 36 256 (p36_9 inv) (p292_9 inv)
private def b164_8 : Row314RegisteredPathCover.Tree Slot := (leaf 164 8 w2 w33)
private theorem p164_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164 256 :=
  cover inv provides shifted (by decide +kernel) b164_8 164 256 (by decide +kernel)
private theorem p36_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36 128 :=
  halves 36 128 (p36_8 inv) (p164_8 inv)
private def b100_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 100 8 w24 w5) (Row314RegisteredPathCover.Tree.branch (leaf 228 9 w2 w33) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 484 11 w51 w57) (Row314RegisteredPathCover.Tree.branch (leaf 1508 12 w51 w28) (leaf 3556 12 w51 w87))) (leaf 996 10 w51 w52))))
private theorem p100_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100 128 :=
  cover inv provides shifted (by decide +kernel) b100_7 100 128 (by decide +kernel)
private theorem p36_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36 64 :=
  halves 36 64 (p36_7 inv) (p100_7 inv)
private theorem p4_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 32 :=
  halves 4 32 (p4_6 inv) (p36_6 inv)
private def b20_5 : Row314RegisteredPathCover.Tree Slot := (leaf 20 5 w2 w5)
private theorem p20_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20 32 :=
  cover inv provides shifted (by decide +kernel) b20_5 20 32 (by decide +kernel)
private theorem p4_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 16 :=
  halves 4 16 (p4_5 inv) (p20_5 inv)
private def b12_5 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 12 6 w7 w13) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 44 10 w2 w5) (leaf 556 10 w2 w44)) (leaf 300 9 w29 w13)) (Row314RegisteredPathCover.Tree.branch (leaf 172 9 w7 w35) (leaf 428 9 w2 w5))) (Row314RegisteredPathCover.Tree.branch (leaf 108 8 w2 w28) (leaf 236 8 w7 w35))))
private theorem p12_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12 32 :=
  cover inv provides shifted (by decide +kernel) b12_5 12 32 (by decide +kernel)
private def b28_5 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 28 6 w2 w5) (Row314RegisteredPathCover.Tree.branch (leaf 60 7 w7 w22) (leaf 124 7 w25 w26)))
private theorem p28_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28 32 :=
  cover inv provides shifted (by decide +kernel) b28_5 28 32 (by decide +kernel)
private theorem p12_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12 16 :=
  halves 12 16 (p12_5 inv) (p28_5 inv)
private theorem p4_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 8 :=
  halves 4 8 (p4_4 inv) (p12_4 inv)
private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 4 :=
  halves 0 4 (p0_3 inv) (p4_3 inv)
private def b2_4 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2 5 w7 w8) (Row314RegisteredPathCover.Tree.branch (leaf 18 6 w7 w16) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 50 8 w5 w6) (leaf 178 8 w9 w5)) (leaf 114 7 w7 w3))))
private theorem p2_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 16 :=
  cover inv provides shifted (by decide +kernel) b2_4 2 16 (by decide +kernel)
private def b10_4 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10 6 w2 w5) (leaf 42 6 w2 w3)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26 7 w2 w5) (leaf 90 7 w2 w3)) (leaf 58 6 w7 w8)))
private theorem p10_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10 16 :=
  cover inv provides shifted (by decide +kernel) b10_4 10 16 (by decide +kernel)
private theorem p2_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 8 :=
  halves 2 8 (p2_4 inv) (p10_4 inv)
private def b6_4 : Row314RegisteredPathCover.Tree Slot := (leaf 6 4 w4 w5)
private theorem p6_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6 16 :=
  cover inv provides shifted (by decide +kernel) b6_4 6 16 (by decide +kernel)
private def b14_5 : Row314RegisteredPathCover.Tree Slot := (leaf 14 5 w9 w5)
private theorem p14_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14 32 :=
  cover inv provides shifted (by decide +kernel) b14_5 14 32 (by decide +kernel)
private def b30_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30 13 w91 w92) (leaf 4126 13 w85 w63)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2078 14 w85 w63) (leaf 10270 14 w5 w121)) (Row314RegisteredPathCover.Tree.branch (leaf 6174 14 w53 w19) (leaf 14366 14 w119 w124)))) (Row314RegisteredPathCover.Tree.branch (leaf 1054 12 w25 w47) (leaf 3102 12 w85 w63)))
private theorem p30_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30 1024 :=
  cover inv provides shifted (by decide +kernel) b30_10 30 1024 (by decide +kernel)
private def b542_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 542 11 w25 w47) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1566 13 w98 w99) (Row314RegisteredPathCover.Tree.branch (leaf 5662 14 w115 w8) (leaf 13854 14 w89 w8))) (leaf 3614 12 w89 w50)))
private theorem p542_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 542 1024 :=
  cover inv provides shifted (by decide +kernel) b542_10 542 1024 (by decide +kernel)
private theorem p30_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30 512 :=
  halves 30 512 (p30_10 inv) (p542_10 inv)
private def b286_9 : Row314RegisteredPathCover.Tree Slot := (leaf 286 9 w2 w8)
private theorem p286_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 286 512 :=
  cover inv provides shifted (by decide +kernel) b286_9 286 512 (by decide +kernel)
private theorem p30_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30 256 :=
  halves 30 256 (p30_9 inv) (p286_9 inv)
private def b158_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 158 13 w5 w93) (Row314RegisteredPathCover.Tree.branch (leaf 4254 14 w2 w113) (leaf 12446 14 w5 w61))) (Row314RegisteredPathCover.Tree.branch (leaf 2206 13 w2 w8) (leaf 6302 13 w5 w61))) (leaf 1182 11 w60 w61)) (leaf 670 10 w45 w46))
private theorem p158_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 158 512 :=
  cover inv provides shifted (by decide +kernel) b158_9 158 512 (by decide +kernel)
private def b414_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 414 11 w5 w35) (leaf 1438 11 w45 w66)) (leaf 926 10 w2 w8))
private theorem p414_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 414 512 :=
  cover inv provides shifted (by decide +kernel) b414_9 414 512 (by decide +kernel)
private theorem p158_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 158 256 :=
  halves 158 256 (p158_9 inv) (p414_9 inv)
private theorem p30_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30 128 :=
  halves 30 128 (p30_8 inv) (p158_8 inv)
private def b94_8 : Row314RegisteredPathCover.Tree Slot := (leaf 94 8 w2 w8)
private theorem p94_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 94 256 :=
  cover inv provides shifted (by decide +kernel) b94_8 94 256 (by decide +kernel)
private def b222_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 222 11 w5 w50) (leaf 1246 11 w62 w63)) (leaf 734 10 w9 w47))
private theorem p222_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 222 512 :=
  cover inv provides shifted (by decide +kernel) b222_9 222 512 (by decide +kernel)
private def b478_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 478 14 w111 w63) (leaf 8670 14 w5 w8)) (Row314RegisteredPathCover.Tree.branch (leaf 4574 14 w62 w19) (leaf 12766 14 w2 w122))) (Row314RegisteredPathCover.Tree.branch (leaf 2526 13 w5 w8) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6622 15 w77 w19) (leaf 23006 15 w77 w67)) (leaf 14814 14 w125 w19))))
private theorem p478_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 478 2048 :=
  cover inv provides shifted (by decide +kernel) b478_11 478 2048 (by decide +kernel)
private def b1502_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1502 11 w60 w68)
private theorem p1502_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1502 2048 :=
  cover inv provides shifted (by decide +kernel) b1502_11 1502 2048 (by decide +kernel)
private theorem p478_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 478 1024 :=
  halves 478 1024 (p478_11 inv) (p1502_11 inv)
private def b990_10 : Row314RegisteredPathCover.Tree Slot := (leaf 990 10 w5 w50)
private theorem p990_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 990 1024 :=
  cover inv provides shifted (by decide +kernel) b990_10 990 1024 (by decide +kernel)
private theorem p478_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 478 512 :=
  halves 478 512 (p478_10 inv) (p990_10 inv)
private theorem p222_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 222 256 :=
  halves 222 256 (p222_9 inv) (p478_9 inv)
private theorem p94_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 94 128 :=
  halves 94 128 (p94_8 inv) (p222_8 inv)
private theorem p30_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30 64 :=
  halves 30 64 (p30_7 inv) (p94_7 inv)
private def b62_7 : Row314RegisteredPathCover.Tree Slot := (leaf 62 7 w2 w8)
private theorem p62_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62 128 :=
  cover inv provides shifted (by decide +kernel) b62_7 62 128 (by decide +kernel)
private def b126_8 : Row314RegisteredPathCover.Tree Slot := (leaf 126 8 w29 w30)
private theorem p126_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 126 256 :=
  cover inv provides shifted (by decide +kernel) b126_8 126 256 (by decide +kernel)
private def b254_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 254 12 w5 w57) (leaf 2302 12 w77 w82)) (leaf 1278 11 w5 w64)) (leaf 766 10 w5 w35)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 510 11 w5 w35) (Row314RegisteredPathCover.Tree.branch (leaf 1534 12 w77 w19) (leaf 3582 12 w2 w88))) (leaf 1022 10 w45 w55)))
private theorem p254_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 254 256 :=
  cover inv provides shifted (by decide +kernel) b254_8 254 256 (by decide +kernel)
private theorem p126_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 126 128 :=
  halves 126 128 (p126_8 inv) (p254_8 inv)
private theorem p62_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62 64 :=
  halves 62 64 (p62_7 inv) (p126_7 inv)
private theorem p30_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30 32 :=
  halves 30 32 (p30_6 inv) (p62_6 inv)
private theorem p14_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14 16 :=
  halves 14 16 (p14_5 inv) (p30_5 inv)
private theorem p6_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6 8 :=
  halves 6 8 (p6_4 inv) (p14_4 inv)
private theorem p2_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 4 :=
  halves 2 4 (p2_3 inv) (p6_3 inv)
private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 2 :=
  halves 0 2 (p0_2 inv) (p2_2 inv)
private def b1_2 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1 6 w5 w12) (leaf 33 6 w17 w18)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17 7 w5 w12) (leaf 81 7 w17 w18)) (leaf 49 6 w7 w20))) (leaf 9 4 w5 w6)) (leaf 5 3 w0 w1))
private theorem p1_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1 4 :=
  cover inv provides shifted (by decide +kernel) b1_2 1 4 (by decide +kernel)
private def b3_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3 12 w5 w38) (leaf 2051 12 w5 w27)) (leaf 1027 11 w34 w40))
private theorem p3_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 1024 :=
  cover inv provides shifted (by decide +kernel) b3_10 3 1024 (by decide +kernel)
private def b515_13 : Row314RegisteredPathCover.Tree Slot := (leaf 515 13 w5 w15)
private theorem p515_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 515 8192 :=
  cover inv provides shifted (by decide +kernel) b515_13 515 8192 (by decide +kernel)
private def b4611_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4611 18 w5 w100) (leaf 135683 18 w5 w195)) (leaf 70147 17 w7 w145)) (leaf 37379 16 w34 w40))
private theorem p4611_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4611 32768 :=
  cover inv provides shifted (by decide +kernel) b4611_15 4611 32768 (by decide +kernel)
private def b20995_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 20995 17 w34 w40) (leaf 86531 17 w177 w74))
private theorem p20995_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20995 65536 :=
  cover inv provides shifted (by decide +kernel) b20995_16 20995 65536 (by decide +kernel)
private def b53763_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 53763 22 w126 w96) (leaf 2150915 22 w111 w76))
private theorem p53763_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53763 2097152 :=
  cover inv provides shifted (by decide +kernel) b53763_21 53763 2097152 (by decide +kernel)
private def b1102339_22 : Row314RegisteredPathCover.Tree Slot := (leaf 1102339 22 w5 w100)
private theorem p1102339_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1102339 4194304 :=
  cover inv provides shifted (by decide +kernel) b1102339_22 1102339 4194304 (by decide +kernel)
private def b3199491_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3199491 26 w7 w11) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 36753923 28 w62 w240) (leaf 170971651 28 w5 w317)) (leaf 103862787 27 w5 w294))) (leaf 19976707 25 w53 w76))
private theorem p3199491_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3199491 16777216 :=
  cover inv provides shifted (by decide +kernel) b3199491_24 3199491 16777216 (by decide +kernel)
private def b11588099_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11588099 26 w53 w76) (leaf 45142531 26 w130 w32)) (Row314RegisteredPathCover.Tree.branch (leaf 28365315 26 w34 w40) (leaf 61919747 26 w62 w240)))
private theorem p11588099_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11588099 16777216 :=
  cover inv provides shifted (by decide +kernel) b11588099_24 11588099 16777216 (by decide +kernel)
private theorem p3199491_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3199491 8388608 :=
  halves 3199491 8388608 (p3199491_24 inv) (p11588099_24 inv)
private def b7393795_23 : Row314RegisteredPathCover.Tree Slot := (leaf 7393795 23 w111 w76)
private theorem p7393795_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7393795 8388608 :=
  cover inv provides shifted (by decide +kernel) b7393795_23 7393795 8388608 (by decide +kernel)
private theorem p3199491_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3199491 4194304 :=
  halves 3199491 4194304 (p3199491_23 inv) (p7393795_23 inv)
private theorem p1102339_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1102339 2097152 :=
  halves 1102339 2097152 (p1102339_22 inv) (p3199491_22 inv)
private theorem p53763_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53763 1048576 :=
  halves 53763 1048576 (p53763_21 inv) (p1102339_21 inv)
private def b578051_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 578051 22 w5 w178) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2675203 24 w138 w257) (leaf 11063811 24 w138 w76)) (leaf 6869507 23 w5 w27))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1626627 23 w126 w11) (leaf 5820931 23 w126 w249)) (Row314RegisteredPathCover.Tree.branch (leaf 3723779 23 w5 w178) (leaf 7918083 23 w7 w80))))
private theorem p578051_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 578051 1048576 :=
  cover inv provides shifted (by decide +kernel) b578051_20 578051 1048576 (by decide +kernel)
private theorem p53763_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53763 524288 :=
  halves 53763 524288 (p53763_20 inv) (p578051_20 inv)
private def b315907_19 : Row314RegisteredPathCover.Tree Slot := (leaf 315907 19 w7 w100)
private theorem p315907_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 315907 524288 :=
  cover inv provides shifted (by decide +kernel) b315907_19 315907 524288 (by decide +kernel)
private theorem p53763_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53763 262144 :=
  halves 53763 262144 (p53763_19 inv) (p315907_19 inv)
private def b184835_18 : Row314RegisteredPathCover.Tree Slot := (leaf 184835 18 w34 w40)
private theorem p184835_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 184835 262144 :=
  cover inv provides shifted (by decide +kernel) b184835_18 184835 262144 (by decide +kernel)
private theorem p53763_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53763 131072 :=
  halves 53763 131072 (p53763_18 inv) (p184835_18 inv)
private def b119299_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 119299 19 w138 w76) (leaf 381443 19 w62 w95)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 250371 20 w5 w222) (leaf 774659 20 w62 w95)) (leaf 512515 19 w130 w96)))
private theorem p119299_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119299 131072 :=
  cover inv provides shifted (by decide +kernel) b119299_17 119299 131072 (by decide +kernel)
private theorem p53763_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53763 65536 :=
  halves 53763 65536 (p53763_17 inv) (p119299_17 inv)
private theorem p20995_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20995 32768 :=
  halves 20995 32768 (p20995_16 inv) (p53763_16 inv)
private theorem p4611_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4611 16384 :=
  halves 4611 16384 (p4611_15 inv) (p20995_15 inv)
private def b12803_16 : Row314RegisteredPathCover.Tree Slot := (leaf 12803 16 w5 w65)
private theorem p12803_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12803 65536 :=
  cover inv provides shifted (by decide +kernel) b12803_16 12803 65536 (by decide +kernel)
private def b45571_18 : Row314RegisteredPathCover.Tree Slot := (leaf 45571 18 w85 w95)
private theorem p45571_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45571 262144 :=
  cover inv provides shifted (by decide +kernel) b45571_18 45571 262144 (by decide +kernel)
private def b176643_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 176643 22 w7 w58) (Row314RegisteredPathCover.Tree.branch (leaf 2273795 23 w114 w32) (Row314RegisteredPathCover.Tree.branch (leaf 6468099 24 w126 w160) (leaf 14856707 24 w114 w96)))) (Row314RegisteredPathCover.Tree.branch (leaf 1225219 22 w5 w252) (Row314RegisteredPathCover.Tree.branch (leaf 3322371 23 w5 w48) (leaf 7516675 23 w152 w275)))) (leaf 700931 20 w5 w143))
private theorem p176643_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 176643 524288 :=
  cover inv provides shifted (by decide +kernel) b176643_19 176643 524288 (by decide +kernel)
private def b438787_19 : Row314RegisteredPathCover.Tree Slot := (leaf 438787 19 w152 w95)
private theorem p438787_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 438787 524288 :=
  cover inv provides shifted (by decide +kernel) b438787_19 438787 524288 (by decide +kernel)
private theorem p176643_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 176643 262144 :=
  halves 176643 262144 (p176643_19 inv) (p438787_19 inv)
private theorem p45571_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45571 131072 :=
  halves 45571 131072 (p45571_18 inv) (p176643_18 inv)
private def b111107_17 : Row314RegisteredPathCover.Tree Slot := (leaf 111107 17 w53 w76)
private theorem p111107_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 111107 131072 :=
  cover inv provides shifted (by decide +kernel) b111107_17 111107 131072 (by decide +kernel)
private theorem p45571_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45571 65536 :=
  halves 45571 65536 (p45571_17 inv) (p111107_17 inv)
private theorem p12803_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12803 32768 :=
  halves 12803 32768 (p12803_16 inv) (p45571_16 inv)
private def b29187_15 : Row314RegisteredPathCover.Tree Slot := (leaf 29187 15 w34 w40)
private theorem p29187_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29187 32768 :=
  cover inv provides shifted (by decide +kernel) b29187_15 29187 32768 (by decide +kernel)
private theorem p12803_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12803 16384 :=
  halves 12803 16384 (p12803_15 inv) (p29187_15 inv)
private theorem p4611_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4611 8192 :=
  halves 4611 8192 (p4611_14 inv) (p12803_14 inv)
private theorem p515_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 515 4096 :=
  halves 515 4096 (p515_13 inv) (p4611_13 inv)
private def b2563_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2563 12 w7 w58)
private theorem p2563_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2563 4096 :=
  cover inv provides shifted (by decide +kernel) b2563_12 2563 4096 (by decide +kernel)
private theorem p515_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 515 2048 :=
  halves 515 2048 (p515_12 inv) (p2563_12 inv)
private def b1539_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1539 16 w5 w15) (Row314RegisteredPathCover.Tree.branch (leaf 34307 17 w138 w54) (Row314RegisteredPathCover.Tree.branch (leaf 99843 18 w138 w80) (leaf 230915 18 w7 w146))))
private theorem p1539_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1539 32768 :=
  cover inv provides shifted (by decide +kernel) b1539_15 1539 32768 (by decide +kernel)
private def b17923_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 17923 16 w7 w146) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 50691 19 w7 w65) (leaf 312835 19 w7 w217)) (leaf 181763 18 w169 w40)) (leaf 116227 17 w5 w15)))
private theorem p17923_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17923 32768 :=
  cover inv provides shifted (by decide +kernel) b17923_15 17923 32768 (by decide +kernel)
private theorem p1539_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1539 16384 :=
  halves 1539 16384 (p1539_15 inv) (p17923_15 inv)
private def b9731_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9731 18 w34 w11) (Row314RegisteredPathCover.Tree.branch (leaf 140803 19 w126 w39) (leaf 402947 19 w34 w48))) (Row314RegisteredPathCover.Tree.branch (leaf 75267 18 w34 w39) (Row314RegisteredPathCover.Tree.branch (leaf 206339 19 w7 w146) (Row314RegisteredPathCover.Tree.branch (leaf 468483 20 w7 w41) (Row314RegisteredPathCover.Tree.branch (leaf 992771 21 w7 w117) (leaf 2041347 21 w7 w140))))))
private theorem p9731_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9731 65536 :=
  cover inv provides shifted (by decide +kernel) b9731_16 9731 65536 (by decide +kernel)
private def b42499_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 42499 18 w5 w173) (Row314RegisteredPathCover.Tree.branch (leaf 173571 19 w5 w192) (Row314RegisteredPathCover.Tree.branch (leaf 435715 20 w138 w54) (leaf 960003 20 w79 w40)))) (Row314RegisteredPathCover.Tree.branch (leaf 108035 18 w5 w192) (leaf 239107 18 w200 w179)))
private theorem p42499_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42499 65536 :=
  cover inv provides shifted (by decide +kernel) b42499_16 42499 65536 (by decide +kernel)
private theorem p9731_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9731 32768 :=
  halves 9731 32768 (p9731_16 inv) (p42499_16 inv)
private def b26115_15 : Row314RegisteredPathCover.Tree Slot := (leaf 26115 15 w5 w15)
private theorem p26115_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26115 32768 :=
  cover inv provides shifted (by decide +kernel) b26115_15 26115 32768 (by decide +kernel)
private theorem p9731_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9731 16384 :=
  halves 9731 16384 (p9731_15 inv) (p26115_15 inv)
private theorem p1539_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1539 8192 :=
  halves 1539 8192 (p1539_14 inv) (p9731_14 inv)
private def b5635_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5635 17 w5 w15) (Row314RegisteredPathCover.Tree.branch (leaf 71171 18 w53 w128) (leaf 202243 18 w53 w179))) (Row314RegisteredPathCover.Tree.branch (leaf 38403 17 w7 w23) (leaf 103939 17 w53 w179))) (Row314RegisteredPathCover.Tree.branch (leaf 22019 16 w7 w23) (Row314RegisteredPathCover.Tree.branch (leaf 54787 17 w7 w65) (leaf 120323 17 w5 w141))))
private theorem p5635_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5635 16384 :=
  cover inv provides shifted (by decide +kernel) b5635_14 5635 16384 (by decide +kernel)
private def b13827_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13827 16 w7 w145) (Row314RegisteredPathCover.Tree.branch (leaf 46595 17 w5 w27) (leaf 112131 17 w5 w104))) (Row314RegisteredPathCover.Tree.branch (leaf 30211 16 w5 w27) (leaf 62979 16 w5 w104)))
private theorem p13827_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13827 16384 :=
  cover inv provides shifted (by decide +kernel) b13827_14 13827 16384 (by decide +kernel)
private theorem p5635_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5635 8192 :=
  halves 5635 8192 (p5635_14 inv) (p13827_14 inv)
private theorem p1539_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1539 4096 :=
  halves 1539 4096 (p1539_13 inv) (p5635_13 inv)
private def b3587_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3587 12 w34 w40)
private theorem p3587_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3587 4096 :=
  cover inv provides shifted (by decide +kernel) b3587_12 3587 4096 (by decide +kernel)
private theorem p1539_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1539 2048 :=
  halves 1539 2048 (p1539_12 inv) (p3587_12 inv)
private theorem p515_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 515 1024 :=
  halves 515 1024 (p515_11 inv) (p1539_11 inv)
private theorem p3_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 512 :=
  halves 3 512 (p3_10 inv) (p515_10 inv)
private def b259_9 : Row314RegisteredPathCover.Tree Slot := (leaf 259 9 w7 w15)
private theorem p259_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 259 512 :=
  cover inv provides shifted (by decide +kernel) b259_9 259 512 (by decide +kernel)
private theorem p3_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 256 :=
  halves 3 256 (p3_9 inv) (p259_9 inv)
private def b131_8 : Row314RegisteredPathCover.Tree Slot := (leaf 131 8 w5 w31)
private theorem p131_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 131 256 :=
  cover inv provides shifted (by decide +kernel) b131_8 131 256 (by decide +kernel)
private theorem p3_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 128 :=
  halves 3 128 (p3_8 inv) (p131_8 inv)
private def b67_7 : Row314RegisteredPathCover.Tree Slot := (leaf 67 7 w5 w23)
private theorem p67_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67 128 :=
  cover inv provides shifted (by decide +kernel) b67_7 67 128 (by decide +kernel)
private theorem p3_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 64 :=
  halves 3 64 (p3_7 inv) (p67_7 inv)
private def b35_13 : Row314RegisteredPathCover.Tree Slot := (leaf 35 13 w7 w41)
private theorem p35_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 8192 :=
  cover inv provides shifted (by decide +kernel) b35_13 35 8192 (by decide +kernel)
private def b4131_16 : Row314RegisteredPathCover.Tree Slot := (leaf 4131 16 w7 w65)
private theorem p4131_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4131 65536 :=
  cover inv provides shifted (by decide +kernel) b4131_16 4131 65536 (by decide +kernel)
private def b36899_19 : Row314RegisteredPathCover.Tree Slot := (leaf 36899 19 w7 w38)
private theorem p36899_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36899 524288 :=
  cover inv provides shifted (by decide +kernel) b36899_19 36899 524288 (by decide +kernel)
private def b299043_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 299043 26 w5 w201) (leaf 33853475 26 w5 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 17076259 26 w70 w71) (Row314RegisteredPathCover.Tree.branch (leaf 50630691 27 w70 w40) (leaf 117739555 27 w70 w165)))) (Row314RegisteredPathCover.Tree.branch (leaf 8687651 25 w5 w201) (leaf 25464867 25 w5 w76)))
private theorem p299043_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 299043 8388608 :=
  cover inv provides shifted (by decide +kernel) b299043_23 299043 8388608 (by decide +kernel)
private def b4493347_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4493347 24 w5 w201) (leaf 12881955 24 w5 w76))
private theorem p4493347_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4493347 8388608 :=
  cover inv provides shifted (by decide +kernel) b4493347_23 4493347 8388608 (by decide +kernel)
private theorem p299043_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 299043 4194304 :=
  halves 299043 4194304 (p299043_23 inv) (p4493347_23 inv)
private def b2396195_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2396195 22 w34 w96)
private theorem p2396195_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2396195 4194304 :=
  cover inv provides shifted (by decide +kernel) b2396195_22 2396195 4194304 (by decide +kernel)
private theorem p299043_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 299043 2097152 :=
  halves 299043 2097152 (p299043_22 inv) (p2396195_22 inv)
private def b1347619_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1347619 21 w34 w241)
private theorem p1347619_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1347619 2097152 :=
  cover inv provides shifted (by decide +kernel) b1347619_21 1347619 2097152 (by decide +kernel)
private theorem p299043_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 299043 1048576 :=
  halves 299043 1048576 (p299043_21 inv) (p1347619_21 inv)
private def b823331_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 823331 22 w5 w195) (leaf 2920483 22 w5 w76)) (leaf 1871907 21 w34 w96))
private theorem p823331_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 823331 1048576 :=
  cover inv provides shifted (by decide +kernel) b823331_20 823331 1048576 (by decide +kernel)
private theorem p299043_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 299043 524288 :=
  halves 299043 524288 (p299043_20 inv) (p823331_20 inv)
private theorem p36899_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36899 262144 :=
  halves 36899 262144 (p36899_19 inv) (p299043_19 inv)
private def b167971_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 167971 21 w70 w144) (Row314RegisteredPathCover.Tree.branch (leaf 1216547 22 w70 w48) (Row314RegisteredPathCover.Tree.branch (leaf 3313699 23 w70 w271) (leaf 7508003 23 w5 w65)))) (leaf 692259 20 w7 w38)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 430115 21 w70 w40) (leaf 1478691 21 w70 w132)) (leaf 954403 20 w70 w144)))
private theorem p167971_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167971 262144 :=
  cover inv provides shifted (by decide +kernel) b167971_18 167971 262144 (by decide +kernel)
private theorem p36899_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36899 131072 :=
  halves 36899 131072 (p36899_18 inv) (p167971_18 inv)
private def b102435_18 : Row314RegisteredPathCover.Tree Slot := (leaf 102435 18 w7 w191)
private theorem p102435_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102435 262144 :=
  cover inv provides shifted (by decide +kernel) b102435_18 102435 262144 (by decide +kernel)
private def b233507_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 233507 21 w5 w38) (leaf 1282083 21 w5 w227)) (leaf 757795 20 w70 w40))
private theorem p233507_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233507 524288 :=
  cover inv provides shifted (by decide +kernel) b233507_19 233507 524288 (by decide +kernel)
private def b495651_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 495651 20 w5 w227) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1019939 24 w5 w279) (leaf 9408547 24 w111 w112)) (Row314RegisteredPathCover.Tree.branch (leaf 5214243 24 w208 w39) (Row314RegisteredPathCover.Tree.branch (leaf 13602851 25 w126 w144) (leaf 30380067 25 w5 w279)))) (leaf 3117091 22 w5 w27)) (leaf 2068515 21 w5 w244)))
private theorem p495651_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495651 524288 :=
  cover inv provides shifted (by decide +kernel) b495651_19 495651 524288 (by decide +kernel)
private theorem p233507_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233507 262144 :=
  halves 233507 262144 (p233507_19 inv) (p495651_19 inv)
private theorem p102435_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102435 131072 :=
  halves 102435 131072 (p102435_18 inv) (p233507_18 inv)
private theorem p36899_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36899 65536 :=
  halves 36899 65536 (p36899_17 inv) (p102435_17 inv)
private theorem p4131_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4131 32768 :=
  halves 4131 32768 (p4131_16 inv) (p36899_16 inv)
private def b20515_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20515 17 w7 w65) (leaf 86051 17 w7 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 53283 17 w5 w171) (Row314RegisteredPathCover.Tree.branch (leaf 118819 18 w70 w48) (leaf 249891 18 w5 w201))))
private theorem p20515_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20515 32768 :=
  cover inv provides shifted (by decide +kernel) b20515_15 20515 32768 (by decide +kernel)
private theorem p4131_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4131 16384 :=
  halves 4131 16384 (p4131_15 inv) (p20515_15 inv)
private def b12323_15 : Row314RegisteredPathCover.Tree Slot := (leaf 12323 15 w7 w65)
private theorem p12323_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12323 32768 :=
  cover inv provides shifted (by decide +kernel) b12323_15 12323 32768 (by decide +kernel)
private def b28707_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 28707 18 w130 w75) (Row314RegisteredPathCover.Tree.branch (leaf 159779 19 w5 w141) (leaf 421923 19 w14 w144))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 94243 20 w34 w214) (leaf 618531 20 w126 w144)) (leaf 356387 19 w5 w132)) (Row314RegisteredPathCover.Tree.branch (leaf 225315 19 w34 w214) (leaf 487459 19 w34 w112))))
private theorem p28707_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28707 65536 :=
  cover inv provides shifted (by decide +kernel) b28707_16 28707 65536 (by decide +kernel)
private def b61475_16 : Row314RegisteredPathCover.Tree Slot := (leaf 61475 16 w7 w38)
private theorem p61475_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61475 65536 :=
  cover inv provides shifted (by decide +kernel) b61475_16 61475 65536 (by decide +kernel)
private theorem p28707_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28707 32768 :=
  halves 28707 32768 (p28707_16 inv) (p61475_16 inv)
private theorem p12323_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12323 16384 :=
  halves 12323 16384 (p12323_15 inv) (p28707_15 inv)
private theorem p4131_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4131 8192 :=
  halves 4131 8192 (p4131_14 inv) (p12323_14 inv)
private theorem p35_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 4096 :=
  halves 35 4096 (p35_13 inv) (p4131_13 inv)
private def b2083_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2083 21 w34 w161) (leaf 1050659 21 w70 w39)) (leaf 526371 20 w7 w132))
private theorem p2083_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 524288 :=
  cover inv provides shifted (by decide +kernel) b2083_19 2083 524288 (by decide +kernel)
private def b264227_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 264227 23 w70 w11) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4458531 25 w114 w161) (leaf 21235747 25 w70 w110)) (leaf 12847139 24 w84 w161)))
private theorem p264227_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 264227 4194304 :=
  cover inv provides shifted (by decide +kernel) b264227_22 264227 4194304 (by decide +kernel)
private def b2361379_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2361379 28 w152 w231) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 136579107 30 w169 w320) (Row314RegisteredPathCover.Tree.branch (leaf 673450019 31 w5 w182) (leaf 1747191843 31 w169 w140))) (leaf 405014563 29 w169 w346))) (leaf 69470243 27 w70 w11)) (leaf 35915811 26 w111 w245)) (leaf 19138595 25 w5 w78))
private theorem p2361379_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2361379 16777216 :=
  cover inv provides shifted (by decide +kernel) b2361379_24 2361379 16777216 (by decide +kernel)
private def b10749987_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10749987 28 w53 w160) (leaf 144967715 28 w85 w231)) (Row314RegisteredPathCover.Tree.branch (leaf 77858851 28 w200 w320) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 212076579 30 w53 w128) (leaf 748947491 30 w53 w160)) (leaf 480512035 29 w85 w231)))) (leaf 44304419 26 w5 w78)) (leaf 27527203 25 w70 w11))
private theorem p10749987_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10749987 16777216 :=
  cover inv provides shifted (by decide +kernel) b10749987_24 10749987 16777216 (by decide +kernel)
private theorem p2361379_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2361379 8388608 :=
  halves 2361379 8388608 (p2361379_24 inv) (p10749987_24 inv)
private def b6555683_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 6555683 24 w70 w11) (leaf 14944291 24 w5 w78))
private theorem p6555683_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6555683 8388608 :=
  cover inv provides shifted (by decide +kernel) b6555683_23 6555683 8388608 (by decide +kernel)
private theorem p2361379_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2361379 4194304 :=
  halves 2361379 4194304 (p2361379_23 inv) (p6555683_23 inv)
private theorem p264227_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 264227 2097152 :=
  halves 264227 2097152 (p264227_22 inv) (p2361379_22 inv)
private def b1312803_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1312803 21 w7 w132)
private theorem p1312803_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1312803 2097152 :=
  cover inv provides shifted (by decide +kernel) b1312803_21 1312803 2097152 (by decide +kernel)
private theorem p264227_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 264227 1048576 :=
  halves 264227 1048576 (p264227_21 inv) (p1312803_21 inv)
private def b788515_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 788515 23 w36 w75) (leaf 4982819 23 w7 w132)) (Row314RegisteredPathCover.Tree.branch (leaf 2885667 23 w70 w39) (Row314RegisteredPathCover.Tree.branch (leaf 7079971 24 w70 w48) (leaf 15468579 24 w62 w128))))
private theorem p788515_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 788515 2097152 :=
  cover inv provides shifted (by decide +kernel) b788515_21 788515 2097152 (by decide +kernel)
private def b1837091_22 : Row314RegisteredPathCover.Tree Slot := (leaf 1837091 22 w7 w132)
private theorem p1837091_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1837091 4194304 :=
  cover inv provides shifted (by decide +kernel) b1837091_22 1837091 4194304 (by decide +kernel)
private def b3934243_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3934243 25 w73 w75) (leaf 20711459 25 w36 w75)) (Row314RegisteredPathCover.Tree.branch (leaf 12322851 25 w111 w245) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29100067 28 w53 w128) (leaf 163317795 28 w111 w160)) (leaf 96208931 27 w152 w128)) (leaf 62654499 26 w169 w304))))
private theorem p3934243_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3934243 8388608 :=
  cover inv provides shifted (by decide +kernel) b3934243_23 3934243 8388608 (by decide +kernel)
private def b8128547_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8128547 24 w73 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16517155 28 w200 w42) (leaf 150734883 28 w200 w48)) (Row314RegisteredPathCover.Tree.branch (leaf 83626019 28 w114 w75) (leaf 217843747 28 w169 w75))) (leaf 50071587 26 w70 w39)) (Row314RegisteredPathCover.Tree.branch (leaf 33294371 26 w111 w75) (leaf 66848803 26 w169 w75))))
private theorem p8128547_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8128547 8388608 :=
  cover inv provides shifted (by decide +kernel) b8128547_23 8128547 8388608 (by decide +kernel)
private theorem p3934243_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3934243 4194304 :=
  halves 3934243 4194304 (p3934243_23 inv) (p8128547_23 inv)
private theorem p1837091_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1837091 2097152 :=
  halves 1837091 2097152 (p1837091_22 inv) (p3934243_22 inv)
private theorem p788515_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 788515 1048576 :=
  halves 788515 1048576 (p788515_21 inv) (p1837091_21 inv)
private theorem p264227_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 264227 524288 :=
  halves 264227 524288 (p264227_20 inv) (p788515_20 inv)
private theorem p2083_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 262144 :=
  halves 2083 262144 (p2083_19 inv) (p264227_19 inv)
private def b133155_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 133155 28 w313 w161) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 134350883 31 w169 w42) (leaf 1208092707 31 w169 w48)) (Row314RegisteredPathCover.Tree.branch (leaf 671221795 31 w288 w83) (Row314RegisteredPathCover.Tree.branch (leaf 1744963619 32 w169 w42) (leaf 3892447267 32 w169 w48)))) (leaf 402786339 29 w5 w78)))
private theorem p133155_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 134217728 :=
  cover inv provides shifted (by decide +kernel) b133155_27 133155 134217728 (by decide +kernel)
private def b67242019_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 67242019 29 w169 w48) (leaf 335677475 29 w169 w42)) (Row314RegisteredPathCover.Tree.branch (leaf 201459747 29 w130 w161) (Row314RegisteredPathCover.Tree.branch (leaf 469895203 30 w169 w225) (leaf 1006766115 30 w5 w42))))
private theorem p67242019_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67242019 134217728 :=
  cover inv provides shifted (by decide +kernel) b67242019_27 67242019 134217728 (by decide +kernel)
private theorem p133155_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 67108864 :=
  halves 133155 67108864 (p133155_27 inv) (p67242019_27 inv)
private def b33687587_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 33687587 31 w262 w163) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1107429411 33 w114 w161) (Row314RegisteredPathCover.Tree.branch (leaf 5402396707 34 w5 w128) (Row314RegisteredPathCover.Tree.branch (leaf 13992331299 35 w62 w83) (leaf 31172200483 35 w62 w257)))) (Row314RegisteredPathCover.Tree.branch (leaf 3254913059 33 w5 w128) (leaf 7549880355 33 w62 w83)))) (leaf 570558499 30 w84 w225))
private theorem p33687587_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33687587 536870912 :=
  cover inv provides shifted (by decide +kernel) b33687587_29 33687587 536870912 (by decide +kernel)
private def b302123043_30 : Row314RegisteredPathCover.Tree Slot := (leaf 302123043 30 w138 w257)
private theorem p302123043_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 302123043 1073741824 :=
  cover inv provides shifted (by decide +kernel) b302123043_30 302123043 1073741824 (by decide +kernel)
private def b838993955_34 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 838993955 37 w84 w394) (Row314RegisteredPathCover.Tree.branch (leaf 69558470691 38 w84 w225) (leaf 206997424163 38 w84 w397))) (Row314RegisteredPathCover.Tree.branch (leaf 35198732323 37 w111 w54) (leaf 103918209059 37 w395 w161))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18018863139 37 w130 w75) (leaf 86738339875 37 w395 w54)) (leaf 52378601507 36 w111 w54)))
private theorem p838993955_34 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 838993955 17179869184 :=
  cover inv provides shifted (by decide +kernel) b838993955_34 838993955 17179869184 (by decide +kernel)
private def b9428928547_34 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 9428928547 35 w223 w54) (Row314RegisteredPathCover.Tree.branch (leaf 26608797731 36 w138 w350) (leaf 60968536099 36 w138 w54)))
private theorem p9428928547_34 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9428928547 17179869184 :=
  cover inv provides shifted (by decide +kernel) b9428928547_34 9428928547 17179869184 (by decide +kernel)
private theorem p838993955_33 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 838993955 8589934592 :=
  halves 838993955 8589934592 (p838993955_34 inv) (p9428928547_34 inv)
private def b5133961251_33 : Row314RegisteredPathCover.Tree Slot := (leaf 5133961251 33 w36 w75)
private theorem p5133961251_33 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5133961251 8589934592 :=
  cover inv provides shifted (by decide +kernel) b5133961251_33 5133961251 8589934592 (by decide +kernel)
private theorem p838993955_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 838993955 4294967296 :=
  halves 838993955 4294967296 (p838993955_33 inv) (p5133961251_33 inv)
private def b2986477603_32 : Row314RegisteredPathCover.Tree Slot := (leaf 2986477603 32 w85 w257)
private theorem p2986477603_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2986477603 4294967296 :=
  cover inv provides shifted (by decide +kernel) b2986477603_32 2986477603 4294967296 (by decide +kernel)
private theorem p838993955_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 838993955 2147483648 :=
  halves 838993955 2147483648 (p838993955_32 inv) (p2986477603_32 inv)
private def b1912735779_31 : Row314RegisteredPathCover.Tree Slot := (leaf 1912735779 31 w84 w225)
private theorem p1912735779_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1912735779 2147483648 :=
  cover inv provides shifted (by decide +kernel) b1912735779_31 1912735779 2147483648 (by decide +kernel)
private theorem p838993955_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 838993955 1073741824 :=
  halves 838993955 1073741824 (p838993955_31 inv) (p1912735779_31 inv)
private theorem p302123043_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 302123043 536870912 :=
  halves 302123043 536870912 (p302123043_30 inv) (p838993955_30 inv)
private theorem p33687587_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33687587 268435456 :=
  halves 33687587 268435456 (p33687587_29 inv) (p302123043_29 inv)
private def b167905315_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 167905315 29 w84 w225) (leaf 436340771 29 w274 w83))
private theorem p167905315_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167905315 268435456 :=
  cover inv provides shifted (by decide +kernel) b167905315_28 167905315 268435456 (by decide +kernel)
private theorem p33687587_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33687587 134217728 :=
  halves 33687587 134217728 (p33687587_28 inv) (p167905315_28 inv)
private def b100796451_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 100796451 28 w84 w225) (Row314RegisteredPathCover.Tree.branch (leaf 235014179 29 w72 w257) (Row314RegisteredPathCover.Tree.branch (leaf 503449635 30 w84 w11) (Row314RegisteredPathCover.Tree.branch (leaf 1040320547 31 w262 w163) (leaf 2114062371 31 w111 w257)))))
private theorem p100796451_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100796451 134217728 :=
  cover inv provides shifted (by decide +kernel) b100796451_27 100796451 134217728 (by decide +kernel)
private theorem p33687587_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33687587 67108864 :=
  halves 33687587 67108864 (p33687587_27 inv) (p100796451_27 inv)
private theorem p133155_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 33554432 :=
  halves 133155 33554432 (p133155_26 inv) (p33687587_26 inv)
private def b16910371_25 : Row314RegisteredPathCover.Tree Slot := (leaf 16910371 25 w169 w128)
private theorem p16910371_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16910371 33554432 :=
  cover inv provides shifted (by decide +kernel) b16910371_25 16910371 33554432 (by decide +kernel)
private theorem p133155_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 16777216 :=
  halves 133155 16777216 (p133155_25 inv) (p16910371_25 inv)
private def b8521763_27 : Row314RegisteredPathCover.Tree Slot := (leaf 8521763 27 w53 w39)
private theorem p8521763_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8521763 134217728 :=
  cover inv provides shifted (by decide +kernel) b8521763_27 8521763 134217728 (by decide +kernel)
private def b75630627_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 75630627 31 w53 w83) (Row314RegisteredPathCover.Tree.branch (leaf 1149372451 32 w114 w214) (Row314RegisteredPathCover.Tree.branch (leaf 3296856099 33 w130 w214) (leaf 7591823395 33 w130 w75))))
private theorem p75630627_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75630627 1073741824 :=
  cover inv provides shifted (by decide +kernel) b75630627_30 75630627 1073741824 (by decide +kernel)
private def b612501539_32 : Row314RegisteredPathCover.Tree Slot := (leaf 612501539 32 w53 w83)
private theorem p612501539_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 612501539 4294967296 :=
  cover inv provides shifted (by decide +kernel) b612501539_32 612501539 4294967296 (by decide +kernel)
private def b2759985187_32 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2759985187 35 w138 w80) (leaf 19939854371 35 w111 w314)) (leaf 11349919779 34 w84 w161)) (Row314RegisteredPathCover.Tree.branch (leaf 7054952483 34 w111 w314) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15644887075 36 w34 w214) (Row314RegisteredPathCover.Tree.branch (leaf 50004625443 37 w53 w146) (leaf 118724102179 37 w53 w350))) (leaf 32824756259 35 w84 w161))))
private theorem p2759985187_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2759985187 4294967296 :=
  cover inv provides shifted (by decide +kernel) b2759985187_32 2759985187 4294967296 (by decide +kernel)
private theorem p612501539_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 612501539 2147483648 :=
  halves 612501539 2147483648 (p612501539_32 inv) (p2759985187_32 inv)
private def b1686243363_31 : Row314RegisteredPathCover.Tree Slot := (leaf 1686243363 31 w111 w272)
private theorem p1686243363_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1686243363 2147483648 :=
  cover inv provides shifted (by decide +kernel) b1686243363_31 1686243363 2147483648 (by decide +kernel)
private theorem p612501539_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 612501539 1073741824 :=
  halves 612501539 1073741824 (p612501539_31 inv) (p1686243363_31 inv)
private theorem p75630627_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75630627 536870912 :=
  halves 75630627 536870912 (p75630627_30 inv) (p612501539_30 inv)
private def b344066083_29 : Row314RegisteredPathCover.Tree Slot := (leaf 344066083 29 w84 w83)
private theorem p344066083_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 344066083 536870912 :=
  cover inv provides shifted (by decide +kernel) b344066083_29 344066083 536870912 (by decide +kernel)
private theorem p75630627_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75630627 268435456 :=
  halves 75630627 268435456 (p75630627_29 inv) (p344066083_29 inv)
private def b209848355_28 : Row314RegisteredPathCover.Tree Slot := (leaf 209848355 28 w130 w161)
private theorem p209848355_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 209848355 268435456 :=
  cover inv provides shifted (by decide +kernel) b209848355_28 209848355 268435456 (by decide +kernel)
private theorem p75630627_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75630627 134217728 :=
  halves 75630627 134217728 (p75630627_28 inv) (p209848355_28 inv)
private theorem p8521763_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8521763 67108864 :=
  halves 8521763 67108864 (p8521763_27 inv) (p75630627_27 inv)
private def b42076195_26 : Row314RegisteredPathCover.Tree Slot := (leaf 42076195 26 w274 w83)
private theorem p42076195_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42076195 67108864 :=
  cover inv provides shifted (by decide +kernel) b42076195_26 42076195 67108864 (by decide +kernel)
private theorem p8521763_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8521763 33554432 :=
  halves 8521763 33554432 (p8521763_26 inv) (p42076195_26 inv)
private def b25298979_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 25298979 26 w138 w272) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 58853411 29 w53 w83) (Row314RegisteredPathCover.Tree.branch (leaf 327288867 30 w268 w353) (leaf 864159779 30 w177 w74))) (Row314RegisteredPathCover.Tree.branch (leaf 193071139 29 w177 w74) (leaf 461506595 29 w5 w65))) (leaf 125962275 27 w84 w161)))
private theorem p25298979_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25298979 33554432 :=
  cover inv provides shifted (by decide +kernel) b25298979_25 25298979 33554432 (by decide +kernel)
private theorem p8521763_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8521763 16777216 :=
  halves 8521763 16777216 (p8521763_25 inv) (p25298979_25 inv)
private theorem p133155_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 8388608 :=
  halves 133155 8388608 (p133155_24 inv) (p8521763_24 inv)
private def b4327459_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4327459 28 w62 w83) (Row314RegisteredPathCover.Tree.branch (leaf 138545187 29 w111 w225) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 406980643 32 w111 w83) (Row314RegisteredPathCover.Tree.branch (leaf 2554464291 33 w274 w241) (Row314RegisteredPathCover.Tree.branch (leaf 6849431587 34 w274 w161) (leaf 15439366179 34 w114 w161)))) (leaf 1480722467 31 w34 w83)) (leaf 943851555 30 w274 w83))))
private theorem p4327459_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4327459 134217728 :=
  cover inv provides shifted (by decide +kernel) b4327459_27 4327459 134217728 (by decide +kernel)
private def b71436323_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 71436323 28 w111 w225) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 205654051 31 w111 w80) (leaf 1279395875 31 w111 w39)) (leaf 742524963 30 w5 w40)) (leaf 474089507 29 w62 w83)))
private theorem p71436323_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71436323 134217728 :=
  cover inv provides shifted (by decide +kernel) b71436323_27 71436323 134217728 (by decide +kernel)
private theorem p4327459_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4327459 67108864 :=
  halves 4327459 67108864 (p4327459_27 inv) (p71436323_27 inv)
private def b37881891_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 37881891 28 w152 w83) (leaf 172099619 28 w72 w95)) (leaf 104990755 27 w62 w83))
private theorem p37881891_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37881891 67108864 :=
  cover inv provides shifted (by decide +kernel) b37881891_26 37881891 67108864 (by decide +kernel)
private theorem p4327459_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4327459 33554432 :=
  halves 4327459 33554432 (p4327459_26 inv) (p37881891_26 inv)
private def b21104675_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 21104675 26 w69 w128) (leaf 54659107 26 w62 w83))
private theorem p21104675_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21104675 33554432 :=
  cover inv provides shifted (by decide +kernel) b21104675_25 21104675 33554432 (by decide +kernel)
private theorem p4327459_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4327459 16777216 :=
  halves 4327459 16777216 (p4327459_25 inv) (p21104675_25 inv)
private def b12716067_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12716067 27 w169 w128) (leaf 79824931 27 w34 w214)) (Row314RegisteredPathCover.Tree.branch (leaf 46270499 27 w5 w71) (leaf 113379363 27 w73 w128)))
private theorem p12716067_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12716067 33554432 :=
  cover inv provides shifted (by decide +kernel) b12716067_25 12716067 33554432 (by decide +kernel)
private def b29493283_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29493283 31 w111 w314) (leaf 1103235107 31 w111 w272)) (leaf 566364195 30 w223 w83)) (Row314RegisteredPathCover.Tree.branch (leaf 297928739 30 w5 w180) (leaf 834799651 30 w5 w195)))
private theorem p29493283_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29493283 268435456 :=
  cover inv provides shifted (by decide +kernel) b29493283_28 29493283 268435456 (by decide +kernel)
private def b163711011_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 163711011 31 w5 w358) (leaf 1237452835 31 w169 w39)) (Row314RegisteredPathCover.Tree.branch (leaf 700581923 31 w5 w40) (leaf 1774323747 31 w73 w205))) (leaf 432146467 29 w223 w83))
private theorem p163711011_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 163711011 268435456 :=
  cover inv provides shifted (by decide +kernel) b163711011_28 163711011 268435456 (by decide +kernel)
private theorem p29493283_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29493283 134217728 :=
  halves 29493283 134217728 (p29493283_28 inv) (p163711011_28 inv)
private def b96602147_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 96602147 29 w5 w40) (leaf 365037603 29 w73 w128)) (Row314RegisteredPathCover.Tree.branch (leaf 230819875 29 w169 w205) (leaf 499255331 29 w169 w39)))
private theorem p96602147_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 96602147 134217728 :=
  cover inv provides shifted (by decide +kernel) b96602147_27 96602147 134217728 (by decide +kernel)
private theorem p29493283_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29493283 67108864 :=
  halves 29493283 67108864 (p29493283_27 inv) (p96602147_27 inv)
private def b63047715_28 : Row314RegisteredPathCover.Tree Slot := (leaf 63047715 28 w5 w318)
private theorem p63047715_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63047715 268435456 :=
  cover inv provides shifted (by decide +kernel) b63047715_28 63047715 268435456 (by decide +kernel)
private def b197265443_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 197265443 31 w5 w354) (leaf 1271007267 31 w5 w221)) (Row314RegisteredPathCover.Tree.branch (leaf 734136355 31 w138 w293) (leaf 1807878179 31 w114 w225)))
private theorem p197265443_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197265443 536870912 :=
  cover inv provides shifted (by decide +kernel) b197265443_29 197265443 536870912 (by decide +kernel)
private def b465700899_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 465700899 30 w5 w354) (Row314RegisteredPathCover.Tree.branch (leaf 1002571811 31 w130 w241) (Row314RegisteredPathCover.Tree.branch (leaf 2076313635 32 w5 w374) (Row314RegisteredPathCover.Tree.branch (leaf 4223797283 33 w169 w11) (leaf 8518764579 33 w73 w241)))))
private theorem p465700899_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 465700899 536870912 :=
  cover inv provides shifted (by decide +kernel) b465700899_29 465700899 536870912 (by decide +kernel)
private theorem p197265443_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197265443 268435456 :=
  halves 197265443 268435456 (p197265443_29 inv) (p465700899_29 inv)
private theorem p63047715_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63047715 134217728 :=
  halves 63047715 134217728 (p63047715_28 inv) (p197265443_28 inv)
private def b130156579_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 130156579 28 w223 w324) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 264374307 30 w130 w161) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 801245219 32 w5 w332) (Row314RegisteredPathCover.Tree.branch (leaf 2948728867 33 w5 w139) (leaf 7243696163 33 w114 w161))) (leaf 1874987043 31 w5 w136))) (leaf 532809763 29 w5 w348)))
private theorem p130156579_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 130156579 134217728 :=
  cover inv provides shifted (by decide +kernel) b130156579_27 130156579 134217728 (by decide +kernel)
private theorem p63047715_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63047715 67108864 :=
  halves 63047715 67108864 (p63047715_27 inv) (p130156579_27 inv)
private theorem p29493283_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29493283 33554432 :=
  halves 29493283 33554432 (p29493283_26 inv) (p63047715_26 inv)
private theorem p12716067_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12716067 16777216 :=
  halves 12716067 16777216 (p12716067_25 inv) (p29493283_25 inv)
private theorem p4327459_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4327459 8388608 :=
  halves 4327459 8388608 (p4327459_24 inv) (p12716067_24 inv)
private theorem p133155_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 4194304 :=
  halves 133155 4194304 (p133155_23 inv) (p4327459_23 inv)
private def b2230307_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2230307 28 w111 w257) (leaf 136448035 28 w34 w241)) (Row314RegisteredPathCover.Tree.branch (leaf 69339171 28 w5 w142) (Row314RegisteredPathCover.Tree.branch (leaf 203556899 29 w5 w312) (leaf 471992355 29 w111 w257)))) (Row314RegisteredPathCover.Tree.branch (leaf 35784739 27 w34 w241) (leaf 102893603 27 w111 w257))) (leaf 19007523 25 w5 w291))
private theorem p2230307_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2230307 16777216 :=
  cover inv provides shifted (by decide +kernel) b2230307_24 2230307 16777216 (by decide +kernel)
private def b10618915_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10618915 26 w84 w75) (Row314RegisteredPathCover.Tree.branch (leaf 44173347 27 w5 w291) (leaf 111282211 27 w138 w95))) (leaf 27396131 25 w34 w241))
private theorem p10618915_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10618915 16777216 :=
  cover inv provides shifted (by decide +kernel) b10618915_24 10618915 16777216 (by decide +kernel)
private theorem p2230307_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2230307 8388608 :=
  halves 2230307 8388608 (p2230307_24 inv) (p10618915_24 inv)
private def b6424611_25 : Row314RegisteredPathCover.Tree Slot := (leaf 6424611 25 w111 w128)
private theorem p6424611_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6424611 33554432 :=
  cover inv provides shifted (by decide +kernel) b6424611_25 6424611 33554432 (by decide +kernel)
private def b23201827_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23201827 28 w34 w241) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 157419555 30 w5 w78) (Row314RegisteredPathCover.Tree.branch (leaf 694290467 31 w111 w160) (leaf 1768032291 31 w84 w83))) (leaf 425855011 29 w84 w75))) (Row314RegisteredPathCover.Tree.branch (leaf 90310691 28 w152 w83) (Row314RegisteredPathCover.Tree.branch (leaf 224528419 29 w138 w272) (leaf 492963875 29 w5 w180))))
private theorem p23201827_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23201827 67108864 :=
  cover inv provides shifted (by decide +kernel) b23201827_26 23201827 67108864 (by decide +kernel)
private def b56756259_26 : Row314RegisteredPathCover.Tree Slot := (leaf 56756259 26 w53 w128)
private theorem p56756259_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 56756259 67108864 :=
  cover inv provides shifted (by decide +kernel) b56756259_26 56756259 67108864 (by decide +kernel)
private theorem p23201827_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23201827 33554432 :=
  halves 23201827 33554432 (p23201827_26 inv) (p56756259_26 inv)
private theorem p6424611_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6424611 16777216 :=
  halves 6424611 16777216 (p6424611_25 inv) (p23201827_25 inv)
private def b14813219_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14813219 27 w53 w245) (leaf 81922083 27 w53 w48)) (leaf 48367651 26 w53 w11)) (Row314RegisteredPathCover.Tree.branch (leaf 31590435 26 w5 w78) (leaf 65144867 26 w34 w96)))
private theorem p14813219_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14813219 16777216 :=
  cover inv provides shifted (by decide +kernel) b14813219_24 14813219 16777216 (by decide +kernel)
private theorem p6424611_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6424611 8388608 :=
  halves 6424611 8388608 (p6424611_24 inv) (p14813219_24 inv)
private theorem p2230307_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2230307 4194304 :=
  halves 2230307 4194304 (p2230307_23 inv) (p6424611_23 inv)
private theorem p133155_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 2097152 :=
  halves 133155 2097152 (p133155_22 inv) (p2230307_22 inv)
private def b1181731_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1181731 24 w5 w40) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9570339 28 w53 w160) (leaf 143788067 28 w5 w65)) (leaf 76679203 27 w111 w128)) (Row314RegisteredPathCover.Tree.branch (leaf 43124771 27 w36 w75) (leaf 110233635 27 w5 w65))) (leaf 26347555 25 w177 w74)))
private theorem p1181731_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1181731 8388608 :=
  cover inv provides shifted (by decide +kernel) b1181731_23 1181731 8388608 (by decide +kernel)
private def b5376035_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5376035 25 w5 w40) (leaf 22153251 25 w111 w83)) (leaf 13764643 24 w177 w74))
private theorem p5376035_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5376035 8388608 :=
  cover inv provides shifted (by decide +kernel) b5376035_23 5376035 8388608 (by decide +kernel)
private theorem p1181731_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1181731 4194304 :=
  halves 1181731 4194304 (p1181731_23 inv) (p5376035_23 inv)
private def b3278883_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3278883 23 w5 w116) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7473187 25 w34 w161) (Row314RegisteredPathCover.Tree.branch (leaf 24250403 26 w34 w75) (leaf 57804835 26 w5 w71))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15861795 27 w5 w306) (leaf 82970659 27 w34 w161)) (leaf 49416227 26 w70 w128)) (leaf 32639011 25 w72 w54))))
private theorem p3278883_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3278883 4194304 :=
  cover inv provides shifted (by decide +kernel) b3278883_22 3278883 4194304 (by decide +kernel)
private theorem p1181731_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1181731 2097152 :=
  halves 1181731 2097152 (p1181731_22 inv) (p3278883_22 inv)
private theorem p133155_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 1048576 :=
  halves 133155 1048576 (p133155_21 inv) (p1181731_21 inv)
private def b657443_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 657443 26 w5 w182) (leaf 34211875 26 w5 w78)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17434659 27 w5 w182) (leaf 84543523 27 w5 w78)) (leaf 50989091 26 w53 w198))) (Row314RegisteredPathCover.Tree.branch (leaf 9046051 25 w5 w182) (leaf 25823267 25 w5 w78)))
private theorem p657443_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 657443 8388608 :=
  cover inv provides shifted (by decide +kernel) b657443_23 657443 8388608 (by decide +kernel)
private def b4851747_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4851747 24 w5 w182) (Row314RegisteredPathCover.Tree.branch (leaf 13240355 25 w169 w193) (Row314RegisteredPathCover.Tree.branch (leaf 30017571 26 w202 w75) (Row314RegisteredPathCover.Tree.branch (leaf 63572003 27 w70 w39) (leaf 130680867 27 w53 w40)))))
private theorem p4851747_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4851747 8388608 :=
  cover inv provides shifted (by decide +kernel) b4851747_23 4851747 8388608 (by decide +kernel)
private theorem p657443_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 657443 4194304 :=
  halves 657443 4194304 (p657443_23 inv) (p4851747_23 inv)
private def b2754595_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2754595 24 w84 w161) (Row314RegisteredPathCover.Tree.branch (leaf 11143203 25 w36 w161) (leaf 27920419 25 w34 w214))) (Row314RegisteredPathCover.Tree.branch (leaf 6948899 24 w53 w225) (leaf 15337507 24 w36 w75)))
private theorem p2754595_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2754595 4194304 :=
  cover inv provides shifted (by decide +kernel) b2754595_22 2754595 4194304 (by decide +kernel)
private theorem p657443_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 657443 2097152 :=
  halves 657443 2097152 (p657443_22 inv) (p2754595_22 inv)
private def b1706019_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1706019 24 w130 w161) (leaf 10094627 24 w70 w48)) (Row314RegisteredPathCover.Tree.branch (leaf 5900323 24 w5 w78) (leaf 14288931 24 w69 w75)))
private theorem p1706019_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1706019 4194304 :=
  cover inv provides shifted (by decide +kernel) b1706019_22 1706019 4194304 (by decide +kernel)
private def b3803171_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3803171 29 w53 w228) (leaf 272238627 29 w53 w48)) (leaf 138020899 28 w5 w188))
private theorem p3803171_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803171 134217728 :=
  cover inv provides shifted (by decide +kernel) b3803171_27 3803171 134217728 (by decide +kernel)
private def b70912035_28 : Row314RegisteredPathCover.Tree Slot := (leaf 70912035 28 w34 w179)
private theorem p70912035_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70912035 268435456 :=
  cover inv provides shifted (by decide +kernel) b70912035_28 70912035 268435456 (by decide +kernel)
private def b205129763_29 : Row314RegisteredPathCover.Tree Slot := (leaf 205129763 29 w85 w231)
private theorem p205129763_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205129763 536870912 :=
  cover inv provides shifted (by decide +kernel) b205129763_29 205129763 536870912 (by decide +kernel)
private def b473565219_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 473565219 32 w369 w83) (leaf 2621048867 32 w34 w272)) (leaf 1547307043 31 w5 w188)) (Row314RegisteredPathCover.Tree.branch (leaf 1010436131 31 w62 w83) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2084177955 33 w302 w310) (Row314RegisteredPathCover.Tree.branch (leaf 6379145251 34 w126 w310) (leaf 14969079843 34 w53 w75))) (leaf 4231661603 32 w5 w188))))
private theorem p473565219_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 473565219 536870912 :=
  cover inv provides shifted (by decide +kernel) b473565219_29 473565219 536870912 (by decide +kernel)
private theorem p205129763_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205129763 268435456 :=
  halves 205129763 268435456 (p205129763_29 inv) (p473565219_29 inv)
private theorem p70912035_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70912035 134217728 :=
  halves 70912035 134217728 (p70912035_28 inv) (p205129763_28 inv)
private theorem p3803171_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803171 67108864 :=
  halves 3803171 67108864 (p3803171_27 inv) (p70912035_27 inv)
private def b37357603_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 37357603 27 w34 w179) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 104466467 29 w53 w75) (Row314RegisteredPathCover.Tree.branch (leaf 372901923 30 w5 w228) (leaf 909772835 30 w5 w40))) (Row314RegisteredPathCover.Tree.branch (leaf 238684195 29 w5 w340) (leaf 507119651 29 w5 w40))))
private theorem p37357603_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37357603 67108864 :=
  cover inv provides shifted (by decide +kernel) b37357603_26 37357603 67108864 (by decide +kernel)
private theorem p3803171_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803171 33554432 :=
  halves 3803171 33554432 (p3803171_26 inv) (p37357603_26 inv)
private def b20580387_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 20580387 29 w53 w144) (leaf 289015843 29 w111 w123))
private theorem p20580387_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20580387 268435456 :=
  cover inv provides shifted (by decide +kernel) b20580387_28 20580387 268435456 (by decide +kernel)
private def b154798115_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 154798115 30 w53 w144) (leaf 691669027 30 w53 w355))
private theorem p154798115_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 154798115 536870912 :=
  cover inv provides shifted (by decide +kernel) b154798115_29 154798115 536870912 (by decide +kernel)
private def b423233571_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 423233571 33 w53 w123) (leaf 4718200867 33 w53 w144)) (Row314RegisteredPathCover.Tree.branch (leaf 2570717219 33 w69 w75) (leaf 6865684515 33 w69 w179))) (Row314RegisteredPathCover.Tree.branch (leaf 1496975395 32 w53 w144) (leaf 3644459043 32 w53 w123))) (leaf 960104483 30 w111 w83))
private theorem p423233571_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 423233571 536870912 :=
  cover inv provides shifted (by decide +kernel) b423233571_29 423233571 536870912 (by decide +kernel)
private theorem p154798115_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 154798115 268435456 :=
  halves 154798115 268435456 (p154798115_29 inv) (p423233571_29 inv)
private theorem p20580387_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20580387 134217728 :=
  halves 20580387 134217728 (p20580387_28 inv) (p154798115_28 inv)
private def b87689251_27 : Row314RegisteredPathCover.Tree Slot := (leaf 87689251 27 w70 w48)
private theorem p87689251_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 87689251 134217728 :=
  cover inv provides shifted (by decide +kernel) b87689251_27 87689251 134217728 (by decide +kernel)
private theorem p20580387_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20580387 67108864 :=
  halves 20580387 67108864 (p20580387_27 inv) (p87689251_27 inv)
private def b54134819_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54134819 28 w62 w83) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 188352547 30 w130 w275) (leaf 725223459 30 w130 w75)) (leaf 456788003 29 w5 w340))) (Row314RegisteredPathCover.Tree.branch (leaf 121243683 28 w84 w214) (leaf 255461411 28 w53 w272)))
private theorem p54134819_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54134819 67108864 :=
  cover inv provides shifted (by decide +kernel) b54134819_26 54134819 67108864 (by decide +kernel)
private theorem p20580387_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20580387 33554432 :=
  halves 20580387 33554432 (p20580387_26 inv) (p54134819_26 inv)
private theorem p3803171_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803171 16777216 :=
  halves 3803171 16777216 (p3803171_25 inv) (p20580387_25 inv)
private def b12191779_26 : Row314RegisteredPathCover.Tree Slot := (leaf 12191779 26 w70 w161)
private theorem p12191779_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12191779 67108864 :=
  cover inv provides shifted (by decide +kernel) b12191779_26 12191779 67108864 (by decide +kernel)
private def b45746211_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 45746211 32 w266 w95) (leaf 2193229859 32 w169 w310)) (leaf 1119488035 31 w62 w293)) (leaf 582617123 30 w5 w146))
private theorem p45746211_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45746211 536870912 :=
  cover inv provides shifted (by decide +kernel) b45746211_29 45746211 536870912 (by decide +kernel)
private def b314181667_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 314181667 32 w5 w146) (Row314RegisteredPathCover.Tree.branch (leaf 2461665315 33 w223 w293) (leaf 6756632611 33 w53 w48))) (leaf 1387923491 31 w325 w179)) (leaf 851052579 30 w169 w75))
private theorem p314181667_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 314181667 536870912 :=
  cover inv provides shifted (by decide +kernel) b314181667_29 314181667 536870912 (by decide +kernel)
private theorem p45746211_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45746211 268435456 :=
  halves 45746211 268435456 (p45746211_29 inv) (p314181667_29 inv)
private def b179963939_28 : Row314RegisteredPathCover.Tree Slot := (leaf 179963939 28 w325 w272)
private theorem p179963939_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 179963939 268435456 :=
  cover inv provides shifted (by decide +kernel) b179963939_28 179963939 268435456 (by decide +kernel)
private theorem p45746211_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45746211 134217728 :=
  halves 45746211 134217728 (p45746211_28 inv) (p179963939_28 inv)
private def b112855075_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 112855075 29 w130 w75) (leaf 381290531 29 w130 w272)) (leaf 247072803 28 w5 w333))
private theorem p112855075_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 112855075 134217728 :=
  cover inv provides shifted (by decide +kernel) b112855075_27 112855075 134217728 (by decide +kernel)
private theorem p45746211_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45746211 67108864 :=
  halves 45746211 67108864 (p45746211_27 inv) (p112855075_27 inv)
private theorem p12191779_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12191779 33554432 :=
  halves 12191779 33554432 (p12191779_26 inv) (p45746211_26 inv)
private def b28968995_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 28968995 31 w152 w355) (leaf 1102710819 31 w152 w161)) (Row314RegisteredPathCover.Tree.branch (leaf 565839907 31 w129 w293) (Row314RegisteredPathCover.Tree.branch (leaf 1639581731 32 w152 w355) (leaf 3787065379 32 w152 w161)))) (leaf 297404451 29 w130 w75)) (leaf 163186723 28 w152 w179)) (leaf 96077859 27 w70 w161))
private theorem p28968995_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28968995 67108864 :=
  cover inv provides shifted (by decide +kernel) b28968995_26 28968995 67108864 (by decide +kernel)
private def b62523427_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 62523427 27 w130 w75) (leaf 129632291 27 w130 w225))
private theorem p62523427_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62523427 67108864 :=
  cover inv provides shifted (by decide +kernel) b62523427_26 62523427 67108864 (by decide +kernel)
private theorem p28968995_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28968995 33554432 :=
  halves 28968995 33554432 (p28968995_26 inv) (p62523427_26 inv)
private theorem p12191779_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12191779 16777216 :=
  halves 12191779 16777216 (p12191779_25 inv) (p28968995_25 inv)
private theorem p3803171_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803171 8388608 :=
  halves 3803171 8388608 (p3803171_24 inv) (p12191779_24 inv)
private def b7997475_23 : Row314RegisteredPathCover.Tree Slot := (leaf 7997475 23 w5 w78)
private theorem p7997475_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7997475 8388608 :=
  cover inv provides shifted (by decide +kernel) b7997475_23 7997475 8388608 (by decide +kernel)
private theorem p3803171_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803171 4194304 :=
  halves 3803171 4194304 (p3803171_23 inv) (p7997475_23 inv)
private theorem p1706019_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1706019 2097152 :=
  halves 1706019 2097152 (p1706019_22 inv) (p3803171_22 inv)
private theorem p657443_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 657443 1048576 :=
  halves 657443 1048576 (p657443_21 inv) (p1706019_21 inv)
private theorem p133155_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 524288 :=
  halves 133155 524288 (p133155_20 inv) (p657443_20 inv)
private def b395299_19 : Row314RegisteredPathCover.Tree Slot := (leaf 395299 19 w7 w132)
private theorem p395299_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 395299 524288 :=
  cover inv provides shifted (by decide +kernel) b395299_19 395299 524288 (by decide +kernel)
private theorem p133155_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133155 262144 :=
  halves 133155 262144 (p133155_19 inv) (p395299_19 inv)
private theorem p2083_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 131072 :=
  halves 2083 131072 (p2083_18 inv) (p133155_18 inv)
private def b67619_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 67619 20 w130 w161) (Row314RegisteredPathCover.Tree.branch (leaf 591907 21 w5 w65) (leaf 1640483 21 w53 w161)))
private theorem p67619_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67619 524288 :=
  cover inv provides shifted (by decide +kernel) b67619_19 67619 524288 (by decide +kernel)
private def b329763_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 329763 21 w130 w161) (leaf 1378339 21 w69 w75))
private theorem p329763_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 329763 1048576 :=
  cover inv provides shifted (by decide +kernel) b329763_20 329763 1048576 (by decide +kernel)
private def b854051_22 : Row314RegisteredPathCover.Tree Slot := (leaf 854051 22 w14 w75)
private theorem p854051_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 854051 4194304 :=
  cover inv provides shifted (by decide +kernel) b854051_22 854051 4194304 (by decide +kernel)
private def b2951203_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2951203 25 w5 w65) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19728419 27 w69 w304) (leaf 86837283 27 w62 w275)) (Row314RegisteredPathCover.Tree.branch (leaf 53282851 27 w130 w161) (Row314RegisteredPathCover.Tree.branch (leaf 120391715 28 w69 w112) (Row314RegisteredPathCover.Tree.branch (leaf 254609443 29 w14 w39) (leaf 523044899 29 w14 w112))))))
private theorem p2951203_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2951203 16777216 :=
  cover inv provides shifted (by decide +kernel) b2951203_24 2951203 16777216 (by decide +kernel)
private def b11339811_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 11339811 25 w130 w161) (Row314RegisteredPathCover.Tree.branch (leaf 28117027 26 w14 w39) (leaf 61671459 26 w14 w128)))
private theorem p11339811_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11339811 16777216 :=
  cover inv provides shifted (by decide +kernel) b11339811_24 11339811 16777216 (by decide +kernel)
private theorem p2951203_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2951203 8388608 :=
  halves 2951203 8388608 (p2951203_24 inv) (p11339811_24 inv)
private def b7145507_24 : Row314RegisteredPathCover.Tree Slot := (leaf 7145507 24 w5 w65)
private theorem p7145507_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7145507 16777216 :=
  cover inv provides shifted (by decide +kernel) b7145507_24 7145507 16777216 (by decide +kernel)
private def b15534115_27 : Row314RegisteredPathCover.Tree Slot := (leaf 15534115 27 w70 w112)
private theorem p15534115_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15534115 134217728 :=
  cover inv provides shifted (by decide +kernel) b15534115_27 15534115 134217728 (by decide +kernel)
private def b82642979_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 82642979 30 w5 w188) (Row314RegisteredPathCover.Tree.branch (leaf 619513891 31 w53 w144) (leaf 1693255715 31 w53 w355))) (Row314RegisteredPathCover.Tree.branch (leaf 351078435 30 w69 w241) (Row314RegisteredPathCover.Tree.branch (leaf 887949347 31 w72 w272) (Row314RegisteredPathCover.Tree.branch (leaf 1961691171 32 w5 w188) (leaf 4109174819 32 w53 w241)))))
private theorem p82642979_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82642979 268435456 :=
  cover inv provides shifted (by decide +kernel) b82642979_28 82642979 268435456 (by decide +kernel)
private def b216860707_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 216860707 31 w5 w359) (leaf 1290602531 31 w5 w363)) (leaf 753731619 30 w73 w161)) (leaf 485296163 29 w72 w272))
private theorem p216860707_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 216860707 268435456 :=
  cover inv provides shifted (by decide +kernel) b216860707_28 216860707 268435456 (by decide +kernel)
private theorem p82642979_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82642979 134217728 :=
  halves 82642979 134217728 (p82642979_28 inv) (p216860707_28 inv)
private theorem p15534115_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15534115 67108864 :=
  halves 15534115 67108864 (p15534115_27 inv) (p82642979_27 inv)
private def b49088547_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 49088547 32 w73 w275) (leaf 2196572195 32 w34 w214)) (Row314RegisteredPathCover.Tree.branch (leaf 1122830371 32 w53 w241) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3270314019 34 w62 w273) (leaf 11860248611 34 w62 w314)) (leaf 7565281315 33 w34 w214)))) (leaf 585959459 30 w34 w314))
private theorem p49088547_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49088547 536870912 :=
  cover inv provides shifted (by decide +kernel) b49088547_29 49088547 536870912 (by decide +kernel)
private def b317524003_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 317524003 32 w5 w237) (leaf 2465007651 32 w53 w273)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1391265827 34 w53 w273) (leaf 9981200419 34 w53 w39)) (leaf 5686233123 33 w53 w383)) (Row314RegisteredPathCover.Tree.branch (leaf 3538749475 33 w5 w380) (leaf 7833716771 33 w53 w39))))
private theorem p317524003_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 317524003 1073741824 :=
  cover inv provides shifted (by decide +kernel) b317524003_30 317524003 1073741824 (by decide +kernel)
private def b854394915_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 854394915 31 w34 w314) (Row314RegisteredPathCover.Tree.branch (leaf 1928136739 32 w274 w272) (Row314RegisteredPathCover.Tree.branch (leaf 4075620387 33 w53 w241) (leaf 8370587683 33 w126 w385))))
private theorem p854394915_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 854394915 1073741824 :=
  cover inv provides shifted (by decide +kernel) b854394915_30 854394915 1073741824 (by decide +kernel)
private theorem p317524003_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 317524003 536870912 :=
  halves 317524003 536870912 (p317524003_30 inv) (p854394915_30 inv)
private theorem p49088547_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49088547 268435456 :=
  halves 49088547 268435456 (p49088547_29 inv) (p317524003_29 inv)
private def b183306275_28 : Row314RegisteredPathCover.Tree Slot := (leaf 183306275 28 w53 w112)
private theorem p183306275_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 183306275 268435456 :=
  cover inv provides shifted (by decide +kernel) b183306275_28 183306275 268435456 (by decide +kernel)
private theorem p49088547_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49088547 134217728 :=
  halves 49088547 134217728 (p49088547_28 inv) (p183306275_28 inv)
private def b116197411_27 : Row314RegisteredPathCover.Tree Slot := (leaf 116197411 27 w72 w293)
private theorem p116197411_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 116197411 134217728 :=
  cover inv provides shifted (by decide +kernel) b116197411_27 116197411 134217728 (by decide +kernel)
private theorem p49088547_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49088547 67108864 :=
  halves 49088547 67108864 (p49088547_27 inv) (p116197411_27 inv)
private theorem p15534115_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15534115 33554432 :=
  halves 15534115 33554432 (p15534115_26 inv) (p49088547_26 inv)
private def b32311331_25 : Row314RegisteredPathCover.Tree Slot := (leaf 32311331 25 w62 w112)
private theorem p32311331_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32311331 33554432 :=
  cover inv provides shifted (by decide +kernel) b32311331_25 32311331 33554432 (by decide +kernel)
private theorem p15534115_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15534115 16777216 :=
  halves 15534115 16777216 (p15534115_25 inv) (p32311331_25 inv)
private theorem p7145507_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7145507 8388608 :=
  halves 7145507 8388608 (p7145507_24 inv) (p15534115_24 inv)
private theorem p2951203_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2951203 4194304 :=
  halves 2951203 4194304 (p2951203_23 inv) (p7145507_23 inv)
private theorem p854051_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 854051 2097152 :=
  halves 854051 2097152 (p854051_22 inv) (p2951203_22 inv)
private def b1902627_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1902627 21 w169 w75)
private theorem p1902627_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1902627 2097152 :=
  cover inv provides shifted (by decide +kernel) b1902627_21 1902627 2097152 (by decide +kernel)
private theorem p854051_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 854051 1048576 :=
  halves 854051 1048576 (p854051_21 inv) (p1902627_21 inv)
private theorem p329763_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 329763 524288 :=
  halves 329763 524288 (p329763_20 inv) (p854051_20 inv)
private theorem p67619_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67619 262144 :=
  halves 67619 262144 (p67619_19 inv) (p329763_19 inv)
private def b198691_18 : Row314RegisteredPathCover.Tree Slot := (leaf 198691 18 w7 w132)
private theorem p198691_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 198691 262144 :=
  cover inv provides shifted (by decide +kernel) b198691_18 198691 262144 (by decide +kernel)
private theorem p67619_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67619 131072 :=
  halves 67619 131072 (p67619_18 inv) (p198691_18 inv)
private theorem p2083_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 65536 :=
  halves 2083 65536 (p2083_17 inv) (p67619_17 inv)
private def b34851_16 : Row314RegisteredPathCover.Tree Slot := (leaf 34851 16 w130 w75)
private theorem p34851_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 34851 65536 :=
  cover inv provides shifted (by decide +kernel) b34851_16 34851 65536 (by decide +kernel)
private theorem p2083_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 32768 :=
  halves 2083 32768 (p2083_16 inv) (p34851_16 inv)
private def b18467_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18467 20 w5 w221) (Row314RegisteredPathCover.Tree.branch (leaf 542755 21 w70 w75) (Row314RegisteredPathCover.Tree.branch (leaf 1591331 22 w5 w136) (Row314RegisteredPathCover.Tree.branch (leaf 3688483 23 w62 w95) (Row314RegisteredPathCover.Tree.branch (leaf 7882787 24 w5 w224) (leaf 16271395 24 w5 w284)))))) (leaf 280611 19 w36 w75))
private theorem p18467_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18467 262144 :=
  cover inv provides shifted (by decide +kernel) b18467_18 18467 262144 (by decide +kernel)
private def b149539_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 149539 20 w34 w214) (Row314RegisteredPathCover.Tree.branch (leaf 673827 21 w53 w144) (leaf 1722403 21 w36 w75))) (leaf 411683 19 w14 w193))
private theorem p149539_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 149539 262144 :=
  cover inv provides shifted (by decide +kernel) b149539_18 149539 262144 (by decide +kernel)
private theorem p18467_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18467 131072 :=
  halves 18467 131072 (p18467_18 inv) (p149539_18 inv)
private def b84003_17 : Row314RegisteredPathCover.Tree Slot := (leaf 84003 17 w130 w75)
private theorem p84003_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 84003 131072 :=
  cover inv provides shifted (by decide +kernel) b84003_17 84003 131072 (by decide +kernel)
private theorem p18467_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18467 65536 :=
  halves 18467 65536 (p18467_17 inv) (p84003_17 inv)
private def b51235_16 : Row314RegisteredPathCover.Tree Slot := (leaf 51235 16 w7 w132)
private theorem p51235_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51235 65536 :=
  cover inv provides shifted (by decide +kernel) b51235_16 51235 65536 (by decide +kernel)
private theorem p18467_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18467 32768 :=
  halves 18467 32768 (p18467_16 inv) (p51235_16 inv)
private theorem p2083_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 16384 :=
  halves 2083 16384 (p2083_15 inv) (p18467_15 inv)
private def b10275_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 10275 15 w7 w132) (leaf 26659 15 w130 w75))
private theorem p10275_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10275 16384 :=
  cover inv provides shifted (by decide +kernel) b10275_14 10275 16384 (by decide +kernel)
private theorem p2083_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 8192 :=
  halves 2083 8192 (p2083_14 inv) (p10275_14 inv)
private def b6179_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6179 19 w5 w139) (Row314RegisteredPathCover.Tree.branch (leaf 268323 20 w5 w224) (leaf 792611 20 w5 w27))) (Row314RegisteredPathCover.Tree.branch (leaf 137251 19 w169 w75) (leaf 399395 19 w79 w39)))
private theorem p6179_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6179 131072 :=
  cover inv provides shifted (by decide +kernel) b6179_17 6179 131072 (by decide +kernel)
private def b71715_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 71715 19 w79 w11) (Row314RegisteredPathCover.Tree.branch (leaf 333859 20 w5 w170) (leaf 858147 20 w5 w132))) (leaf 202787 18 w79 w39))
private theorem p71715_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71715 131072 :=
  cover inv provides shifted (by decide +kernel) b71715_17 71715 131072 (by decide +kernel)
private theorem p6179_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6179 65536 :=
  halves 6179 65536 (p6179_17 inv) (p71715_17 inv)
private def b38947_16 : Row314RegisteredPathCover.Tree Slot := (leaf 38947 16 w79 w19)
private theorem p38947_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38947 65536 :=
  cover inv provides shifted (by decide +kernel) b38947_16 38947 65536 (by decide +kernel)
private theorem p6179_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6179 32768 :=
  halves 6179 32768 (p6179_16 inv) (p38947_16 inv)
private def b22563_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22563 17 w79 w75) (leaf 88099 17 w79 w19)) (Row314RegisteredPathCover.Tree.branch (leaf 55331 17 w5 w132) (Row314RegisteredPathCover.Tree.branch (leaf 120867 18 w79 w193) (leaf 251939 18 w79 w75))))
private theorem p22563_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22563 32768 :=
  cover inv provides shifted (by decide +kernel) b22563_15 22563 32768 (by decide +kernel)
private theorem p6179_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6179 16384 :=
  halves 6179 16384 (p6179_15 inv) (p22563_15 inv)
private def b14371_14 : Row314RegisteredPathCover.Tree Slot := (leaf 14371 14 w7 w104)
private theorem p14371_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14371 16384 :=
  cover inv provides shifted (by decide +kernel) b14371_14 14371 16384 (by decide +kernel)
private theorem p6179_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6179 8192 :=
  halves 6179 8192 (p6179_14 inv) (p14371_14 inv)
private theorem p2083_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2083 4096 :=
  halves 2083 4096 (p2083_13 inv) (p6179_13 inv)
private theorem p35_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 2048 :=
  halves 35 2048 (p35_12 inv) (p2083_12 inv)
private def b1059_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1059 11 w5 w59)
private theorem p1059_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1059 2048 :=
  cover inv provides shifted (by decide +kernel) b1059_11 1059 2048 (by decide +kernel)
private theorem p35_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 1024 :=
  halves 35 1024 (p35_11 inv) (p1059_11 inv)
private def b547_15 : Row314RegisteredPathCover.Tree Slot := (leaf 547 15 w7 w11)
private theorem p547_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 547 32768 :=
  cover inv provides shifted (by decide +kernel) b547_15 547 32768 (by decide +kernel)
private def b16931_16 : Row314RegisteredPathCover.Tree Slot := (leaf 16931 16 w14 w40)
private theorem p16931_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16931 65536 :=
  cover inv provides shifted (by decide +kernel) b16931_16 16931 65536 (by decide +kernel)
private def b49699_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 49699 19 w5 w110) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 311843 23 w53 w48) (leaf 4506147 23 w53 w40)) (leaf 2408995 22 w34 w96)) (Row314RegisteredPathCover.Tree.branch (leaf 1360419 22 w53 w40) (leaf 3457571 22 w7 w145))) (leaf 836131 20 w79 w40)))
private theorem p49699_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49699 262144 :=
  cover inv provides shifted (by decide +kernel) b49699_18 49699 262144 (by decide +kernel)
private def b180771_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 180771 19 w53 w48) (leaf 442915 19 w36 w75))
private theorem p180771_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 180771 262144 :=
  cover inv provides shifted (by decide +kernel) b180771_18 180771 262144 (by decide +kernel)
private theorem p49699_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49699 131072 :=
  halves 49699 131072 (p49699_18 inv) (p180771_18 inv)
private def b115235_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 115235 20 w5 w116) (Row314RegisteredPathCover.Tree.branch (leaf 639523 21 w53 w39) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1688099 24 w53 w162) (leaf 10076707 24 w53 w48)) (Row314RegisteredPathCover.Tree.branch (leaf 5882403 24 w34 w162) (leaf 14271011 24 w34 w40))) (leaf 3785251 22 w152 w112))))
private theorem p115235_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115235 524288 :=
  cover inv provides shifted (by decide +kernel) b115235_19 115235 524288 (by decide +kernel)
private def b377379_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 377379 21 w53 w75) (leaf 1425955 21 w169 w40)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 901667 22 w36 w40) (leaf 2998819 22 w169 w40)) (leaf 1950243 21 w5 w116)))
private theorem p377379_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 377379 524288 :=
  cover inv provides shifted (by decide +kernel) b377379_19 377379 524288 (by decide +kernel)
private theorem p115235_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115235 262144 :=
  halves 115235 262144 (p115235_19 inv) (p377379_19 inv)
private def b246307_18 : Row314RegisteredPathCover.Tree Slot := (leaf 246307 18 w36 w75)
private theorem p246307_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 246307 262144 :=
  cover inv provides shifted (by decide +kernel) b246307_18 246307 262144 (by decide +kernel)
private theorem p115235_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115235 131072 :=
  halves 115235 131072 (p115235_18 inv) (p246307_18 inv)
private theorem p49699_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49699 65536 :=
  halves 49699 65536 (p49699_17 inv) (p115235_17 inv)
private theorem p16931_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16931 32768 :=
  halves 16931 32768 (p16931_16 inv) (p49699_16 inv)
private theorem p547_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 547 16384 :=
  halves 547 16384 (p547_15 inv) (p16931_15 inv)
private def b8739_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8739 15 w14 w40) (Row314RegisteredPathCover.Tree.branch (leaf 25123 16 w7 w11) (leaf 57891 16 w5 w78)))
private theorem p8739_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8739 16384 :=
  cover inv provides shifted (by decide +kernel) b8739_14 8739 16384 (by decide +kernel)
private theorem p547_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 547 8192 :=
  halves 547 8192 (p547_14 inv) (p8739_14 inv)
private def b4643_13 : Row314RegisteredPathCover.Tree Slot := (leaf 4643 13 w5 w59)
private theorem p4643_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4643 8192 :=
  cover inv provides shifted (by decide +kernel) b4643_13 4643 8192 (by decide +kernel)
private theorem p547_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 547 4096 :=
  halves 547 4096 (p547_13 inv) (p4643_13 inv)
private def b2595_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2595 13 w14 w40) (leaf 6691 13 w7 w11))
private theorem p2595_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2595 4096 :=
  cover inv provides shifted (by decide +kernel) b2595_12 2595 4096 (by decide +kernel)
private theorem p547_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 547 2048 :=
  halves 547 2048 (p547_12 inv) (p2595_12 inv)
private def b1571_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1571 12 w5 w59) (leaf 3619 12 w14 w40))
private theorem p1571_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1571 2048 :=
  cover inv provides shifted (by decide +kernel) b1571_11 1571 2048 (by decide +kernel)
private theorem p547_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 547 1024 :=
  halves 547 1024 (p547_11 inv) (p1571_11 inv)
private theorem p35_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 512 :=
  halves 35 512 (p35_10 inv) (p547_10 inv)
private def b291_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 291 10 w5 w43) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 803 12 w53 w76) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2851 14 w5 w27) (Row314RegisteredPathCover.Tree.branch (leaf 11043 15 w73 w133) (leaf 27427 15 w70 w40))) (leaf 6947 13 w36 w40))) (Row314RegisteredPathCover.Tree.branch (leaf 1827 12 w5 w78) (leaf 3875 12 w36 w40))))
private theorem p291_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 291 512 :=
  cover inv provides shifted (by decide +kernel) b291_9 291 512 (by decide +kernel)
private theorem p35_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 256 :=
  halves 35 256 (p35_9 inv) (p291_9 inv)
private def b163_8 : Row314RegisteredPathCover.Tree Slot := (leaf 163 8 w5 w23)
private theorem p163_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 163 256 :=
  cover inv provides shifted (by decide +kernel) b163_8 163 256 (by decide +kernel)
private theorem p35_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 128 :=
  halves 35 128 (p35_8 inv) (p163_8 inv)
private def b99_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 99 11 w34 w32) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1123 14 w70 w76) (Row314RegisteredPathCover.Tree.branch (leaf 9315 15 w34 w11) (leaf 25699 15 w5 w23))) (Row314RegisteredPathCover.Tree.branch (leaf 5219 14 w5 w23) (leaf 13411 14 w34 w11))) (leaf 3171 12 w34 w15)))
private theorem p99_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99 1024 :=
  cover inv provides shifted (by decide +kernel) b99_10 99 1024 (by decide +kernel)
private def b611_11 : Row314RegisteredPathCover.Tree Slot := (leaf 611 11 w5 w23)
private theorem p611_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 611 2048 :=
  cover inv provides shifted (by decide +kernel) b611_11 611 2048 (by decide +kernel)
private def b1635_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1635 12 w34 w32)
private theorem p1635_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1635 4096 :=
  cover inv provides shifted (by decide +kernel) b1635_12 1635 4096 (by decide +kernel)
private def b3683_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3683 14 w34 w15) (leaf 11875 14 w62 w76))
private theorem p3683_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3683 8192 :=
  cover inv provides shifted (by decide +kernel) b3683_13 3683 8192 (by decide +kernel)
private def b7779_14 : Row314RegisteredPathCover.Tree Slot := (leaf 7779 14 w5 w11)
private theorem p7779_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7779 16384 :=
  cover inv provides shifted (by decide +kernel) b7779_14 7779 16384 (by decide +kernel)
private def b15971_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15971 17 w5 w6) (Row314RegisteredPathCover.Tree.branch (leaf 81507 18 w70 w160) (Row314RegisteredPathCover.Tree.branch (leaf 212579 19 w70 w58) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 474723 21 w200 w96) (Row314RegisteredPathCover.Tree.branch (leaf 1523299 22 w70 w71) (leaf 3620451 22 w5 w71))) (Row314RegisteredPathCover.Tree.branch (leaf 999011 21 w5 w71) (leaf 2047587 21 w70 w71))))))
private theorem p15971_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15971 65536 :=
  cover inv provides shifted (by decide +kernel) b15971_16 15971 65536 (by decide +kernel)
private def b48739_16 : Row314RegisteredPathCover.Tree Slot := (leaf 48739 16 w34 w15)
private theorem p48739_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48739 65536 :=
  cover inv provides shifted (by decide +kernel) b48739_16 48739 65536 (by decide +kernel)
private theorem p15971_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15971 32768 :=
  halves 15971 32768 (p15971_16 inv) (p48739_16 inv)
private def b32355_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 32355 16 w62 w76) (Row314RegisteredPathCover.Tree.branch (leaf 65123 17 w34 w15) (leaf 130659 17 w5 w183)))
private theorem p32355_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32355 32768 :=
  cover inv provides shifted (by decide +kernel) b32355_15 32355 32768 (by decide +kernel)
private theorem p15971_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15971 16384 :=
  halves 15971 16384 (p15971_15 inv) (p32355_15 inv)
private theorem p7779_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7779 8192 :=
  halves 7779 8192 (p7779_14 inv) (p15971_14 inv)
private theorem p3683_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3683 4096 :=
  halves 3683 4096 (p3683_13 inv) (p7779_13 inv)
private theorem p1635_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1635 2048 :=
  halves 1635 2048 (p1635_12 inv) (p3683_12 inv)
private theorem p611_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 611 1024 :=
  halves 611 1024 (p611_11 inv) (p1635_11 inv)
private theorem p99_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99 512 :=
  halves 99 512 (p99_10 inv) (p611_10 inv)
private def b355_10 : Row314RegisteredPathCover.Tree Slot := (leaf 355 10 w5 w23)
private theorem p355_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 355 1024 :=
  cover inv provides shifted (by decide +kernel) b355_10 355 1024 (by decide +kernel)
private def b867_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 867 15 w5 w41) (leaf 17251 15 w5 w19)) (leaf 9059 14 w5 w118)) (Row314RegisteredPathCover.Tree.branch (leaf 4963 14 w5 w19) (leaf 13155 14 w5 w41))) (Row314RegisteredPathCover.Tree.branch (leaf 2915 13 w5 w19) (leaf 7011 13 w5 w41)))
private theorem p867_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 867 2048 :=
  cover inv provides shifted (by decide +kernel) b867_11 867 2048 (by decide +kernel)
private def b1891_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1891 12 w5 w41) (Row314RegisteredPathCover.Tree.branch (leaf 3939 13 w69 w32) (leaf 8035 13 w5 w110)))
private theorem p1891_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1891 2048 :=
  cover inv provides shifted (by decide +kernel) b1891_11 1891 2048 (by decide +kernel)
private theorem p867_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 867 1024 :=
  halves 867 1024 (p867_11 inv) (p1891_11 inv)
private theorem p355_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 355 512 :=
  halves 355 512 (p355_10 inv) (p867_10 inv)
private theorem p99_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99 256 :=
  halves 99 256 (p99_9 inv) (p355_9 inv)
private def b227_12 : Row314RegisteredPathCover.Tree Slot := (leaf 227 12 w73 w74)
private theorem p227_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 227 4096 :=
  cover inv provides shifted (by decide +kernel) b227_12 227 4096 (by decide +kernel)
private def b2275_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2275 13 w34 w40) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6371 15 w14 w40) (leaf 22755 15 w14 w32)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14563 16 w34 w144) (Row314RegisteredPathCover.Tree.branch (leaf 47331 17 w5 w27) (leaf 112867 17 w5 w180))) (Row314RegisteredPathCover.Tree.branch (leaf 30947 16 w14 w32) (leaf 63715 16 w14 w40)))))
private theorem p2275_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2275 4096 :=
  cover inv provides shifted (by decide +kernel) b2275_12 2275 4096 (by decide +kernel)
private theorem p227_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 227 2048 :=
  halves 227 2048 (p227_12 inv) (p2275_12 inv)
private def b1251_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1251 13 w5 w27) (leaf 5347 13 w5 w104))
private theorem p1251_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1251 4096 :=
  cover inv provides shifted (by decide +kernel) b1251_12 1251 4096 (by decide +kernel)
private def b3299_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3299 15 w5 w116) (leaf 19683 15 w5 w27))
private theorem p3299_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3299 16384 :=
  cover inv provides shifted (by decide +kernel) b3299_14 3299 16384 (by decide +kernel)
private def b11491_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 11491 15 w36 w32) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 27875 18 w5 w41) (leaf 158947 18 w5 w27)) (Row314RegisteredPathCover.Tree.branch (leaf 93411 18 w73 w74) (leaf 224483 18 w70 w96))) (Row314RegisteredPathCover.Tree.branch (leaf 60643 17 w5 w27) (leaf 126179 17 w5 w41))))
private theorem p11491_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11491 16384 :=
  cover inv provides shifted (by decide +kernel) b11491_14 11491 16384 (by decide +kernel)
private theorem p3299_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3299 8192 :=
  halves 3299 8192 (p3299_14 inv) (p11491_14 inv)
private def b7395_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7395 14 w5 w116) (leaf 15587 14 w5 w27))
private theorem p7395_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7395 8192 :=
  cover inv provides shifted (by decide +kernel) b7395_13 7395 8192 (by decide +kernel)
private theorem p3299_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3299 4096 :=
  halves 3299 4096 (p3299_13 inv) (p7395_13 inv)
private theorem p1251_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1251 2048 :=
  halves 1251 2048 (p1251_12 inv) (p3299_12 inv)
private theorem p227_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 227 1024 :=
  halves 227 1024 (p227_11 inv) (p1251_11 inv)
private def b739_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 739 19 w70 w58) (leaf 262883 19 w70 w216))
private theorem p739_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 262144 :=
  cover inv provides shifted (by decide +kernel) b739_18 739 262144 (by decide +kernel)
private def b131811_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 131811 19 w53 w80) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 393955 22 w126 w248) (leaf 2491107 22 w70 w253)) (Row314RegisteredPathCover.Tree.branch (leaf 1442531 22 w5 w78) (leaf 3539683 22 w70 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 918243 21 w70 w145) (leaf 1966819 21 w70 w80))))
private theorem p131811_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 131811 262144 :=
  cover inv provides shifted (by decide +kernel) b131811_18 131811 262144 (by decide +kernel)
private theorem p739_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 131072 :=
  halves 739 131072 (p739_18 inv) (p131811_18 inv)
private def b66275_17 : Row314RegisteredPathCover.Tree Slot := (leaf 66275 17 w5 w71)
private theorem p66275_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66275 131072 :=
  cover inv provides shifted (by decide +kernel) b66275_17 66275 131072 (by decide +kernel)
private theorem p739_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 65536 :=
  halves 739 65536 (p739_17 inv) (p66275_17 inv)
private def b33507_19 : Row314RegisteredPathCover.Tree Slot := (leaf 33507 19 w70 w48)
private theorem p33507_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33507 524288 :=
  cover inv provides shifted (by decide +kernel) b33507_19 33507 524288 (by decide +kernel)
private def b295651_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 295651 22 w53 w179) (leaf 2392803 22 w14 w80)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1344227 23 w70 w118) (leaf 5538531 23 w14 w248)) (Row314RegisteredPathCover.Tree.branch (leaf 3441379 23 w70 w23) (leaf 7635683 23 w70 w216)))) (Row314RegisteredPathCover.Tree.branch (leaf 819939 21 w14 w15) (leaf 1868515 21 w53 w179)))
private theorem p295651_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 295651 524288 :=
  cover inv provides shifted (by decide +kernel) b295651_19 295651 524288 (by decide +kernel)
private theorem p33507_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33507 262144 :=
  halves 33507 262144 (p33507_19 inv) (p295651_19 inv)
private def b164579_18 : Row314RegisteredPathCover.Tree Slot := (leaf 164579 18 w5 w71)
private theorem p164579_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164579 262144 :=
  cover inv provides shifted (by decide +kernel) b164579_18 164579 262144 (by decide +kernel)
private theorem p33507_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33507 131072 :=
  halves 33507 131072 (p33507_18 inv) (p164579_18 inv)
private def b99043_17 : Row314RegisteredPathCover.Tree Slot := (leaf 99043 17 w14 w32)
private theorem p99043_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99043 131072 :=
  cover inv provides shifted (by decide +kernel) b99043_17 99043 131072 (by decide +kernel)
private theorem p33507_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33507 65536 :=
  halves 33507 65536 (p33507_17 inv) (p99043_17 inv)
private theorem p739_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 32768 :=
  halves 739 32768 (p739_16 inv) (p33507_16 inv)
private def b17123_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 17123 16 w14 w32) (Row314RegisteredPathCover.Tree.branch (leaf 49891 17 w70 w116) (leaf 115427 17 w70 w19)))
private theorem p17123_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17123 32768 :=
  cover inv provides shifted (by decide +kernel) b17123_15 17123 32768 (by decide +kernel)
private theorem p739_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 16384 :=
  halves 739 16384 (p739_15 inv) (p17123_15 inv)
private def b8931_14 : Row314RegisteredPathCover.Tree Slot := (leaf 8931 14 w5 w76)
private theorem p8931_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8931 16384 :=
  cover inv provides shifted (by decide +kernel) b8931_14 8931 16384 (by decide +kernel)
private theorem p739_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 8192 :=
  halves 739 8192 (p739_14 inv) (p8931_14 inv)
private def b4835_14 : Row314RegisteredPathCover.Tree Slot := (leaf 4835 14 w72 w95)
private theorem p4835_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4835 16384 :=
  cover inv provides shifted (by decide +kernel) b4835_14 4835 16384 (by decide +kernel)
private def b13027_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13027 16 w34 w19) (leaf 45795 16 w34 w12))
private theorem p13027_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13027 32768 :=
  cover inv provides shifted (by decide +kernel) b13027_15 13027 32768 (by decide +kernel)
private def b29411_16 : Row314RegisteredPathCover.Tree Slot := (leaf 29411 16 w5 w71)
private theorem p29411_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29411 65536 :=
  cover inv provides shifted (by decide +kernel) b29411_16 29411 65536 (by decide +kernel)
private def b62179_18 : Row314RegisteredPathCover.Tree Slot := (leaf 62179 18 w34 w67)
private theorem p62179_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62179 262144 :=
  cover inv provides shifted (by decide +kernel) b62179_18 62179 262144 (by decide +kernel)
private def b193251_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 193251 20 w69 w32) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 717539 22 w5 w71) (leaf 2814691 22 w5 w259)) (leaf 1766115 21 w72 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 455395 20 w34 w37) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 979683 22 w72 w251) (leaf 3076835 22 w34 w78)) (leaf 2028259 21 w69 w32))))
private theorem p193251_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 193251 262144 :=
  cover inv provides shifted (by decide +kernel) b193251_18 193251 262144 (by decide +kernel)
private theorem p62179_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62179 131072 :=
  halves 62179 131072 (p62179_18 inv) (p193251_18 inv)
private def b127715_17 : Row314RegisteredPathCover.Tree Slot := (leaf 127715 17 w34 w19)
private theorem p127715_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127715 131072 :=
  cover inv provides shifted (by decide +kernel) b127715_17 127715 131072 (by decide +kernel)
private theorem p62179_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62179 65536 :=
  halves 62179 65536 (p62179_17 inv) (p127715_17 inv)
private theorem p29411_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29411 32768 :=
  halves 29411 32768 (p29411_16 inv) (p62179_16 inv)
private theorem p13027_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13027 16384 :=
  halves 13027 16384 (p13027_15 inv) (p29411_15 inv)
private theorem p4835_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4835 8192 :=
  halves 4835 8192 (p4835_14 inv) (p13027_14 inv)
private theorem p739_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 4096 :=
  halves 739 4096 (p739_13 inv) (p4835_13 inv)
private def b2787_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2787 18 w34 w19) (Row314RegisteredPathCover.Tree.branch (leaf 133859 19 w5 w104) (Row314RegisteredPathCover.Tree.branch (leaf 396003 20 w70 w193) (Row314RegisteredPathCover.Tree.branch (leaf 920291 21 w34 w160) (leaf 1968867 21 w70 w15)))))
private theorem p2787_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2787 131072 :=
  cover inv provides shifted (by decide +kernel) b2787_17 2787 131072 (by decide +kernel)
private def b68323_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 68323 19 w34 w19) (leaf 330467 19 w70 w75))
private theorem p68323_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 68323 262144 :=
  cover inv provides shifted (by decide +kernel) b68323_18 68323 262144 (by decide +kernel)
private def b199395_19 : Row314RegisteredPathCover.Tree Slot := (leaf 199395 19 w72 w12)
private theorem p199395_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 199395 524288 :=
  cover inv provides shifted (by decide +kernel) b199395_19 199395 524288 (by decide +kernel)
private def b461539_20 : Row314RegisteredPathCover.Tree Slot := (leaf 461539 20 w34 w19)
private theorem p461539_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 461539 1048576 :=
  cover inv provides shifted (by decide +kernel) b461539_20 461539 1048576 (by decide +kernel)
private def b985827_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 985827 23 w70 w96) (leaf 5180131 23 w70 w75)) (leaf 3082979 22 w5 w260))
private theorem p985827_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 985827 2097152 :=
  cover inv provides shifted (by decide +kernel) b985827_21 985827 2097152 (by decide +kernel)
private def b2034403_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2034403 24 w34 w15) (leaf 10423011 24 w84 w40)) (Row314RegisteredPathCover.Tree.branch (leaf 6228707 24 w5 w260) (Row314RegisteredPathCover.Tree.branch (leaf 14617315 25 w72 w15) (leaf 31394531 25 w84 w40)))) (leaf 4131555 22 w70 w75))
private theorem p2034403_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2034403 2097152 :=
  cover inv provides shifted (by decide +kernel) b2034403_21 2034403 2097152 (by decide +kernel)
private theorem p985827_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 985827 1048576 :=
  halves 985827 1048576 (p985827_21 inv) (p2034403_21 inv)
private theorem p461539_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 461539 524288 :=
  halves 461539 524288 (p461539_20 inv) (p985827_20 inv)
private theorem p199395_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 199395 262144 :=
  halves 199395 262144 (p199395_19 inv) (p461539_19 inv)
private theorem p68323_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 68323 131072 :=
  halves 68323 131072 (p68323_18 inv) (p199395_18 inv)
private theorem p2787_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2787 65536 :=
  halves 2787 65536 (p2787_17 inv) (p68323_17 inv)
private def b35555_16 : Row314RegisteredPathCover.Tree Slot := (leaf 35555 16 w72 w95)
private theorem p35555_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35555 65536 :=
  cover inv provides shifted (by decide +kernel) b35555_16 35555 65536 (by decide +kernel)
private theorem p2787_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2787 32768 :=
  halves 2787 32768 (p2787_16 inv) (p35555_16 inv)
private def b19171_16 : Row314RegisteredPathCover.Tree Slot := (leaf 19171 16 w34 w19)
private theorem p19171_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19171 65536 :=
  cover inv provides shifted (by decide +kernel) b19171_16 19171 65536 (by decide +kernel)
private def b51939_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 51939 20 w5 w12) (Row314RegisteredPathCover.Tree.branch (leaf 576227 21 w70 w48) (Row314RegisteredPathCover.Tree.branch (leaf 1624803 22 w34 w118) (Row314RegisteredPathCover.Tree.branch (leaf 3721955 23 w152 w225) (leaf 7916259 23 w152 w40))))) (Row314RegisteredPathCover.Tree.branch (leaf 314083 20 w70 w48) (leaf 838371 20 w152 w179)))
private theorem p51939_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51939 262144 :=
  cover inv provides shifted (by decide +kernel) b51939_18 51939 262144 (by decide +kernel)
private def b183011_19 : Row314RegisteredPathCover.Tree Slot := (leaf 183011 19 w5 w12)
private theorem p183011_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 183011 524288 :=
  cover inv provides shifted (by decide +kernel) b183011_19 183011 524288 (by decide +kernel)
private def b445155_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 445155 25 w152 w75) (leaf 17222371 25 w70 w277)) (leaf 8833763 24 w70 w41)) (leaf 4639459 23 w72 w54))
private theorem p445155_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445155 4194304 :=
  cover inv provides shifted (by decide +kernel) b445155_22 445155 4194304 (by decide +kernel)
private def b2542307_24 : Row314RegisteredPathCover.Tree Slot := (leaf 2542307 24 w72 w54)
private theorem p2542307_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2542307 16777216 :=
  cover inv provides shifted (by decide +kernel) b2542307_24 2542307 16777216 (by decide +kernel)
private def b10930915_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10930915 31 w70 w253) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1084672739 33 w5 w378) (Row314RegisteredPathCover.Tree.branch (leaf 5379640035 34 w126 w11) (leaf 13969574627 34 w5 w187))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3232156387 34 w126 w239) (leaf 11822090979 34 w5 w378)) (leaf 7527123683 33 w5 w384)))) (leaf 547801827 30 w200 w314))
private theorem p10930915_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10930915 536870912 :=
  cover inv provides shifted (by decide +kernel) b10930915_29 10930915 536870912 (by decide +kernel)
private def b279366371_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 279366371 31 w152 w32) (leaf 1353108195 31 w152 w239)) (Row314RegisteredPathCover.Tree.branch (leaf 816237283 31 w5 w358) (Row314RegisteredPathCover.Tree.branch (leaf 1889979107 32 w5 w278) (leaf 4037462755 32 w152 w32))))
private theorem p279366371_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 279366371 536870912 :=
  cover inv provides shifted (by decide +kernel) b279366371_29 279366371 536870912 (by decide +kernel)
private theorem p10930915_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10930915 268435456 :=
  halves 10930915 268435456 (p10930915_29 inv) (p279366371_29 inv)
private def b145148643_28 : Row314RegisteredPathCover.Tree Slot := (leaf 145148643 28 w70 w19)
private theorem p145148643_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 145148643 268435456 :=
  cover inv provides shifted (by decide +kernel) b145148643_28 145148643 268435456 (by decide +kernel)
private theorem p10930915_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10930915 134217728 :=
  halves 10930915 134217728 (p10930915_28 inv) (p145148643_28 inv)
private def b78039779_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 78039779 30 w5 w263) (Row314RegisteredPathCover.Tree.branch (leaf 614910691 31 w262 w239) (leaf 1688652515 31 w158 w314))) (leaf 346475235 29 w5 w278)) (leaf 212257507 28 w130 w95))
private theorem p78039779_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 78039779 134217728 :=
  cover inv provides shifted (by decide +kernel) b78039779_27 78039779 134217728 (by decide +kernel)
private theorem p10930915_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10930915 67108864 :=
  halves 10930915 67108864 (p10930915_27 inv) (p78039779_27 inv)
private def b44485347_26 : Row314RegisteredPathCover.Tree Slot := (leaf 44485347 26 w79 w32)
private theorem p44485347_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44485347 67108864 :=
  cover inv provides shifted (by decide +kernel) b44485347_26 44485347 67108864 (by decide +kernel)
private theorem p10930915_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10930915 33554432 :=
  halves 10930915 33554432 (p10930915_26 inv) (p44485347_26 inv)
private def b27708131_25 : Row314RegisteredPathCover.Tree Slot := (leaf 27708131 25 w73 w32)
private theorem p27708131_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27708131 33554432 :=
  cover inv provides shifted (by decide +kernel) b27708131_25 27708131 33554432 (by decide +kernel)
private theorem p10930915_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10930915 16777216 :=
  halves 10930915 16777216 (p10930915_25 inv) (p27708131_25 inv)
private theorem p2542307_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2542307 8388608 :=
  halves 2542307 8388608 (p2542307_24 inv) (p10930915_24 inv)
private def b6736611_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6736611 25 w72 w54) (leaf 23513827 25 w84 w32)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15125219 27 w70 w305) (leaf 82234083 27 w126 w75)) (leaf 48679651 26 w84 w32)) (Row314RegisteredPathCover.Tree.branch (leaf 31902435 26 w72 w54) (leaf 65456867 26 w126 w75))))
private theorem p6736611_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6736611 8388608 :=
  cover inv provides shifted (by decide +kernel) b6736611_23 6736611 8388608 (by decide +kernel)
private theorem p2542307_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2542307 4194304 :=
  halves 2542307 4194304 (p2542307_23 inv) (p6736611_23 inv)
private theorem p445155_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445155 2097152 :=
  halves 445155 2097152 (p445155_22 inv) (p2542307_22 inv)
private def b1493731_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1493731 21 w70 w225)
private theorem p1493731_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1493731 2097152 :=
  cover inv provides shifted (by decide +kernel) b1493731_21 1493731 2097152 (by decide +kernel)
private theorem p445155_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445155 1048576 :=
  halves 445155 1048576 (p445155_21 inv) (p1493731_21 inv)
private def b969443_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 969443 22 w70 w225) (Row314RegisteredPathCover.Tree.branch (leaf 3066595 23 w5 w260) (Row314RegisteredPathCover.Tree.branch (leaf 7260899 24 w14 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15649507 26 w5 w225) (leaf 49203939 26 w5 w299)) (leaf 32426723 25 w70 w117)))))
private theorem p969443_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 969443 2097152 :=
  cover inv provides shifted (by decide +kernel) b969443_21 969443 2097152 (by decide +kernel)
private def b2018019_23 : Row314RegisteredPathCover.Tree Slot := (leaf 2018019 23 w70 w225)
private theorem p2018019_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2018019 8388608 :=
  cover inv provides shifted (by decide +kernel) b2018019_23 2018019 8388608 (by decide +kernel)
private def b6212323_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6212323 26 w70 w48) (Row314RegisteredPathCover.Tree.branch (leaf 39766755 27 w53 w308) (Row314RegisteredPathCover.Tree.branch (leaf 106875619 28 w152 w179) (Row314RegisteredPathCover.Tree.branch (leaf 241093347 29 w114 w75) (leaf 509528803 29 w114 w161))))) (Row314RegisteredPathCover.Tree.branch (leaf 22989539 26 w126 w11) (leaf 56543971 26 w73 w74))) (leaf 14600931 24 w152 w161))
private theorem p6212323_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6212323 8388608 :=
  cover inv provides shifted (by decide +kernel) b6212323_23 6212323 8388608 (by decide +kernel)
private theorem p2018019_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2018019 4194304 :=
  halves 2018019 4194304 (p2018019_23 inv) (p6212323_23 inv)
private def b4115171_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4115171 23 w72 w140) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8309475 25 w5 w254) (leaf 25086691 25 w53 w293)) (leaf 16698083 24 w70 w225)))
private theorem p4115171_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4115171 4194304 :=
  cover inv provides shifted (by decide +kernel) b4115171_22 4115171 4194304 (by decide +kernel)
private theorem p2018019_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2018019 2097152 :=
  halves 2018019 2097152 (p2018019_22 inv) (p4115171_22 inv)
private theorem p969443_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 969443 1048576 :=
  halves 969443 1048576 (p969443_21 inv) (p2018019_21 inv)
private theorem p445155_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445155 524288 :=
  halves 445155 524288 (p445155_20 inv) (p969443_20 inv)
private theorem p183011_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 183011 262144 :=
  halves 183011 262144 (p183011_19 inv) (p445155_19 inv)
private theorem p51939_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51939 131072 :=
  halves 51939 131072 (p51939_18 inv) (p183011_18 inv)
private def b117475_17 : Row314RegisteredPathCover.Tree Slot := (leaf 117475 17 w70 w40)
private theorem p117475_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 117475 131072 :=
  cover inv provides shifted (by decide +kernel) b117475_17 117475 131072 (by decide +kernel)
private theorem p51939_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51939 65536 :=
  halves 51939 65536 (p51939_17 inv) (p117475_17 inv)
private theorem p19171_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19171 32768 :=
  halves 19171 32768 (p19171_16 inv) (p51939_16 inv)
private theorem p2787_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2787 16384 :=
  halves 2787 16384 (p2787_15 inv) (p19171_15 inv)
private def b10979_16 : Row314RegisteredPathCover.Tree Slot := (leaf 10979 16 w5 w23)
private theorem p10979_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10979 65536 :=
  cover inv provides shifted (by decide +kernel) b10979_16 10979 65536 (by decide +kernel)
private def b43747_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 43747 20 w34 w58) (Row314RegisteredPathCover.Tree.branch (leaf 568035 21 w5 w78) (leaf 1616611 21 w5 w37))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 305891 21 w34 w58) (leaf 1354467 21 w62 w112)) (leaf 830179 20 w5 w78)))
private theorem p43747_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43747 262144 :=
  cover inv provides shifted (by decide +kernel) b43747_18 43747 262144 (by decide +kernel)
private def b174819_19 : Row314RegisteredPathCover.Tree Slot := (leaf 174819 19 w5 w78)
private theorem p174819_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 174819 524288 :=
  cover inv provides shifted (by decide +kernel) b174819_19 174819 524288 (by decide +kernel)
private def b436963_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 436963 20 w5 w140) (Row314RegisteredPathCover.Tree.branch (leaf 961251 21 w34 w71) (Row314RegisteredPathCover.Tree.branch (leaf 2009827 22 w200 w179) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4106979 24 w70 w19) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12495587 26 w130 w161) (leaf 46050019 26 w5 w155)) (leaf 29272803 25 w200 w80))) (leaf 8301283 23 w34 w276)))))
private theorem p436963_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 436963 524288 :=
  cover inv provides shifted (by decide +kernel) b436963_19 436963 524288 (by decide +kernel)
private theorem p174819_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 174819 262144 :=
  halves 174819 262144 (p174819_19 inv) (p436963_19 inv)
private theorem p43747_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43747 131072 :=
  halves 43747 131072 (p43747_18 inv) (p174819_18 inv)
private def b109283_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 109283 18 w34 w58) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 240355 21 w5 w37) (leaf 1288931 21 w34 w37)) (Row314RegisteredPathCover.Tree.branch (leaf 764643 21 w53 w40) (leaf 1813219 21 w34 w243))) (Row314RegisteredPathCover.Tree.branch (leaf 502499 20 w5 w37) (leaf 1026787 20 w34 w37))))
private theorem p109283_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109283 131072 :=
  cover inv provides shifted (by decide +kernel) b109283_17 109283 131072 (by decide +kernel)
private theorem p43747_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43747 65536 :=
  halves 43747 65536 (p43747_17 inv) (p109283_17 inv)
private theorem p10979_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10979 32768 :=
  halves 10979 32768 (p10979_16 inv) (p43747_16 inv)
private def b27363_15 : Row314RegisteredPathCover.Tree Slot := (leaf 27363 15 w34 w19)
private theorem p27363_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27363 32768 :=
  cover inv provides shifted (by decide +kernel) b27363_15 27363 32768 (by decide +kernel)
private theorem p10979_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10979 16384 :=
  halves 10979 16384 (p10979_15 inv) (p27363_15 inv)
private theorem p2787_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2787 8192 :=
  halves 2787 8192 (p2787_14 inv) (p10979_14 inv)
private def b6883_13 : Row314RegisteredPathCover.Tree Slot := (leaf 6883 13 w5 w76)
private theorem p6883_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6883 8192 :=
  cover inv provides shifted (by decide +kernel) b6883_13 6883 8192 (by decide +kernel)
private theorem p2787_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2787 4096 :=
  halves 2787 4096 (p2787_13 inv) (p6883_13 inv)
private theorem p739_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 2048 :=
  halves 739 2048 (p739_12 inv) (p2787_12 inv)
private def b1763_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1763 15 w70 w116) (leaf 18147 15 w70 w19)) (leaf 9955 14 w70 w15))
private theorem p1763_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1763 8192 :=
  cover inv provides shifted (by decide +kernel) b1763_13 1763 8192 (by decide +kernel)
private def b5859_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5859 15 w130 w40) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22243 17 w5 w164) (leaf 87779 17 w5 w27)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 55011 18 w70 w40) (leaf 186083 18 w70 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 120547 18 w5 w27) (leaf 251619 18 w5 w164)))))
private theorem p5859_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5859 16384 :=
  cover inv provides shifted (by decide +kernel) b5859_14 5859 16384 (by decide +kernel)
private def b14051_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14051 15 w70 w15) (Row314RegisteredPathCover.Tree.branch (leaf 30435 16 w70 w11) (leaf 63203 16 w130 w40)))
private theorem p14051_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14051 16384 :=
  cover inv provides shifted (by decide +kernel) b14051_14 14051 16384 (by decide +kernel)
private theorem p5859_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5859 8192 :=
  halves 5859 8192 (p5859_14 inv) (p14051_14 inv)
private theorem p1763_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1763 4096 :=
  halves 1763 4096 (p1763_13 inv) (p5859_13 inv)
private def b3811_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3811 12 w5 w76)
private theorem p3811_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3811 4096 :=
  cover inv provides shifted (by decide +kernel) b3811_12 3811 4096 (by decide +kernel)
private theorem p1763_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1763 2048 :=
  halves 1763 2048 (p1763_12 inv) (p3811_12 inv)
private theorem p739_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 739 1024 :=
  halves 739 1024 (p739_11 inv) (p1763_11 inv)
private theorem p227_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 227 512 :=
  halves 227 512 (p227_10 inv) (p739_10 inv)
private def b483_9 : Row314RegisteredPathCover.Tree Slot := (leaf 483 9 w5 w23)
private theorem p483_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 483 512 :=
  cover inv provides shifted (by decide +kernel) b483_9 483 512 (by decide +kernel)
private theorem p227_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 227 256 :=
  halves 227 256 (p227_9 inv) (p483_9 inv)
private theorem p99_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99 128 :=
  halves 99 128 (p99_8 inv) (p227_8 inv)
private theorem p35_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35 64 :=
  halves 35 64 (p35_7 inv) (p99_7 inv)
private theorem p3_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 32 :=
  halves 3 32 (p3_6 inv) (p35_6 inv)
private def b19_7 : Row314RegisteredPathCover.Tree Slot := (leaf 19 7 w7 w21)
private theorem p19_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19 128 :=
  cover inv provides shifted (by decide +kernel) b19_7 19 128 (by decide +kernel)
private def b83_10 : Row314RegisteredPathCover.Tree Slot := (leaf 83 10 w5 w37)
private theorem p83_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 83 1024 :=
  cover inv provides shifted (by decide +kernel) b83_10 83 1024 (by decide +kernel)
private def b595_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 595 19 w34 w23) (leaf 262739 19 w34 w132)) (leaf 131667 18 w34 w117)) (Row314RegisteredPathCover.Tree.branch (leaf 66131 18 w34 w23) (leaf 197203 18 w34 w132))) (leaf 33363 16 w5 w48)) (leaf 16979 15 w53 w54)) (leaf 8787 14 w34 w15))
private theorem p595_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 595 8192 :=
  cover inv provides shifted (by decide +kernel) b595_13 595 8192 (by decide +kernel)
private def b4691_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4691 14 w5 w48) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12883 16 w34 w40) (leaf 45651 16 w34 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 29267 16 w14 w19) (leaf 62035 16 w14 w128))))
private theorem p4691_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4691 8192 :=
  cover inv provides shifted (by decide +kernel) b4691_13 4691 8192 (by decide +kernel)
private theorem p595_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 595 4096 :=
  halves 595 4096 (p595_13 inv) (p4691_13 inv)
private def b2643_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2643 15 w72 w128) (leaf 19027 15 w72 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10835 16 w73 w19) (leaf 43603 16 w5 w48)) (Row314RegisteredPathCover.Tree.branch (leaf 27219 16 w72 w54) (leaf 59987 16 w72 w128)))) (leaf 6739 13 w34 w15))
private theorem p2643_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2643 4096 :=
  cover inv provides shifted (by decide +kernel) b2643_12 2643 4096 (by decide +kernel)
private theorem p595_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 595 2048 :=
  halves 595 2048 (p595_12 inv) (p2643_12 inv)
private def b1619_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1619 13 w5 w38) (leaf 5715 13 w5 w27)) (leaf 3667 12 w34 w15))
private theorem p1619_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1619 2048 :=
  cover inv provides shifted (by decide +kernel) b1619_11 1619 2048 (by decide +kernel)
private theorem p595_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 595 1024 :=
  halves 595 1024 (p595_11 inv) (p1619_11 inv)
private theorem p83_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 83 512 :=
  halves 83 512 (p83_10 inv) (p595_10 inv)
private def b339_9 : Row314RegisteredPathCover.Tree Slot := (leaf 339 9 w34 w40)
private theorem p339_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 339 512 :=
  cover inv provides shifted (by decide +kernel) b339_9 339 512 (by decide +kernel)
private theorem p83_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 83 256 :=
  halves 83 256 (p83_9 inv) (p339_9 inv)
private def b211_10 : Row314RegisteredPathCover.Tree Slot := (leaf 211 10 w34 w15)
private theorem p211_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211 1024 :=
  cover inv provides shifted (by decide +kernel) b211_10 211 1024 (by decide +kernel)
private def b723_17 : Row314RegisteredPathCover.Tree Slot := (leaf 723 17 w5 w162)
private theorem p723_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 131072 :=
  cover inv provides shifted (by decide +kernel) b723_17 723 131072 (by decide +kernel)
private def b66259_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 66259 19 w130 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 328403 21 w53 w132) (leaf 1376979 21 w53 w15)) (leaf 852691 20 w53 w58))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 197331 20 w5 w154) (Row314RegisteredPathCover.Tree.branch (leaf 721619 21 w53 w40) (leaf 1770195 21 w5 w104))) (leaf 459475 19 w177 w74)))
private theorem p66259_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66259 131072 :=
  cover inv provides shifted (by decide +kernel) b66259_17 66259 131072 (by decide +kernel)
private theorem p723_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 65536 :=
  halves 723 65536 (p723_17 inv) (p66259_17 inv)
private def b33491_19 : Row314RegisteredPathCover.Tree Slot := (leaf 33491 19 w5 w199)
private theorem p33491_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33491 524288 :=
  cover inv provides shifted (by decide +kernel) b33491_19 33491 524288 (by decide +kernel)
private def b295635_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 295635 22 w126 w39) (leaf 2392787 22 w126 w128)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1344211 23 w126 w39) (leaf 5538515 23 w126 w128)) (leaf 3441363 22 w72 w123)))
private theorem p295635_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 295635 1048576 :=
  cover inv provides shifted (by decide +kernel) b295635_20 295635 1048576 (by decide +kernel)
private def b819923_24 : Row314RegisteredPathCover.Tree Slot := (leaf 819923 24 w186 w54)
private theorem p819923_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 819923 16777216 :=
  cover inv provides shifted (by decide +kernel) b819923_24 819923 16777216 (by decide +kernel)
private def b9208531_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 9208531 28 w72 w314) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 143426259 31 w72 w239) (leaf 1217168083 31 w79 w144)) (Row314RegisteredPathCover.Tree.branch (leaf 680297171 31 w5 w354) (leaf 1754038995 31 w53 w367))) (leaf 411861715 29 w5 w327)))
private theorem p9208531_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9208531 134217728 :=
  cover inv provides shifted (by decide +kernel) b9208531_27 9208531 134217728 (by decide +kernel)
private def b76317395_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 76317395 29 w5 w201) (leaf 344752851 29 w313 w75)) (leaf 210535123 28 w5 w327))
private theorem p76317395_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 76317395 134217728 :=
  cover inv provides shifted (by decide +kernel) b76317395_27 76317395 134217728 (by decide +kernel)
private theorem p9208531_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9208531 67108864 :=
  halves 9208531 67108864 (p9208531_27 inv) (p76317395_27 inv)
private def b42762963_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 42762963 27 w5 w227) (Row314RegisteredPathCover.Tree.branch (leaf 109871827 28 w5 w323) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 244089555 31 w111 w295) (leaf 1317831379 31 w5 w32)) (leaf 780960467 30 w111 w314)) (leaf 512525011 29 w111 w272))))
private theorem p42762963_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42762963 67108864 :=
  cover inv provides shifted (by decide +kernel) b42762963_26 42762963 67108864 (by decide +kernel)
private theorem p9208531_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9208531 33554432 :=
  halves 9208531 33554432 (p9208531_26 inv) (p42762963_26 inv)
private def b25985747_25 : Row314RegisteredPathCover.Tree Slot := (leaf 25985747 25 w70 w54)
private theorem p25985747_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25985747 33554432 :=
  cover inv provides shifted (by decide +kernel) b25985747_25 25985747 33554432 (by decide +kernel)
private theorem p9208531_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9208531 16777216 :=
  halves 9208531 16777216 (p9208531_25 inv) (p25985747_25 inv)
private theorem p819923_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 819923 8388608 :=
  halves 819923 8388608 (p819923_24 inv) (p9208531_24 inv)
private def b5014227_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5014227 27 w70 w54) (leaf 72123091 27 w53 w311))
private theorem p5014227_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5014227 67108864 :=
  cover inv provides shifted (by decide +kernel) b5014227_26 5014227 67108864 (by decide +kernel)
private def b38568659_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 38568659 28 w315 w75) (leaf 172786387 28 w5 w278))
private theorem p38568659_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38568659 134217728 :=
  cover inv provides shifted (by decide +kernel) b38568659_27 38568659 134217728 (by decide +kernel)
private def b105677523_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 105677523 29 w130 w96) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 374112979 31 w5 w278) (Row314RegisteredPathCover.Tree.branch (leaf 1447854803 32 w53 w372) (leaf 3595338451 32 w53 w368))) (Row314RegisteredPathCover.Tree.branch (leaf 910983891 31 w72 w295) (leaf 1984725715 31 w53 w368)))) (leaf 239895251 28 w72 w54))
private theorem p105677523_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 105677523 134217728 :=
  cover inv provides shifted (by decide +kernel) b105677523_27 105677523 134217728 (by decide +kernel)
private theorem p38568659_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38568659 67108864 :=
  halves 38568659 67108864 (p38568659_27 inv) (p105677523_27 inv)
private theorem p5014227_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5014227 33554432 :=
  halves 5014227 33554432 (p5014227_26 inv) (p38568659_26 inv)
private def b21791443_25 : Row314RegisteredPathCover.Tree Slot := (leaf 21791443 25 w186 w54)
private theorem p21791443_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21791443 33554432 :=
  cover inv provides shifted (by decide +kernel) b21791443_25 21791443 33554432 (by decide +kernel)
private theorem p5014227_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5014227 16777216 :=
  halves 5014227 16777216 (p5014227_25 inv) (p21791443_25 inv)
private def b13402835_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13402835 26 w53 w297) (leaf 46957267 26 w53 w39)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30180051 27 w53 w39) (leaf 97288915 27 w53 w273)) (leaf 63734483 26 w70 w273)))
private theorem p13402835_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13402835 16777216 :=
  cover inv provides shifted (by decide +kernel) b13402835_24 13402835 16777216 (by decide +kernel)
private theorem p5014227_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5014227 8388608 :=
  halves 5014227 8388608 (p5014227_24 inv) (p13402835_24 inv)
private theorem p819923_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 819923 4194304 :=
  halves 819923 4194304 (p819923_23 inv) (p5014227_23 inv)
private def b2917075_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2917075 24 w72 w273) (leaf 11305683 24 w130 w75)) (Row314RegisteredPathCover.Tree.branch (leaf 7111379 24 w53 w39) (leaf 15499987 24 w53 w273)))
private theorem p2917075_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2917075 4194304 :=
  cover inv provides shifted (by decide +kernel) b2917075_22 2917075 4194304 (by decide +kernel)
private theorem p819923_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 819923 2097152 :=
  halves 819923 2097152 (p819923_22 inv) (p2917075_22 inv)
private def b1868499_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1868499 24 w126 w228) (leaf 10257107 24 w126 w39)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6062803 25 w126 w39) (Row314RegisteredPathCover.Tree.branch (leaf 22840019 26 w79 w144) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 56394451 28 w5 w317) (leaf 190612179 28 w5 w326)) (leaf 123503315 27 w79 w123)))) (leaf 14451411 24 w72 w54)))
private theorem p1868499_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1868499 4194304 :=
  cover inv provides shifted (by decide +kernel) b1868499_22 1868499 4194304 (by decide +kernel)
private def b3965651_28 : Row314RegisteredPathCover.Tree Slot := (leaf 3965651 28 w111 w272)
private theorem p3965651_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 268435456 :=
  cover inv provides shifted (by decide +kernel) b3965651_28 3965651 268435456 (by decide +kernel)
private def b138183379_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 138183379 31 w5 w349) (leaf 1211925203 31 w114 w75)) (Row314RegisteredPathCover.Tree.branch (leaf 675054291 31 w126 w257) (Row314RegisteredPathCover.Tree.branch (leaf 1748796115 32 w5 w349) (leaf 3896279763 32 w62 w231))))
private theorem p138183379_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 138183379 536870912 :=
  cover inv provides shifted (by decide +kernel) b138183379_29 138183379 536870912 (by decide +kernel)
private def b406618835_31 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 406618835 32 w5 w359) (Row314RegisteredPathCover.Tree.branch (leaf 2554102483 33 w5 w282) (Row314RegisteredPathCover.Tree.branch (leaf 6849069779 34 w111 w314) (Row314RegisteredPathCover.Tree.branch (leaf 15439004371 35 w5 w327) (leaf 32618873555 35 w5 w391)))))
private theorem p406618835_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 406618835 2147483648 :=
  cover inv provides shifted (by decide +kernel) b406618835_31 406618835 2147483648 (by decide +kernel)
private def b1480360659_32 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1480360659 33 w5 w379) (leaf 5775327955 33 w186 w231))
private theorem p1480360659_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1480360659 4294967296 :=
  cover inv provides shifted (by decide +kernel) b1480360659_32 1480360659 4294967296 (by decide +kernel)
private def b3627844307_32 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3627844307 35 w62 w83) (leaf 20807713491 35 w53 w261)) (leaf 12217778899 34 w186 w231)) (Row314RegisteredPathCover.Tree.branch (leaf 7922811603 34 w5 w379) (Row314RegisteredPathCover.Tree.branch (leaf 16512746195 35 w84 w144) (Row314RegisteredPathCover.Tree.branch (leaf 33692615379 36 w138 w392) (leaf 68052353747 36 w84 w393)))))
private theorem p3627844307_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3627844307 4294967296 :=
  cover inv provides shifted (by decide +kernel) b3627844307_32 3627844307 4294967296 (by decide +kernel)
private theorem p1480360659_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1480360659 2147483648 :=
  halves 1480360659 2147483648 (p1480360659_32 inv) (p3627844307_32 inv)
private theorem p406618835_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 406618835 1073741824 :=
  halves 406618835 1073741824 (p406618835_31 inv) (p1480360659_31 inv)
private def b943489747_30 : Row314RegisteredPathCover.Tree Slot := (leaf 943489747 30 w114 w75)
private theorem p943489747_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 943489747 1073741824 :=
  cover inv provides shifted (by decide +kernel) b943489747_30 943489747 1073741824 (by decide +kernel)
private theorem p406618835_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 406618835 536870912 :=
  halves 406618835 536870912 (p406618835_30 inv) (p943489747_30 inv)
private theorem p138183379_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 138183379 268435456 :=
  halves 138183379 268435456 (p138183379_29 inv) (p406618835_29 inv)
private theorem p3965651_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 134217728 :=
  halves 3965651 134217728 (p3965651_28 inv) (p138183379_28 inv)
private def b71074515_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 71074515 34 w111 w269) (Row314RegisteredPathCover.Tree.branch (leaf 8661009107 35 w53 w117) (leaf 25840878291 35 w130 w269))) (leaf 4366041811 33 w186 w269)) (leaf 2218558163 32 w79 w257)) (Row314RegisteredPathCover.Tree.branch (leaf 1144816339 32 w53 w371) (Row314RegisteredPathCover.Tree.branch (leaf 3292299987 33 w53 w257) (leaf 7587267283 33 w53 w366))))
private theorem p71074515_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71074515 1073741824 :=
  cover inv provides shifted (by decide +kernel) b71074515_30 71074515 1073741824 (by decide +kernel)
private def b607945427_30 : Row314RegisteredPathCover.Tree Slot := (leaf 607945427 30 w200 w257)
private theorem p607945427_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 607945427 1073741824 :=
  cover inv provides shifted (by decide +kernel) b607945427_30 607945427 1073741824 (by decide +kernel)
private theorem p71074515_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71074515 536870912 :=
  halves 71074515 536870912 (p71074515_30 inv) (p607945427_30 inv)
private def b339509971_29 : Row314RegisteredPathCover.Tree Slot := (leaf 339509971 29 w111 w272)
private theorem p339509971_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 339509971 536870912 :=
  cover inv provides shifted (by decide +kernel) b339509971_29 339509971 536870912 (by decide +kernel)
private theorem p71074515_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71074515 268435456 :=
  halves 71074515 268435456 (p71074515_29 inv) (p339509971_29 inv)
private def b205292243_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 205292243 30 w111 w272) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 742163155 32 w126 w32) (leaf 2889646803 32 w5 w27)) (leaf 1815904979 31 w130 w269)))
private theorem p205292243_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205292243 536870912 :=
  cover inv provides shifted (by decide +kernel) b205292243_29 205292243 536870912 (by decide +kernel)
private def b473727699_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 473727699 33 w114 w75) (Row314RegisteredPathCover.Tree.branch (leaf 4768694995 34 w200 w257) (leaf 13358629587 34 w5 w282))) (Row314RegisteredPathCover.Tree.branch (leaf 2621211347 33 w53 w269) (leaf 6916178643 33 w200 w257))) (leaf 1547469523 31 w111 w272)) (leaf 1010598611 30 w177 w133))
private theorem p473727699_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 473727699 536870912 :=
  cover inv provides shifted (by decide +kernel) b473727699_29 473727699 536870912 (by decide +kernel)
private theorem p205292243_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205292243 268435456 :=
  halves 205292243 268435456 (p205292243_29 inv) (p473727699_29 inv)
private theorem p71074515_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71074515 134217728 :=
  halves 71074515 134217728 (p71074515_28 inv) (p205292243_28 inv)
private theorem p3965651_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 67108864 :=
  halves 3965651 67108864 (p3965651_27 inv) (p71074515_27 inv)
private def b37520083_27 : Row314RegisteredPathCover.Tree Slot := (leaf 37520083 27 w111 w112)
private theorem p37520083_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37520083 134217728 :=
  cover inv provides shifted (by decide +kernel) b37520083_27 37520083 134217728 (by decide +kernel)
private def b104628947_28 : Row314RegisteredPathCover.Tree Slot := (leaf 104628947 28 w5 w228)
private theorem p104628947_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 104628947 268435456 :=
  cover inv provides shifted (by decide +kernel) b104628947_28 104628947 268435456 (by decide +kernel)
private def b238846675_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 238846675 29 w5 w282) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 507282131 34 w5 w386) (leaf 9097216723 34 w5 w360)) (leaf 4802249427 33 w5 w382)) (leaf 2654765779 32 w186 w83)) (Row314RegisteredPathCover.Tree.branch (leaf 1581023955 32 w5 w360) (leaf 3728507603 32 w5 w375))) (leaf 1044153043 30 w5 w357)))
private theorem p238846675_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 238846675 268435456 :=
  cover inv provides shifted (by decide +kernel) b238846675_28 238846675 268435456 (by decide +kernel)
private theorem p104628947_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 104628947 134217728 :=
  halves 104628947 134217728 (p104628947_28 inv) (p238846675_28 inv)
private theorem p37520083_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37520083 67108864 :=
  halves 37520083 67108864 (p37520083_27 inv) (p104628947_27 inv)
private theorem p3965651_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 33554432 :=
  halves 3965651 33554432 (p3965651_26 inv) (p37520083_26 inv)
private def b20742867_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20742867 30 w130 w295) (Row314RegisteredPathCover.Tree.branch (leaf 557613779 31 w111 w272) (Row314RegisteredPathCover.Tree.branch (leaf 1631355603 32 w126 w373) (leaf 3778839251 32 w126 w273)))) (leaf 289178323 29 w315 w75)) (leaf 154960595 28 w169 w54))
private theorem p20742867_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20742867 134217728 :=
  cover inv provides shifted (by decide +kernel) b20742867_27 20742867 134217728 (by decide +kernel)
private def b87851731_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 87851731 32 w200 w272) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2235335379 34 w114 w75) (leaf 10825269971 34 w114 w295)) (leaf 6530302675 33 w72 w272))) (leaf 1161593555 31 w186 w272)) (leaf 624722643 30 w72 w257))
private theorem p87851731_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 87851731 536870912 :=
  cover inv provides shifted (by decide +kernel) b87851731_29 87851731 536870912 (by decide +kernel)
private def b356287187_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 356287187 30 w186 w257) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 893158099 32 w72 w75) (leaf 3040641747 32 w130 w75)) (leaf 1966899923 31 w72 w257)))
private theorem p356287187_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 356287187 536870912 :=
  cover inv provides shifted (by decide +kernel) b356287187_29 356287187 536870912 (by decide +kernel)
private theorem p87851731_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 87851731 268435456 :=
  halves 87851731 268435456 (p87851731_29 inv) (p356287187_29 inv)
private def b222069459_29 : Row314RegisteredPathCover.Tree Slot := (leaf 222069459 29 w138 w257)
private theorem p222069459_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 222069459 536870912 :=
  cover inv provides shifted (by decide +kernel) b222069459_29 222069459 536870912 (by decide +kernel)
private def b490504915_31 : Row314RegisteredPathCover.Tree Slot := (leaf 490504915 31 w130 w75)
private theorem p490504915_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 490504915 2147483648 :=
  cover inv provides shifted (by decide +kernel) b490504915_31 490504915 2147483648 (by decide +kernel)
private def b1564246739_32 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1564246739 33 w111 w257) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5859214035 35 w84 w54) (leaf 23039083219 35 w84 w390)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14449148627 36 w84 w390) (leaf 48808886995 36 w84 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31629017811 37 w84 w390) (leaf 100348494547 37 w84 w54)) (leaf 65988756179 36 w53 w385)))))
private theorem p1564246739_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1564246739 4294967296 :=
  cover inv provides shifted (by decide +kernel) b1564246739_32 1564246739 4294967296 (by decide +kernel)
private def b3711730387_32 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3711730387 34 w364 w272) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12301664979 36 w84 w54) (leaf 46661403347 36 w84 w355)) (leaf 29481534163 35 w84 w144))) (Row314RegisteredPathCover.Tree.branch (leaf 8006697683 34 w111 w257) (leaf 16596632275 34 w169 w295)))
private theorem p3711730387_32 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3711730387 4294967296 :=
  cover inv provides shifted (by decide +kernel) b3711730387_32 3711730387 4294967296 (by decide +kernel)
private theorem p1564246739_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1564246739 2147483648 :=
  halves 1564246739 2147483648 (p1564246739_32 inv) (p3711730387_32 inv)
private theorem p490504915_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 490504915 1073741824 :=
  halves 490504915 1073741824 (p490504915_31 inv) (p1564246739_31 inv)
private def b1027375827_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1027375827 31 w111 w350) (Row314RegisteredPathCover.Tree.branch (leaf 2101117651 32 w84 w350) (leaf 4248601299 32 w84 w54)))
private theorem p1027375827_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1027375827 1073741824 :=
  cover inv provides shifted (by decide +kernel) b1027375827_30 1027375827 1073741824 (by decide +kernel)
private theorem p490504915_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 490504915 536870912 :=
  halves 490504915 536870912 (p490504915_30 inv) (p1027375827_30 inv)
private theorem p222069459_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 222069459 268435456 :=
  halves 222069459 268435456 (p222069459_29 inv) (p490504915_29 inv)
private theorem p87851731_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 87851731 134217728 :=
  halves 87851731 134217728 (p87851731_28 inv) (p222069459_28 inv)
private theorem p20742867_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20742867 67108864 :=
  halves 20742867 67108864 (p20742867_27 inv) (p87851731_27 inv)
private def b54297299_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54297299 30 w5 w349) (Row314RegisteredPathCover.Tree.branch (leaf 591168211 31 w5 w165) (leaf 1664910035 31 w5 w365))) (leaf 322732755 29 w72 w272)) (leaf 188515027 28 w186 w272)) (Row314RegisteredPathCover.Tree.branch (leaf 121406163 28 w130 w75) (leaf 255623891 28 w126 w32)))
private theorem p54297299_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54297299 67108864 :=
  cover inv provides shifted (by decide +kernel) b54297299_26 54297299 67108864 (by decide +kernel)
private theorem p20742867_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20742867 33554432 :=
  halves 20742867 33554432 (p20742867_26 inv) (p54297299_26 inv)
private theorem p3965651_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 16777216 :=
  halves 3965651 16777216 (p3965651_25 inv) (p20742867_25 inv)
private def b12354259_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12354259 28 w126 w32) (leaf 146571987 28 w126 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 79463123 29 w72 w54) (leaf 347898579 29 w72 w344)) (leaf 213680851 28 w5 w328))) (Row314RegisteredPathCover.Tree.branch (leaf 45908691 27 w126 w39) (leaf 113017555 27 w126 w123)))
private theorem p12354259_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12354259 33554432 :=
  cover inv provides shifted (by decide +kernel) b12354259_25 12354259 33554432 (by decide +kernel)
private def b29131475_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 29131475 26 w126 w39) (leaf 62685907 26 w126 w273))
private theorem p29131475_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29131475 33554432 :=
  cover inv provides shifted (by decide +kernel) b29131475_25 29131475 33554432 (by decide +kernel)
private theorem p12354259_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12354259 16777216 :=
  halves 12354259 16777216 (p12354259_25 inv) (p29131475_25 inv)
private theorem p3965651_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 8388608 :=
  halves 3965651 8388608 (p3965651_24 inv) (p12354259_24 inv)
private def b8159955_23 : Row314RegisteredPathCover.Tree Slot := (leaf 8159955 23 w72 w54)
private theorem p8159955_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8159955 8388608 :=
  cover inv provides shifted (by decide +kernel) b8159955_23 8159955 8388608 (by decide +kernel)
private theorem p3965651_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3965651 4194304 :=
  halves 3965651 4194304 (p3965651_23 inv) (p8159955_23 inv)
private theorem p1868499_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1868499 2097152 :=
  halves 1868499 2097152 (p1868499_22 inv) (p3965651_22 inv)
private theorem p819923_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 819923 1048576 :=
  halves 819923 1048576 (p819923_21 inv) (p1868499_21 inv)
private theorem p295635_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 295635 524288 :=
  halves 295635 524288 (p295635_20 inv) (p819923_20 inv)
private theorem p33491_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33491 262144 :=
  halves 33491 262144 (p33491_19 inv) (p295635_19 inv)
private def b164563_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 164563 22 w5 w199) (leaf 2261715 22 w53 w39))
private theorem p164563_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164563 2097152 :=
  cover inv provides shifted (by decide +kernel) b164563_21 164563 2097152 (by decide +kernel)
private def b1213139_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1213139 23 w5 w199) (leaf 5407443 23 w53 w39))
private theorem p1213139_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1213139 4194304 :=
  cover inv provides shifted (by decide +kernel) b1213139_22 1213139 4194304 (by decide +kernel)
private def b3310291_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3310291 26 w200 w112) (leaf 36864723 26 w200 w295)) (leaf 20087507 25 w5 w199)) (Row314RegisteredPathCover.Tree.branch (leaf 11698899 25 w129 w112) (leaf 28476115 25 w200 w295))) (Row314RegisteredPathCover.Tree.branch (leaf 7504595 24 w53 w39) (leaf 15893203 24 w5 w199)))
private theorem p3310291_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3310291 4194304 :=
  cover inv provides shifted (by decide +kernel) b3310291_22 3310291 4194304 (by decide +kernel)
private theorem p1213139_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1213139 2097152 :=
  halves 1213139 2097152 (p1213139_22 inv) (p3310291_22 inv)
private theorem p164563_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164563 1048576 :=
  halves 164563 1048576 (p164563_21 inv) (p1213139_21 inv)
private def b688851_21 : Row314RegisteredPathCover.Tree Slot := (leaf 688851 21 w5 w199)
private theorem p688851_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 688851 2097152 :=
  cover inv provides shifted (by decide +kernel) b688851_21 688851 2097152 (by decide +kernel)
private def b1737427_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1737427 26 w72 w23) (Row314RegisteredPathCover.Tree.branch (leaf 35291859 27 w72 w172) (leaf 102400723 27 w72 w110))) (Row314RegisteredPathCover.Tree.branch (leaf 18514643 26 w186 w112) (leaf 52069075 26 w72 w145))) (leaf 10126035 24 w72 w39))
private theorem p1737427_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1737427 8388608 :=
  cover inv provides shifted (by decide +kernel) b1737427_23 1737427 8388608 (by decide +kernel)
private def b5931731_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5931731 26 w53 w39) (leaf 39486163 26 w53 w112))
private theorem p5931731_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5931731 33554432 :=
  cover inv provides shifted (by decide +kernel) b5931731_25 5931731 33554432 (by decide +kernel)
private def b22708947_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22708947 27 w53 w112) (leaf 89817811 27 w5 w27)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 56263379 28 w53 w272) (leaf 190481107 28 w53 w39)) (Row314RegisteredPathCover.Tree.branch (leaf 123372243 28 w5 w27) (Row314RegisteredPathCover.Tree.branch (leaf 257589971 29 w53 w272) (leaf 526025427 29 w53 w39)))))
private theorem p22708947_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22708947 33554432 :=
  cover inv provides shifted (by decide +kernel) b22708947_25 22708947 33554432 (by decide +kernel)
private theorem p5931731_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5931731 16777216 :=
  halves 5931731 16777216 (p5931731_25 inv) (p22708947_25 inv)
private def b14320339_24 : Row314RegisteredPathCover.Tree Slot := (leaf 14320339 24 w186 w112)
private theorem p14320339_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14320339 16777216 :=
  cover inv provides shifted (by decide +kernel) b14320339_24 14320339 16777216 (by decide +kernel)
private theorem p5931731_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5931731 8388608 :=
  halves 5931731 8388608 (p5931731_24 inv) (p14320339_24 inv)
private theorem p1737427_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1737427 4194304 :=
  halves 1737427 4194304 (p1737427_23 inv) (p5931731_23 inv)
private def b3834579_23 : Row314RegisteredPathCover.Tree Slot := (leaf 3834579 23 w186 w272)
private theorem p3834579_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3834579 8388608 :=
  cover inv provides shifted (by decide +kernel) b3834579_23 3834579 8388608 (by decide +kernel)
private def b8028883_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8028883 27 w130 w304) (leaf 75137747 27 w186 w273))
private theorem p8028883_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8028883 67108864 :=
  cover inv provides shifted (by decide +kernel) b8028883_26 8028883 67108864 (by decide +kernel)
private def b41583315_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 41583315 33 w130 w261) (leaf 4336550611 33 w111 w381)) (Row314RegisteredPathCover.Tree.branch (leaf 2189066963 33 w5 w240) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6484034259 35 w111 w389) (leaf 23663903443 35 w111 w83)) (Row314RegisteredPathCover.Tree.branch (leaf 15073968851 35 w130 w261) (leaf 32253838035 35 w130 w320))))) (leaf 1115325139 31 w111 w76))
private theorem p41583315_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 41583315 1073741824 :=
  cover inv provides shifted (by decide +kernel) b41583315_30 41583315 1073741824 (by decide +kernel)
private def b578454227_30 : Row314RegisteredPathCover.Tree Slot := (leaf 578454227 30 w62 w54)
private theorem p578454227_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 578454227 1073741824 :=
  cover inv provides shifted (by decide +kernel) b578454227_30 578454227 1073741824 (by decide +kernel)
private theorem p41583315_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 41583315 536870912 :=
  halves 41583315 536870912 (p41583315_30 inv) (p578454227_30 inv)
private def b310018771_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 310018771 31 w62 w54) (Row314RegisteredPathCover.Tree.branch (leaf 1383760595 32 w130 w83) (leaf 3531244243 32 w5 w27))) (Row314RegisteredPathCover.Tree.branch (leaf 846889683 31 w130 w83) (Row314RegisteredPathCover.Tree.branch (leaf 1920631507 32 w130 w371) (leaf 4068115155 32 w5 w376))))
private theorem p310018771_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 310018771 536870912 :=
  cover inv provides shifted (by decide +kernel) b310018771_29 310018771 536870912 (by decide +kernel)
private theorem p41583315_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 41583315 268435456 :=
  halves 41583315 268435456 (p41583315_29 inv) (p310018771_29 inv)
private def b175801043_28 : Row314RegisteredPathCover.Tree Slot := (leaf 175801043 28 w130 w240)
private theorem p175801043_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175801043 268435456 :=
  cover inv provides shifted (by decide +kernel) b175801043_28 175801043 268435456 (by decide +kernel)
private theorem p41583315_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 41583315 134217728 :=
  halves 41583315 134217728 (p41583315_28 inv) (p175801043_28 inv)
private def b108692179_27 : Row314RegisteredPathCover.Tree Slot := (leaf 108692179 27 w111 w112)
private theorem p108692179_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 108692179 134217728 :=
  cover inv provides shifted (by decide +kernel) b108692179_27 108692179 134217728 (by decide +kernel)
private theorem p41583315_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 41583315 67108864 :=
  halves 41583315 67108864 (p41583315_27 inv) (p108692179_27 inv)
private theorem p8028883_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8028883 33554432 :=
  halves 8028883 33554432 (p8028883_26 inv) (p41583315_26 inv)
private def b24806099_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24806099 27 w200 w112) (Row314RegisteredPathCover.Tree.branch (leaf 91914963 28 w186 w83) (Row314RegisteredPathCover.Tree.branch (leaf 226132691 29 w126 w39) (leaf 494568147 29 w130 w304)))) (leaf 58360531 26 w111 w112))
private theorem p24806099_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24806099 33554432 :=
  cover inv provides shifted (by decide +kernel) b24806099_25 24806099 33554432 (by decide +kernel)
private theorem p8028883_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8028883 16777216 :=
  halves 8028883 16777216 (p8028883_25 inv) (p24806099_25 inv)
private def b16417491_24 : Row314RegisteredPathCover.Tree Slot := (leaf 16417491 24 w72 w272)
private theorem p16417491_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16417491 16777216 :=
  cover inv provides shifted (by decide +kernel) b16417491_24 16417491 16777216 (by decide +kernel)
private theorem p8028883_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8028883 8388608 :=
  halves 8028883 8388608 (p8028883_24 inv) (p16417491_24 inv)
private theorem p3834579_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3834579 4194304 :=
  halves 3834579 4194304 (p3834579_23 inv) (p8028883_23 inv)
private theorem p1737427_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1737427 2097152 :=
  halves 1737427 2097152 (p1737427_22 inv) (p3834579_22 inv)
private theorem p688851_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 688851 1048576 :=
  halves 688851 1048576 (p688851_21 inv) (p1737427_21 inv)
private theorem p164563_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164563 524288 :=
  halves 164563 524288 (p164563_20 inv) (p688851_20 inv)
private def b426707_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 426707 20 w5 w199) (leaf 950995 20 w79 w128))
private theorem p426707_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 426707 524288 :=
  cover inv provides shifted (by decide +kernel) b426707_19 426707 524288 (by decide +kernel)
private theorem p164563_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164563 262144 :=
  halves 164563 262144 (p164563_19 inv) (p426707_19 inv)
private theorem p33491_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33491 131072 :=
  halves 33491 131072 (p33491_18 inv) (p164563_18 inv)
private def b99027_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 99027 21 w72 w54) (Row314RegisteredPathCover.Tree.branch (leaf 1147603 22 w5 w27) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3244755 24 w53 w19) (leaf 11633363 24 w53 w123)) (leaf 7439059 23 w36 w123))))
private theorem p99027_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99027 1048576 :=
  cover inv provides shifted (by decide +kernel) b99027_20 99027 1048576 (by decide +kernel)
private def b623315_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 623315 21 w5 w27) (Row314RegisteredPathCover.Tree.branch (leaf 1671891 22 w72 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3769043 24 w53 w75) (leaf 12157651 24 w5 w227)) (leaf 7963347 23 w69 w75))))
private theorem p623315_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 623315 1048576 :=
  cover inv provides shifted (by decide +kernel) b623315_20 623315 1048576 (by decide +kernel)
private theorem p99027_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99027 524288 :=
  halves 99027 524288 (p99027_20 inv) (p623315_20 inv)
private def b361171_23 : Row314RegisteredPathCover.Tree Slot := (leaf 361171 23 w5 w264)
private theorem p361171_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 361171 8388608 :=
  cover inv provides shifted (by decide +kernel) b361171_23 361171 8388608 (by decide +kernel)
private def b4555475_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4555475 25 w53 w39) (Row314RegisteredPathCover.Tree.branch (leaf 21332691 26 w72 w83) (leaf 54887123 26 w302 w144))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12944083 27 w262 w163) (leaf 80052947 27 w53 w272)) (leaf 46498515 26 w84 w75)) (Row314RegisteredPathCover.Tree.branch (leaf 29721299 26 w53 w272) (leaf 63275731 26 w53 w39))))
private theorem p4555475_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4555475 8388608 :=
  cover inv provides shifted (by decide +kernel) b4555475_23 4555475 8388608 (by decide +kernel)
private theorem p361171_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 361171 4194304 :=
  halves 361171 4194304 (p361171_23 inv) (p4555475_23 inv)
private def b2458323_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2458323 25 w14 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19235539 27 w5 w264) (leaf 86344403 27 w5 w27)) (leaf 52789971 26 w186 w112))) (Row314RegisteredPathCover.Tree.branch (leaf 10846931 25 w5 w264) (leaf 27624147 25 w5 w27)))
private theorem p2458323_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2458323 8388608 :=
  cover inv provides shifted (by decide +kernel) b2458323_23 2458323 8388608 (by decide +kernel)
private def b6652627_24 : Row314RegisteredPathCover.Tree Slot := (leaf 6652627 24 w5 w264)
private theorem p6652627_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6652627 16777216 :=
  cover inv provides shifted (by decide +kernel) b6652627_24 6652627 16777216 (by decide +kernel)
private def b15041235_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15041235 29 w5 w252) (leaf 283476691 29 w5 w321)) (leaf 149258963 28 w302 w144)) (Row314RegisteredPathCover.Tree.branch (leaf 82150099 28 w5 w321) (leaf 216367827 28 w5 w252))) (Row314RegisteredPathCover.Tree.branch (leaf 48595667 27 w5 w309) (leaf 115704531 27 w5 w252))) (leaf 31818451 25 w85 w83))
private theorem p15041235_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15041235 16777216 :=
  cover inv provides shifted (by decide +kernel) b15041235_24 15041235 16777216 (by decide +kernel)
private theorem p6652627_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6652627 8388608 :=
  halves 6652627 8388608 (p6652627_24 inv) (p15041235_24 inv)
private theorem p2458323_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2458323 4194304 :=
  halves 2458323 4194304 (p2458323_23 inv) (p6652627_23 inv)
private theorem p361171_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 361171 2097152 :=
  halves 361171 2097152 (p361171_22 inv) (p2458323_22 inv)
private def b1409747_23 : Row314RegisteredPathCover.Tree Slot := (leaf 1409747 23 w5 w27)
private theorem p1409747_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1409747 8388608 :=
  cover inv provides shifted (by decide +kernel) b1409747_23 1409747 8388608 (by decide +kernel)
private def b5604051_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5604051 26 w53 w40) (leaf 39158483 26 w53 w228)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22381267 28 w72 w54) (leaf 156598995 28 w72 w240)) (Row314RegisteredPathCover.Tree.branch (leaf 89490131 28 w53 w40) (leaf 223707859 28 w53 w228))) (Row314RegisteredPathCover.Tree.branch (leaf 55935699 27 w53 w40) (leaf 123044563 27 w53 w272))))
private theorem p5604051_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5604051 16777216 :=
  cover inv provides shifted (by decide +kernel) b5604051_24 5604051 16777216 (by decide +kernel)
private def b13992659_24 : Row314RegisteredPathCover.Tree Slot := (leaf 13992659 24 w72 w272)
private theorem p13992659_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13992659 16777216 :=
  cover inv provides shifted (by decide +kernel) b13992659_24 13992659 16777216 (by decide +kernel)
private theorem p5604051_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5604051 8388608 :=
  halves 5604051 8388608 (p5604051_24 inv) (p13992659_24 inv)
private theorem p1409747_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1409747 4194304 :=
  halves 1409747 4194304 (p1409747_23 inv) (p5604051_23 inv)
private def b3506899_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3506899 25 w5 w282) (leaf 20284115 25 w5 w27)) (leaf 11895507 24 w53 w128)) (Row314RegisteredPathCover.Tree.branch (leaf 7701203 24 w5 w282) (leaf 16089811 24 w5 w27)))
private theorem p3506899_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3506899 4194304 :=
  cover inv provides shifted (by decide +kernel) b3506899_22 3506899 4194304 (by decide +kernel)
private theorem p1409747_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1409747 2097152 :=
  halves 1409747 2097152 (p1409747_22 inv) (p3506899_22 inv)
private theorem p361171_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 361171 1048576 :=
  halves 361171 1048576 (p361171_21 inv) (p1409747_21 inv)
private def b885459_20 : Row314RegisteredPathCover.Tree Slot := (leaf 885459 20 w72 w54)
private theorem p885459_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 885459 1048576 :=
  cover inv provides shifted (by decide +kernel) b885459_20 885459 1048576 (by decide +kernel)
private theorem p361171_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 361171 524288 :=
  halves 361171 524288 (p361171_20 inv) (p885459_20 inv)
private theorem p99027_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99027 262144 :=
  halves 99027 262144 (p99027_19 inv) (p361171_19 inv)
private def b230099_18 : Row314RegisteredPathCover.Tree Slot := (leaf 230099 18 w5 w199)
private theorem p230099_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 230099 262144 :=
  cover inv provides shifted (by decide +kernel) b230099_18 230099 262144 (by decide +kernel)
private theorem p99027_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99027 131072 :=
  halves 99027 131072 (p99027_18 inv) (p230099_18 inv)
private theorem p33491_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33491 65536 :=
  halves 33491 65536 (p33491_17 inv) (p99027_17 inv)
private theorem p723_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 32768 :=
  halves 723 32768 (p723_16 inv) (p33491_16 inv)
private def b17107_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17107 17 w152 w40) (Row314RegisteredPathCover.Tree.branch (leaf 82643 18 w84 w75) (Row314RegisteredPathCover.Tree.branch (leaf 213715 19 w152 w11) (leaf 475859 19 w152 w127)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 49875 18 w5 w104) (leaf 180947 18 w152 w128)) (leaf 115411 17 w72 w128)))
private theorem p17107_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17107 32768 :=
  cover inv provides shifted (by decide +kernel) b17107_15 17107 32768 (by decide +kernel)
private theorem p723_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 16384 :=
  halves 723 16384 (p723_15 inv) (p17107_15 inv)
private def b8915_14 : Row314RegisteredPathCover.Tree Slot := (leaf 8915 14 w5 w65)
private theorem p8915_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8915 16384 :=
  cover inv provides shifted (by decide +kernel) b8915_14 8915 16384 (by decide +kernel)
private theorem p723_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 8192 :=
  halves 723 8192 (p723_14 inv) (p8915_14 inv)
private def b4819_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4819 16 w53 w75) (Row314RegisteredPathCover.Tree.branch (leaf 37587 17 w79 w40) (Row314RegisteredPathCover.Tree.branch (leaf 103123 18 w53 w162) (leaf 234195 18 w53 w15)))) (leaf 21203 15 w5 w65))
private theorem p4819_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4819 16384 :=
  cover inv provides shifted (by decide +kernel) b4819_14 4819 16384 (by decide +kernel)
private def b13011_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13011 16 w72 w112) (Row314RegisteredPathCover.Tree.branch (leaf 45779 17 w152 w112) (leaf 111315 17 w5 w65))) (Row314RegisteredPathCover.Tree.branch (leaf 29395 16 w69 w40) (leaf 62163 16 w5 w65)))
private theorem p13011_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13011 16384 :=
  cover inv provides shifted (by decide +kernel) b13011_14 13011 16384 (by decide +kernel)
private theorem p4819_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4819 8192 :=
  halves 4819 8192 (p4819_14 inv) (p13011_14 inv)
private theorem p723_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 4096 :=
  halves 723 4096 (p723_13 inv) (p4819_13 inv)
private def b2771_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2771 12 w72 w83)
private theorem p2771_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2771 4096 :=
  cover inv provides shifted (by decide +kernel) b2771_12 2771 4096 (by decide +kernel)
private theorem p723_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 2048 :=
  halves 723 2048 (p723_12 inv) (p2771_12 inv)
private def b1747_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1747 11 w34 w11)
private theorem p1747_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1747 2048 :=
  cover inv provides shifted (by decide +kernel) b1747_11 1747 2048 (by decide +kernel)
private theorem p723_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 723 1024 :=
  halves 723 1024 (p723_11 inv) (p1747_11 inv)
private theorem p211_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211 512 :=
  halves 211 512 (p211_10 inv) (p723_10 inv)
private def b467_9 : Row314RegisteredPathCover.Tree Slot := (leaf 467 9 w34 w19)
private theorem p467_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 467 512 :=
  cover inv provides shifted (by decide +kernel) b467_9 467 512 (by decide +kernel)
private theorem p211_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211 256 :=
  halves 211 256 (p211_9 inv) (p467_9 inv)
private theorem p83_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 83 128 :=
  halves 83 128 (p83_8 inv) (p211_8 inv)
private theorem p19_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19 64 :=
  halves 19 64 (p19_7 inv) (p83_7 inv)
private def b51_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 51 17 w5 w43) (leaf 65587 17 w5 w27))
private theorem p51_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 65536 :=
  cover inv provides shifted (by decide +kernel) b51_16 51 65536 (by decide +kernel)
private def b32819_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 32819 19 w5 w27) (leaf 294963 19 w5 w43)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 163891 20 w5 w43) (leaf 688179 20 w5 w27)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 426035 21 w5 w27) (leaf 1474611 21 w5 w43)) (leaf 950323 20 w69 w19)))) (leaf 98355 17 w70 w19))
private theorem p32819_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32819 65536 :=
  cover inv provides shifted (by decide +kernel) b32819_16 32819 65536 (by decide +kernel)
private theorem p51_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 32768 :=
  halves 51 32768 (p51_16 inv) (p32819_16 inv)
private def b16435_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 16435 16 w5 w27) (leaf 49203 16 w5 w43))
private theorem p16435_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16435 32768 :=
  cover inv provides shifted (by decide +kernel) b16435_15 16435 32768 (by decide +kernel)
private theorem p51_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 16384 :=
  halves 51 16384 (p51_15 inv) (p16435_15 inv)
private def b8243_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8243 15 w5 w27) (leaf 24627 15 w5 w97))
private theorem p8243_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8243 16384 :=
  cover inv provides shifted (by decide +kernel) b8243_14 8243 16384 (by decide +kernel)
private theorem p51_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 8192 :=
  halves 51 8192 (p51_14 inv) (p8243_14 inv)
private def b4147_13 : Row314RegisteredPathCover.Tree Slot := (leaf 4147 13 w5 w37)
private theorem p4147_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4147 8192 :=
  cover inv provides shifted (by decide +kernel) b4147_13 4147 8192 (by decide +kernel)
private theorem p51_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 4096 :=
  halves 51 4096 (p51_13 inv) (p4147_13 inv)
private def b2099_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2099 12 w79 w75)
private theorem p2099_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2099 4096 :=
  cover inv provides shifted (by decide +kernel) b2099_12 2099 4096 (by decide +kernel)
private theorem p51_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 2048 :=
  halves 51 2048 (p51_12 inv) (p2099_12 inv)
private def b1075_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1075 11 w5 w23)
private theorem p1075_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1075 2048 :=
  cover inv provides shifted (by decide +kernel) b1075_11 1075 2048 (by decide +kernel)
private theorem p51_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 1024 :=
  halves 51 1024 (p51_11 inv) (p1075_11 inv)
private def b563_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 563 13 w14 w75) (leaf 4659 13 w5 w23))
private theorem p563_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 563 4096 :=
  cover inv provides shifted (by decide +kernel) b563_12 563 4096 (by decide +kernel)
private def b2611_14 : Row314RegisteredPathCover.Tree Slot := (leaf 2611 14 w14 w75)
private theorem p2611_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2611 16384 :=
  cover inv provides shifted (by decide +kernel) b2611_14 2611 16384 (by decide +kernel)
private def b10803_16 : Row314RegisteredPathCover.Tree Slot := (leaf 10803 16 w70 w54)
private theorem p10803_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10803 65536 :=
  cover inv provides shifted (by decide +kernel) b10803_16 10803 65536 (by decide +kernel)
private def b43571_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 43571 19 w5 w206) (leaf 305715 19 w5 w110))
private theorem p43571_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43571 262144 :=
  cover inv provides shifted (by decide +kernel) b43571_18 43571 262144 (by decide +kernel)
private def b174643_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 174643 21 w5 w110) (leaf 1223219 21 w5 w206)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 698931 22 w5 w110) (leaf 2796083 22 w5 w117)) (Row314RegisteredPathCover.Tree.branch (leaf 1747507 22 w5 w102) (Row314RegisteredPathCover.Tree.branch (leaf 3844659 23 w5 w110) (leaf 8038963 23 w5 w117)))))
private theorem p174643_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 174643 524288 :=
  cover inv provides shifted (by decide +kernel) b174643_19 174643 524288 (by decide +kernel)
private def b436787_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 436787 20 w5 w110) (leaf 961075 20 w5 w206))
private theorem p436787_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 436787 524288 :=
  cover inv provides shifted (by decide +kernel) b436787_19 436787 524288 (by decide +kernel)
private theorem p174643_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 174643 262144 :=
  halves 174643 262144 (p174643_19 inv) (p436787_19 inv)
private theorem p43571_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43571 131072 :=
  halves 43571 131072 (p43571_18 inv) (p174643_18 inv)
private def b109107_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 109107 20 w5 w6) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 633395 22 w111 w161) (leaf 2730547 22 w5 w258)) (leaf 1681971 21 w111 w96)))
private theorem p109107_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109107 524288 :=
  cover inv provides shifted (by decide +kernel) b109107_19 109107 524288 (by decide +kernel)
private def b371251_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 371251 25 w186 w128) (Row314RegisteredPathCover.Tree.branch (leaf 17148467 26 w111 w19) (leaf 50702899 26 w111 w128))) (Row314RegisteredPathCover.Tree.branch (leaf 8759859 25 w14 w161) (leaf 25537075 25 w111 w19))) (leaf 4565555 23 w111 w241)) (leaf 2468403 22 w5 w23)) (leaf 1419827 21 w111 w112))
private theorem p371251_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371251 1048576 :=
  cover inv provides shifted (by decide +kernel) b371251_20 371251 1048576 (by decide +kernel)
private def b895539_20 : Row314RegisteredPathCover.Tree Slot := (leaf 895539 20 w129 w112)
private theorem p895539_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 895539 1048576 :=
  cover inv provides shifted (by decide +kernel) b895539_20 895539 1048576 (by decide +kernel)
private theorem p371251_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371251 524288 :=
  halves 371251 524288 (p371251_20 inv) (p895539_20 inv)
private theorem p109107_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109107 262144 :=
  halves 109107 262144 (p109107_19 inv) (p371251_19 inv)
private def b240179_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 240179 19 w111 w206) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 502323 21 w5 w219) (leaf 1550899 21 w152 w112)) (Row314RegisteredPathCover.Tree.branch (leaf 1026611 21 w111 w19) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2075187 23 w152 w112) (leaf 6269491 23 w5 w116)) (Row314RegisteredPathCover.Tree.branch (leaf 4172339 23 w111 w140) (leaf 8366643 23 w111 w54))))))
private theorem p240179_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 240179 262144 :=
  cover inv provides shifted (by decide +kernel) b240179_18 240179 262144 (by decide +kernel)
private theorem p109107_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109107 131072 :=
  halves 109107 131072 (p109107_18 inv) (p240179_18 inv)
private theorem p43571_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43571 65536 :=
  halves 43571 65536 (p43571_17 inv) (p109107_17 inv)
private theorem p10803_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10803 32768 :=
  halves 10803 32768 (p10803_16 inv) (p43571_16 inv)
private def b27187_15 : Row314RegisteredPathCover.Tree Slot := (leaf 27187 15 w5 w23)
private theorem p27187_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27187 32768 :=
  cover inv provides shifted (by decide +kernel) b27187_15 27187 32768 (by decide +kernel)
private theorem p10803_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10803 16384 :=
  halves 10803 16384 (p10803_15 inv) (p27187_15 inv)
private theorem p2611_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2611 8192 :=
  halves 2611 8192 (p2611_14 inv) (p10803_14 inv)
private def b6707_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6707 15 w5 w117) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23091 18 w5 w37) (leaf 154163 18 w5 w132)) (leaf 88627 17 w14 w75)) (leaf 55859 16 w5 w71))) (leaf 14899 14 w5 w23))
private theorem p6707_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6707 8192 :=
  cover inv provides shifted (by decide +kernel) b6707_13 6707 8192 (by decide +kernel)
private theorem p2611_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2611 4096 :=
  halves 2611 4096 (p2611_13 inv) (p6707_13 inv)
private theorem p563_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 563 2048 :=
  halves 563 2048 (p563_12 inv) (p2611_12 inv)
private def b1587_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1587 12 w5 w23)
private theorem p1587_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1587 4096 :=
  cover inv provides shifted (by decide +kernel) b1587_12 1587 4096 (by decide +kernel)
private def b3635_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3635 15 w5 w65) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20019 17 w130 w19) (Row314RegisteredPathCover.Tree.branch (leaf 85555 18 w70 w40) (leaf 216627 18 w5 w191))) (Row314RegisteredPathCover.Tree.branch (leaf 52787 17 w111 w54) (Row314RegisteredPathCover.Tree.branch (leaf 118323 18 w70 w54) (Row314RegisteredPathCover.Tree.branch (leaf 249395 19 w14 w54) (leaf 511539 19 w5 w76))))))
private theorem p3635_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3635 16384 :=
  cover inv provides shifted (by decide +kernel) b3635_14 3635 16384 (by decide +kernel)
private def b11827_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11827 16 w126 w144) (leaf 44595 16 w5 w156)) (Row314RegisteredPathCover.Tree.branch (leaf 28211 16 w53 w112) (Row314RegisteredPathCover.Tree.branch (leaf 60979 17 w5 w156) (leaf 126515 17 w5 w182))))
private theorem p11827_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11827 16384 :=
  cover inv provides shifted (by decide +kernel) b11827_14 11827 16384 (by decide +kernel)
private theorem p3635_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3635 8192 :=
  halves 3635 8192 (p3635_14 inv) (p11827_14 inv)
private def b7731_13 : Row314RegisteredPathCover.Tree Slot := (leaf 7731 13 w5 w71)
private theorem p7731_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7731 8192 :=
  cover inv provides shifted (by decide +kernel) b7731_13 7731 8192 (by decide +kernel)
private theorem p3635_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3635 4096 :=
  halves 3635 4096 (p3635_13 inv) (p7731_13 inv)
private theorem p1587_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1587 2048 :=
  halves 1587 2048 (p1587_12 inv) (p3635_12 inv)
private theorem p563_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 563 1024 :=
  halves 563 1024 (p563_11 inv) (p1587_11 inv)
private theorem p51_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 512 :=
  halves 51 512 (p51_10 inv) (p563_10 inv)
private def b307_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 307 10 w5 w23) (leaf 819 10 w34 w48))
private theorem p307_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 307 512 :=
  cover inv provides shifted (by decide +kernel) b307_9 307 512 (by decide +kernel)
private theorem p51_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 256 :=
  halves 51 256 (p51_9 inv) (p307_9 inv)
private def b179_8 : Row314RegisteredPathCover.Tree Slot := (leaf 179 8 w34 w32)
private theorem p179_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 179 256 :=
  cover inv provides shifted (by decide +kernel) b179_8 179 256 (by decide +kernel)
private theorem p51_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 128 :=
  halves 51 128 (p51_8 inv) (p179_8 inv)
private def b115_9 : Row314RegisteredPathCover.Tree Slot := (leaf 115 9 w34 w32)
private theorem p115_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115 512 :=
  cover inv provides shifted (by decide +kernel) b115_9 115 512 (by decide +kernel)
private def b371_12 : Row314RegisteredPathCover.Tree Slot := (leaf 371 12 w7 w41)
private theorem p371_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371 4096 :=
  cover inv provides shifted (by decide +kernel) b371_12 371 4096 (by decide +kernel)
private def b2419_15 : Row314RegisteredPathCover.Tree Slot := (leaf 2419 15 w79 w19)
private theorem p2419_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2419 32768 :=
  cover inv provides shifted (by decide +kernel) b2419_15 2419 32768 (by decide +kernel)
private def b18803_16 : Row314RegisteredPathCover.Tree Slot := (leaf 18803 16 w7 w65)
private theorem p18803_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18803 65536 :=
  cover inv provides shifted (by decide +kernel) b18803_16 18803 65536 (by decide +kernel)
private def b51571_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 51571 19 w5 w41) (leaf 313715 19 w5 w112)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 182643 22 w7 w104) (leaf 2279795 22 w79 w193)) (leaf 1231219 21 w200 w75)) (leaf 706931 20 w138 w83)) (leaf 444787 19 w7 w1)))
private theorem p51571_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51571 131072 :=
  cover inv provides shifted (by decide +kernel) b51571_17 51571 131072 (by decide +kernel)
private def b117107_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 117107 18 w5 w112) (leaf 248179 18 w5 w41))
private theorem p117107_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 117107 131072 :=
  cover inv provides shifted (by decide +kernel) b117107_17 117107 131072 (by decide +kernel)
private theorem p51571_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51571 65536 :=
  halves 51571 65536 (p51571_17 inv) (p117107_17 inv)
private theorem p18803_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18803 32768 :=
  halves 18803 32768 (p18803_16 inv) (p51571_16 inv)
private theorem p2419_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2419 16384 :=
  halves 2419 16384 (p2419_15 inv) (p18803_15 inv)
private def b10611_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10611 17 w7 w27) (leaf 76147 17 w79 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 43379 18 w14 w19) (leaf 174451 18 w79 w19)) (leaf 108915 17 w72 w83))) (leaf 26995 15 w7 w65))
private theorem p10611_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10611 16384 :=
  cover inv provides shifted (by decide +kernel) b10611_14 10611 16384 (by decide +kernel)
private theorem p2419_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2419 8192 :=
  halves 2419 8192 (p2419_14 inv) (p10611_14 inv)
private def b6515_13 : Row314RegisteredPathCover.Tree Slot := (leaf 6515 13 w7 w71)
private theorem p6515_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6515 8192 :=
  cover inv provides shifted (by decide +kernel) b6515_13 6515 8192 (by decide +kernel)
private theorem p2419_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2419 4096 :=
  halves 2419 4096 (p2419_13 inv) (p6515_13 inv)
private theorem p371_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371 2048 :=
  halves 371 2048 (p371_12 inv) (p2419_12 inv)
private def b1395_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1395 12 w7 w71)
private theorem p1395_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1395 4096 :=
  cover inv provides shifted (by decide +kernel) b1395_12 1395 4096 (by decide +kernel)
private def b3443_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3443 15 w53 w12) (Row314RegisteredPathCover.Tree.branch (leaf 19827 16 w34 w15) (Row314RegisteredPathCover.Tree.branch (leaf 52595 17 w7 w170) (leaf 118131 17 w53 w144)))) (Row314RegisteredPathCover.Tree.branch (leaf 11635 15 w34 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 28019 17 w53 w128) (leaf 93555 17 w7 w1)) (leaf 60787 16 w111 w128))))
private theorem p3443_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3443 8192 :=
  cover inv provides shifted (by decide +kernel) b3443_13 3443 8192 (by decide +kernel)
private def b7539_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7539 17 w34 w117) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 73075 19 w208 w159) (Row314RegisteredPathCover.Tree.branch (leaf 335219 20 w5 w15) (leaf 859507 20 w72 w95))) (leaf 204147 18 w72 w54))) (leaf 40307 16 w7 w12))
private theorem p7539_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7539 32768 :=
  cover inv provides shifted (by decide +kernel) b7539_15 7539 32768 (by decide +kernel)
private def b23923_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23923 18 w73 w19) (leaf 154995 18 w53 w48)) (leaf 89459 17 w7 w12)) (Row314RegisteredPathCover.Tree.branch (leaf 56691 17 w73 w19) (leaf 122227 17 w85 w95)))
private theorem p23923_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23923 32768 :=
  cover inv provides shifted (by decide +kernel) b23923_15 23923 32768 (by decide +kernel)
private theorem p7539_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7539 16384 :=
  halves 7539 16384 (p7539_15 inv) (p23923_15 inv)
private def b15731_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15731 19 w169 w19) (leaf 277875 19 w53 w128)) (leaf 146803 18 w53 w40)) (Row314RegisteredPathCover.Tree.branch (leaf 81267 18 w5 w23) (Row314RegisteredPathCover.Tree.branch (leaf 212339 19 w7 w31) (leaf 474483 19 w5 w37)))) (Row314RegisteredPathCover.Tree.branch (leaf 48499 17 w169 w19) (leaf 114035 17 w138 w128)))
private theorem p15731_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15731 32768 :=
  cover inv provides shifted (by decide +kernel) b15731_15 15731 32768 (by decide +kernel)
private def b32115_15 : Row314RegisteredPathCover.Tree Slot := (leaf 32115 15 w7 w12)
private theorem p32115_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32115 32768 :=
  cover inv provides shifted (by decide +kernel) b32115_15 32115 32768 (by decide +kernel)
private theorem p15731_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15731 16384 :=
  halves 15731 16384 (p15731_15 inv) (p32115_15 inv)
private theorem p7539_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7539 8192 :=
  halves 7539 8192 (p7539_14 inv) (p15731_14 inv)
private theorem p3443_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3443 4096 :=
  halves 3443 4096 (p3443_13 inv) (p7539_13 inv)
private theorem p1395_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1395 2048 :=
  halves 1395 2048 (p1395_12 inv) (p3443_12 inv)
private theorem p371_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371 1024 :=
  halves 371 1024 (p371_11 inv) (p1395_11 inv)
private def b883_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 883 13 w7 w97) (leaf 4979 13 w7 w27)) (leaf 2931 12 w7 w65)) (leaf 1907 11 w7 w71))
private theorem p883_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 883 1024 :=
  cover inv provides shifted (by decide +kernel) b883_10 883 1024 (by decide +kernel)
private theorem p371_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371 512 :=
  halves 371 512 (p371_10 inv) (p883_10 inv)
private theorem p115_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115 256 :=
  halves 115 256 (p115_9 inv) (p371_9 inv)
private def b243_13 : Row314RegisteredPathCover.Tree Slot := (leaf 243 13 w36 w19)
private theorem p243_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243 8192 :=
  cover inv provides shifted (by decide +kernel) b243_13 243 8192 (by decide +kernel)
private def b4339_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4339 17 w5 w71) (Row314RegisteredPathCover.Tree.branch (leaf 69875 18 w5 w116) (leaf 200947 18 w5 w198))) (Row314RegisteredPathCover.Tree.branch (leaf 37107 17 w14 w11) (leaf 102643 17 w34 w160)))
private theorem p4339_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4339 32768 :=
  cover inv provides shifted (by decide +kernel) b4339_15 4339 32768 (by decide +kernel)
private def b20723_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20723 17 w79 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 86259 19 w5 w41) (leaf 348403 19 w34 w65)) (leaf 217331 18 w34 w118))) (leaf 53491 16 w34 w160))
private theorem p20723_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20723 32768 :=
  cover inv provides shifted (by decide +kernel) b20723_15 20723 32768 (by decide +kernel)
private theorem p4339_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4339 16384 :=
  halves 4339 16384 (p4339_15 inv) (p20723_15 inv)
private def b12531_14 : Row314RegisteredPathCover.Tree Slot := (leaf 12531 14 w14 w15)
private theorem p12531_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12531 16384 :=
  cover inv provides shifted (by decide +kernel) b12531_14 12531 16384 (by decide +kernel)
private theorem p4339_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4339 8192 :=
  halves 4339 8192 (p4339_14 inv) (p12531_14 inv)
private theorem p243_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243 4096 :=
  halves 243 4096 (p243_13 inv) (p4339_13 inv)
private def b2291_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2291 18 w5 w184) (Row314RegisteredPathCover.Tree.branch (leaf 133363 19 w5 w76) (leaf 395507 19 w5 w23))) (Row314RegisteredPathCover.Tree.branch (leaf 67827 18 w5 w23) (leaf 198899 18 w5 w76))) (leaf 35059 16 w14 w76)) (leaf 18675 15 w36 w19)) (leaf 10483 14 w84 w75))
private theorem p2291_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2291 8192 :=
  cover inv provides shifted (by decide +kernel) b2291_13 2291 8192 (by decide +kernel)
private def b6387_13 : Row314RegisteredPathCover.Tree Slot := (leaf 6387 13 w14 w15)
private theorem p6387_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6387 8192 :=
  cover inv provides shifted (by decide +kernel) b6387_13 6387 8192 (by decide +kernel)
private theorem p2291_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2291 4096 :=
  halves 2291 4096 (p2291_13 inv) (p6387_13 inv)
private theorem p243_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243 2048 :=
  halves 243 2048 (p243_12 inv) (p2291_12 inv)
private def b1267_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1267 14 w7 w71) (leaf 9459 14 w53 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 5363 14 w53 w19) (leaf 13555 14 w14 w19))) (leaf 3315 12 w36 w19))
private theorem p1267_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1267 2048 :=
  cover inv provides shifted (by decide +kernel) b1267_11 1267 2048 (by decide +kernel)
private theorem p243_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243 1024 :=
  halves 243 1024 (p243_11 inv) (p1267_11 inv)
private def b755_10 : Row314RegisteredPathCover.Tree Slot := (leaf 755 10 w34 w32)
private theorem p755_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 755 1024 :=
  cover inv provides shifted (by decide +kernel) b755_10 755 1024 (by decide +kernel)
private theorem p243_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243 512 :=
  halves 243 512 (p243_10 inv) (p755_10 inv)
private def b499_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 499 16 w7 w37) (leaf 33267 16 w53 w48))
private theorem p499_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 32768 :=
  cover inv provides shifted (by decide +kernel) b499_15 499 32768 (by decide +kernel)
private def b16883_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 16883 17 w7 w37) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 82419 21 w138 w128) (leaf 1130995 21 w177 w74)) (leaf 606707 20 w53 w132)) (leaf 344563 19 w62 w83)) (Row314RegisteredPathCover.Tree.branch (leaf 213491 19 w53 w132) (Row314RegisteredPathCover.Tree.branch (leaf 475635 20 w36 w75) (leaf 999923 20 w7 w132)))))
private theorem p16883_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16883 65536 :=
  cover inv provides shifted (by decide +kernel) b16883_16 16883 65536 (by decide +kernel)
private def b49651_16 : Row314RegisteredPathCover.Tree Slot := (leaf 49651 16 w53 w11)
private theorem p49651_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49651 65536 :=
  cover inv provides shifted (by decide +kernel) b49651_16 49651 65536 (by decide +kernel)
private theorem p16883_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16883 32768 :=
  halves 16883 32768 (p16883_16 inv) (p49651_16 inv)
private theorem p499_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 16384 :=
  halves 499 16384 (p499_15 inv) (p16883_15 inv)
private def b8691_14 : Row314RegisteredPathCover.Tree Slot := (leaf 8691 14 w7 w117)
private theorem p8691_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8691 16384 :=
  cover inv provides shifted (by decide +kernel) b8691_14 8691 16384 (by decide +kernel)
private theorem p499_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 8192 :=
  halves 499 8192 (p499_14 inv) (p8691_14 inv)
private def b4595_14 : Row314RegisteredPathCover.Tree Slot := (leaf 4595 14 w53 w42)
private theorem p4595_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4595 16384 :=
  cover inv provides shifted (by decide +kernel) b4595_14 4595 16384 (by decide +kernel)
private def b12787_15 : Row314RegisteredPathCover.Tree Slot := (leaf 12787 15 w7 w117)
private theorem p12787_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12787 32768 :=
  cover inv provides shifted (by decide +kernel) b12787_15 12787 32768 (by decide +kernel)
private def b29171_19 : Row314RegisteredPathCover.Tree Slot := (leaf 29171 19 w7 w156)
private theorem p29171_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29171 524288 :=
  cover inv provides shifted (by decide +kernel) b29171_19 29171 524288 (by decide +kernel)
private def b291315_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 291315 23 w72 w54) (leaf 4485619 23 w111 w273)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2388467 24 w5 w245) (leaf 10777075 24 w5 w117)) (leaf 6582771 23 w7 w250)))
private theorem p291315_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 291315 2097152 :=
  cover inv provides shifted (by decide +kernel) b291315_21 291315 2097152 (by decide +kernel)
private def b1339891_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1339891 22 w5 w253) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3437043 25 w70 w265) (leaf 20214259 25 w72 w83)) (leaf 11825651 24 w5 w287)) (leaf 7631347 23 w84 w161)))
private theorem p1339891_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1339891 2097152 :=
  cover inv provides shifted (by decide +kernel) b1339891_21 1339891 2097152 (by decide +kernel)
private theorem p291315_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 291315 1048576 :=
  halves 291315 1048576 (p291315_21 inv) (p1339891_21 inv)
private def b815603_20 : Row314RegisteredPathCover.Tree Slot := (leaf 815603 20 w53 w76)
private theorem p815603_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 815603 1048576 :=
  cover inv provides shifted (by decide +kernel) b815603_20 815603 1048576 (by decide +kernel)
private theorem p291315_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 291315 524288 :=
  halves 291315 524288 (p291315_20 inv) (p815603_20 inv)
private theorem p29171_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29171 262144 :=
  halves 29171 262144 (p29171_19 inv) (p291315_19 inv)
private def b160243_19 : Row314RegisteredPathCover.Tree Slot := (leaf 160243 19 w53 w76)
private theorem p160243_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 160243 524288 :=
  cover inv provides shifted (by decide +kernel) b160243_19 160243 524288 (by decide +kernel)
private def b422387_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 422387 21 w7 w156) (leaf 1470963 21 w5 w71))
private theorem p422387_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 422387 1048576 :=
  cover inv provides shifted (by decide +kernel) b422387_20 422387 1048576 (by decide +kernel)
private def b946675_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 946675 25 w5 w71) (leaf 17723891 25 w5 w48)) (leaf 9335283 24 w62 w128)) (leaf 5140979 23 w223 w128)) (leaf 3043827 22 w7 w156)) (Row314RegisteredPathCover.Tree.branch (leaf 1995251 22 w5 w48) (leaf 4092403 22 w5 w71)))
private theorem p946675_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 946675 1048576 :=
  cover inv provides shifted (by decide +kernel) b946675_20 946675 1048576 (by decide +kernel)
private theorem p422387_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 422387 524288 :=
  halves 422387 524288 (p422387_20 inv) (p946675_20 inv)
private theorem p160243_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 160243 262144 :=
  halves 160243 262144 (p160243_19 inv) (p422387_19 inv)
private theorem p29171_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29171 131072 :=
  halves 29171 131072 (p29171_18 inv) (p160243_18 inv)
private def b94707_17 : Row314RegisteredPathCover.Tree Slot := (leaf 94707 17 w7 w118)
private theorem p94707_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 94707 131072 :=
  cover inv provides shifted (by decide +kernel) b94707_17 94707 131072 (by decide +kernel)
private theorem p29171_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29171 65536 :=
  halves 29171 65536 (p29171_17 inv) (p94707_17 inv)
private def b61939_18 : Row314RegisteredPathCover.Tree Slot := (leaf 61939 18 w7 w118)
private theorem p61939_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61939 262144 :=
  cover inv provides shifted (by decide +kernel) b61939_18 61939 262144 (by decide +kernel)
private def b193011_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 193011 24 w7 w278) (leaf 8581619 24 w138 w128)) (Row314RegisteredPathCover.Tree.branch (leaf 4387315 24 w7 w132) (leaf 12775923 24 w7 w166))) (leaf 2290163 22 w72 w54)) (leaf 1241587 21 w84 w19))
private theorem p193011_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 193011 1048576 :=
  cover inv provides shifted (by decide +kernel) b193011_20 193011 1048576 (by decide +kernel)
private def b717299_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 717299 21 w72 w54) (Row314RegisteredPathCover.Tree.branch (leaf 1765875 22 w84 w19) (leaf 3863027 22 w72 w83)))
private theorem p717299_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 717299 1048576 :=
  cover inv provides shifted (by decide +kernel) b717299_20 717299 1048576 (by decide +kernel)
private theorem p193011_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 193011 524288 :=
  halves 193011 524288 (p193011_20 inv) (p717299_20 inv)
private def b455155_19 : Row314RegisteredPathCover.Tree Slot := (leaf 455155 19 w7 w220)
private theorem p455155_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455155 524288 :=
  cover inv provides shifted (by decide +kernel) b455155_19 455155 524288 (by decide +kernel)
private theorem p193011_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 193011 262144 :=
  halves 193011 262144 (p193011_19 inv) (p455155_19 inv)
private theorem p61939_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61939 131072 :=
  halves 61939 131072 (p61939_18 inv) (p193011_18 inv)
private def b127475_20 : Row314RegisteredPathCover.Tree Slot := (leaf 127475 20 w5 w65)
private theorem p127475_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127475 1048576 :=
  cover inv provides shifted (by decide +kernel) b127475_20 127475 1048576 (by decide +kernel)
private def b651763_23 : Row314RegisteredPathCover.Tree Slot := (leaf 651763 23 w14 w19)
private theorem p651763_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 651763 8388608 :=
  cover inv provides shifted (by decide +kernel) b651763_23 651763 8388608 (by decide +kernel)
private def b4846067_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4846067 26 w72 w95) (leaf 38400499 26 w62 w40)) (Row314RegisteredPathCover.Tree.branch (leaf 21623283 26 w5 w216) (leaf 55177715 26 w223 w83)))
private theorem p4846067_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4846067 16777216 :=
  cover inv provides shifted (by decide +kernel) b4846067_24 4846067 16777216 (by decide +kernel)
private def b13234675_25 : Row314RegisteredPathCover.Tree Slot := (leaf 13234675 25 w5 w216)
private theorem p13234675_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13234675 33554432 :=
  cover inv provides shifted (by decide +kernel) b13234675_25 13234675 33554432 (by decide +kernel)
private def b30011891_27 : Row314RegisteredPathCover.Tree Slot := (leaf 30011891 27 w5 w307)
private theorem p30011891_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30011891 134217728 :=
  cover inv provides shifted (by decide +kernel) b30011891_27 30011891 134217728 (by decide +kernel)
private def b97120755_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 97120755 31 w84 w40) (leaf 1170862579 31 w84 w179)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 633991667 33 w5 w377) (leaf 4928958963 33 w5 w299)) (leaf 2781475315 32 w5 w284)) (Row314RegisteredPathCover.Tree.branch (leaf 1707733491 32 w84 w179) (leaf 3855217139 32 w5 w299))))
private theorem p97120755_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 97120755 536870912 :=
  cover inv provides shifted (by decide +kernel) b97120755_29 97120755 536870912 (by decide +kernel)
private def b365556211_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 365556211 33 w84 w83) (leaf 4660523507 33 w84 w40)) (Row314RegisteredPathCover.Tree.branch (leaf 2513039859 33 w14 w228) (Row314RegisteredPathCover.Tree.branch (leaf 6808007155 34 w84 w179) (leaf 15397941747 34 w84 w40)))) (Row314RegisteredPathCover.Tree.branch (leaf 1439298035 32 w62 w11) (leaf 3586781683 32 w62 w228))) (leaf 902427123 30 w129 w83))
private theorem p365556211_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 365556211 536870912 :=
  cover inv provides shifted (by decide +kernel) b365556211_29 365556211 536870912 (by decide +kernel)
private theorem p97120755_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 97120755 268435456 :=
  halves 97120755 268435456 (p97120755_29 inv) (p365556211_29 inv)
private def b231338483_28 : Row314RegisteredPathCover.Tree Slot := (leaf 231338483 28 w5 w102)
private theorem p231338483_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 231338483 268435456 :=
  cover inv provides shifted (by decide +kernel) b231338483_28 231338483 268435456 (by decide +kernel)
private theorem p97120755_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 97120755 134217728 :=
  halves 97120755 134217728 (p97120755_28 inv) (p231338483_28 inv)
private theorem p30011891_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30011891 67108864 :=
  halves 30011891 67108864 (p30011891_27 inv) (p97120755_27 inv)
private def b63566323_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 63566323 29 w5 w337) (Row314RegisteredPathCover.Tree.branch (leaf 332001779 30 w5 w196) (leaf 868872691 30 w5 w102))) (leaf 197784051 28 w62 w75)) (Row314RegisteredPathCover.Tree.branch (leaf 130675187 28 w5 w196) (leaf 264892915 28 w94 w272)))
private theorem p63566323_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63566323 67108864 :=
  cover inv provides shifted (by decide +kernel) b63566323_26 63566323 67108864 (by decide +kernel)
private theorem p30011891_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30011891 33554432 :=
  halves 30011891 33554432 (p30011891_26 inv) (p63566323_26 inv)
private theorem p13234675_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13234675 16777216 :=
  halves 13234675 16777216 (p13234675_25 inv) (p30011891_25 inv)
private theorem p4846067_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4846067 8388608 :=
  halves 4846067 8388608 (p4846067_24 inv) (p13234675_24 inv)
private theorem p651763_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 651763 4194304 :=
  halves 651763 4194304 (p651763_23 inv) (p4846067_23 inv)
private def b2748915_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2748915 26 w5 w250) (leaf 36303347 26 w5 w164)) (leaf 19526131 25 w14 w19)) (leaf 11137523 24 w72 w95)) (leaf 6943219 23 w5 w216))
private theorem p2748915_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2748915 4194304 :=
  cover inv provides shifted (by decide +kernel) b2748915_22 2748915 4194304 (by decide +kernel)
private theorem p651763_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 651763 2097152 :=
  halves 651763 2097152 (p651763_22 inv) (p2748915_22 inv)
private def b1700339_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1700339 21 w62 w112)
private theorem p1700339_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1700339 2097152 :=
  cover inv provides shifted (by decide +kernel) b1700339_21 1700339 2097152 (by decide +kernel)
private theorem p651763_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 651763 1048576 :=
  halves 651763 1048576 (p651763_21 inv) (p1700339_21 inv)
private theorem p127475_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127475 524288 :=
  halves 127475 524288 (p127475_20 inv) (p651763_20 inv)
private def b389619_19 : Row314RegisteredPathCover.Tree Slot := (leaf 389619 19 w5 w116)
private theorem p389619_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 389619 524288 :=
  cover inv provides shifted (by decide +kernel) b389619_19 389619 524288 (by decide +kernel)
private theorem p127475_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127475 262144 :=
  halves 127475 262144 (p127475_19 inv) (p389619_19 inv)
private def b258547_19 : Row314RegisteredPathCover.Tree Slot := (leaf 258547 19 w62 w112)
private theorem p258547_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 258547 524288 :=
  cover inv provides shifted (by decide +kernel) b258547_19 258547 524288 (by decide +kernel)
private def b520691_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 520691 23 w138 w265) (leaf 4714995 23 w72 w54)) (leaf 2617843 22 w5 w48))
private theorem p520691_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 520691 2097152 :=
  cover inv provides shifted (by decide +kernel) b520691_21 520691 2097152 (by decide +kernel)
private def b1569267_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1569267 24 w5 w48) (leaf 9957875 24 w79 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5763571 25 w5 w48) (leaf 22540787 25 w208 w273)) (Row314RegisteredPathCover.Tree.branch (leaf 14152179 25 w79 w15) (leaf 30929395 25 w79 w19))))
private theorem p1569267_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1569267 4194304 :=
  cover inv provides shifted (by decide +kernel) b1569267_22 1569267 4194304 (by decide +kernel)
private def b3666419_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3666419 23 w5 w48) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7860723 25 w62 w15) (Row314RegisteredPathCover.Tree.branch (leaf 24637939 26 w72 w128) (leaf 58192371 26 w138 w265))) (Row314RegisteredPathCover.Tree.branch (leaf 16249331 25 w138 w265) (leaf 33026547 25 w72 w54))))
private theorem p3666419_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3666419 4194304 :=
  cover inv provides shifted (by decide +kernel) b3666419_22 3666419 4194304 (by decide +kernel)
private theorem p1569267_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1569267 2097152 :=
  halves 1569267 2097152 (p1569267_22 inv) (p3666419_22 inv)
private theorem p520691_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 520691 1048576 :=
  halves 520691 1048576 (p520691_21 inv) (p1569267_21 inv)
private def b1044979_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1044979 21 w5 w48) (leaf 2093555 21 w14 w112))
private theorem p1044979_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1044979 1048576 :=
  cover inv provides shifted (by decide +kernel) b1044979_20 1044979 1048576 (by decide +kernel)
private theorem p520691_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 520691 524288 :=
  halves 520691 524288 (p520691_20 inv) (p1044979_20 inv)
private theorem p258547_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 258547 262144 :=
  halves 258547 262144 (p258547_19 inv) (p520691_19 inv)
private theorem p127475_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127475 131072 :=
  halves 127475 131072 (p127475_18 inv) (p258547_18 inv)
private theorem p61939_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61939 65536 :=
  halves 61939 65536 (p61939_17 inv) (p127475_17 inv)
private theorem p29171_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29171 32768 :=
  halves 29171 32768 (p29171_16 inv) (p61939_16 inv)
private theorem p12787_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12787 16384 :=
  halves 12787 16384 (p12787_15 inv) (p29171_15 inv)
private theorem p4595_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4595 8192 :=
  halves 4595 8192 (p4595_14 inv) (p12787_14 inv)
private theorem p499_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 4096 :=
  halves 499 4096 (p499_13 inv) (p4595_13 inv)
private def b2547_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2547 13 w7 w23) (Row314RegisteredPathCover.Tree.branch (leaf 6643 14 w34 w48) (leaf 14835 14 w7 w118)))
private theorem p2547_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2547 4096 :=
  cover inv provides shifted (by decide +kernel) b2547_12 2547 4096 (by decide +kernel)
private theorem p499_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 2048 :=
  halves 499 2048 (p499_12 inv) (p2547_12 inv)
private def b1523_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1523 11 w34 w32)
private theorem p1523_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1523 2048 :=
  cover inv provides shifted (by decide +kernel) b1523_11 1523 2048 (by decide +kernel)
private theorem p499_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 1024 :=
  halves 499 1024 (p499_11 inv) (p1523_11 inv)
private def b1011_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1011 14 w53 w75) (leaf 9203 14 w53 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 5107 14 w114 w19) (Row314RegisteredPathCover.Tree.branch (leaf 13299 15 w53 w75) (leaf 29683 15 w5 w71)))) (Row314RegisteredPathCover.Tree.branch (leaf 3059 13 w53 w76) (leaf 7155 13 w53 w75)))
private theorem p1011_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1011 2048 :=
  cover inv provides shifted (by decide +kernel) b1011_11 1011 2048 (by decide +kernel)
private def b2035_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2035 20 w34 w11) (leaf 526323 20 w34 w128)) (Row314RegisteredPathCover.Tree.branch (leaf 264179 20 w5 w76) (leaf 788467 20 w111 w40)))
private theorem p2035_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 262144 :=
  cover inv provides shifted (by decide +kernel) b2035_18 2035 262144 (by decide +kernel)
private def b133107_19 : Row314RegisteredPathCover.Tree Slot := (leaf 133107 19 w5 w76)
private theorem p133107_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133107 524288 :=
  cover inv provides shifted (by decide +kernel) b133107_19 133107 524288 (by decide +kernel)
private def b395251_20 : Row314RegisteredPathCover.Tree Slot := (leaf 395251 20 w53 w76)
private theorem p395251_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 395251 1048576 :=
  cover inv provides shifted (by decide +kernel) b395251_20 395251 1048576 (by decide +kernel)
private def b919539_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 919539 25 w5 w65) (Row314RegisteredPathCover.Tree.branch (leaf 17696755 26 w62 w116) (leaf 51251187 26 w62 w128))) (Row314RegisteredPathCover.Tree.branch (leaf 9308147 25 w72 w95) (leaf 26085363 25 w62 w116))) (Row314RegisteredPathCover.Tree.branch (leaf 5113843 24 w5 w65) (leaf 13502451 24 w62 w128)))
private theorem p919539_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 919539 4194304 :=
  cover inv provides shifted (by decide +kernel) b919539_22 919539 4194304 (by decide +kernel)
private def b3016691_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3016691 24 w34 w11) (leaf 11405299 24 w53 w157)) (leaf 7210995 23 w200 w128))
private theorem p3016691_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3016691 4194304 :=
  cover inv provides shifted (by decide +kernel) b3016691_22 3016691 4194304 (by decide +kernel)
private theorem p919539_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 919539 2097152 :=
  halves 919539 2097152 (p919539_22 inv) (p3016691_22 inv)
private def b1968115_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1968115 22 w200 w128) (Row314RegisteredPathCover.Tree.branch (leaf 4065267 23 w14 w19) (leaf 8259571 23 w14 w128)))
private theorem p1968115_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1968115 2097152 :=
  cover inv provides shifted (by decide +kernel) b1968115_21 1968115 2097152 (by decide +kernel)
private theorem p919539_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 919539 1048576 :=
  halves 919539 1048576 (p919539_21 inv) (p1968115_21 inv)
private theorem p395251_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 395251 524288 :=
  halves 395251 524288 (p395251_20 inv) (p919539_20 inv)
private theorem p133107_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133107 262144 :=
  halves 133107 262144 (p133107_19 inv) (p395251_19 inv)
private theorem p2035_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 131072 :=
  halves 2035 131072 (p2035_18 inv) (p133107_18 inv)
private def b67571_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 67571 20 w34 w15) (leaf 591859 20 w111 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 329715 20 w53 w37) (leaf 854003 20 w53 w213))) (Row314RegisteredPathCover.Tree.branch (leaf 198643 19 w53 w213) (leaf 460787 19 w53 w37)))
private theorem p67571_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67571 131072 :=
  cover inv provides shifted (by decide +kernel) b67571_17 67571 131072 (by decide +kernel)
private theorem p2035_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 65536 :=
  halves 2035 65536 (p2035_17 inv) (p67571_17 inv)
private def b34803_16 : Row314RegisteredPathCover.Tree Slot := (leaf 34803 16 w94 w54)
private theorem p34803_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 34803 65536 :=
  cover inv provides shifted (by decide +kernel) b34803_16 34803 65536 (by decide +kernel)
private theorem p2035_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 32768 :=
  halves 2035 32768 (p2035_16 inv) (p34803_16 inv)
private def b18419_15 : Row314RegisteredPathCover.Tree Slot := (leaf 18419 15 w111 w76)
private theorem p18419_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18419 32768 :=
  cover inv provides shifted (by decide +kernel) b18419_15 18419 32768 (by decide +kernel)
private theorem p2035_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 16384 :=
  halves 2035 16384 (p2035_15 inv) (p18419_15 inv)
private def b10227_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10227 18 w34 w11) (leaf 141299 18 w34 w76)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 75763 20 w34 w11) (leaf 600051 20 w34 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 337907 20 w94 w54) (Row314RegisteredPathCover.Tree.branch (leaf 862195 21 w34 w11) (leaf 1910771 21 w34 w76)))) (leaf 206835 18 w53 w71)))
private theorem p10227_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10227 65536 :=
  cover inv provides shifted (by decide +kernel) b10227_16 10227 65536 (by decide +kernel)
private def b42995_16 : Row314RegisteredPathCover.Tree Slot := (leaf 42995 16 w111 w76)
private theorem p42995_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42995 65536 :=
  cover inv provides shifted (by decide +kernel) b42995_16 42995 65536 (by decide +kernel)
private theorem p10227_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10227 32768 :=
  halves 10227 32768 (p10227_16 inv) (p42995_16 inv)
private def b26611_15 : Row314RegisteredPathCover.Tree Slot := (leaf 26611 15 w53 w67)
private theorem p26611_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26611 32768 :=
  cover inv provides shifted (by decide +kernel) b26611_15 26611 32768 (by decide +kernel)
private theorem p10227_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10227 16384 :=
  halves 10227 16384 (p10227_15 inv) (p26611_15 inv)
private theorem p2035_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 8192 :=
  halves 2035 8192 (p2035_14 inv) (p10227_14 inv)
private def b6131_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6131 18 w70 w76) (leaf 137203 18 w53 w23)) (Row314RegisteredPathCover.Tree.branch (leaf 71667 18 w79 w15) (Row314RegisteredPathCover.Tree.branch (leaf 202739 19 w53 w164) (leaf 464883 19 w5 w6)))) (leaf 38899 16 w53 w71))
private theorem p6131_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6131 32768 :=
  cover inv provides shifted (by decide +kernel) b6131_15 6131 32768 (by decide +kernel)
private def b22515_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22515 17 w5 w6) (leaf 88051 17 w34 w6)) (Row314RegisteredPathCover.Tree.branch (leaf 55283 17 w53 w71) (leaf 120819 17 w34 w67)))
private theorem p22515_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22515 32768 :=
  cover inv provides shifted (by decide +kernel) b22515_15 22515 32768 (by decide +kernel)
private theorem p6131_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6131 16384 :=
  halves 6131 16384 (p6131_15 inv) (p22515_15 inv)
private def b14323_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14323 15 w53 w71) (Row314RegisteredPathCover.Tree.branch (leaf 30707 16 w53 w153) (leaf 63475 16 w53 w23)))
private theorem p14323_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14323 16384 :=
  cover inv provides shifted (by decide +kernel) b14323_14 14323 16384 (by decide +kernel)
private theorem p6131_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6131 8192 :=
  halves 6131 8192 (p6131_14 inv) (p14323_14 inv)
private theorem p2035_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 4096 :=
  halves 2035 4096 (p2035_13 inv) (p6131_13 inv)
private def b4083_12 : Row314RegisteredPathCover.Tree Slot := (leaf 4083 12 w34 w32)
private theorem p4083_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4083 4096 :=
  cover inv provides shifted (by decide +kernel) b4083_12 4083 4096 (by decide +kernel)
private theorem p2035_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2035 2048 :=
  halves 2035 2048 (p2035_12 inv) (p4083_12 inv)
private theorem p1011_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1011 1024 :=
  halves 1011 1024 (p1011_11 inv) (p2035_11 inv)
private theorem p499_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 499 512 :=
  halves 499 512 (p499_10 inv) (p1011_10 inv)
private theorem p243_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243 256 :=
  halves 243 256 (p243_9 inv) (p499_9 inv)
private theorem p115_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115 128 :=
  halves 115 128 (p115_8 inv) (p243_8 inv)
private theorem p51_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 64 :=
  halves 51 64 (p51_7 inv) (p115_7 inv)
private theorem p19_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19 32 :=
  halves 19 32 (p19_6 inv) (p51_6 inv)
private theorem p3_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 16 :=
  halves 3 16 (p3_5 inv) (p19_5 inv)
private def b11_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11 11 w5 w27) (leaf 1035 11 w5 w42)) (Row314RegisteredPathCover.Tree.branch (leaf 523 11 w14 w15) (leaf 1547 11 w69 w15))) (Row314RegisteredPathCover.Tree.branch (leaf 267 10 w5 w42) (leaf 779 10 w5 w27))) (leaf 139 8 w7 w32))
private theorem p11_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11 128 :=
  cover inv provides shifted (by decide +kernel) b11_7 11 128 (by decide +kernel)
private def b75_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 75 8 w5 w27) (leaf 203 8 w5 w31))
private theorem p75_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75 128 :=
  cover inv provides shifted (by decide +kernel) b75_7 75 128 (by decide +kernel)
private theorem p11_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11 64 :=
  halves 11 64 (p11_7 inv) (p75_7 inv)
private def b43_14 : Row314RegisteredPathCover.Tree Slot := (leaf 43 14 w70 w15)
private theorem p43_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 16384 :=
  cover inv provides shifted (by decide +kernel) b43_14 43 16384 (by decide +kernel)
private def b8235_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8235 17 w79 w15) (leaf 73771 17 w79 w100)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 41003 19 w70 w188) (Row314RegisteredPathCover.Tree.branch (leaf 303147 20 w208 w19) (leaf 827435 20 w79 w234))) (leaf 172075 18 w114 w40)) (leaf 106539 17 w70 w100)))
private theorem p8235_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8235 32768 :=
  cover inv provides shifted (by decide +kernel) b8235_15 8235 32768 (by decide +kernel)
private def b24619_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24619 17 w5 w141) (Row314RegisteredPathCover.Tree.branch (leaf 90155 18 w5 w189) (leaf 221227 18 w5 w100))) (leaf 57387 16 w70 w100))
private theorem p24619_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24619 32768 :=
  cover inv provides shifted (by decide +kernel) b24619_15 24619 32768 (by decide +kernel)
private theorem p8235_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8235 16384 :=
  halves 8235 16384 (p8235_15 inv) (p24619_15 inv)
private theorem p43_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 8192 :=
  halves 43 8192 (p43_14 inv) (p8235_14 inv)
private def b4139_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4139 14 w7 w6) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12331 16 w7 w65) (leaf 45099 16 w7 w157)) (leaf 28715 15 w7 w37)))
private theorem p4139_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4139 8192 :=
  cover inv provides shifted (by decide +kernel) b4139_13 4139 8192 (by decide +kernel)
private theorem p43_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 4096 :=
  halves 43 4096 (p43_13 inv) (p4139_13 inv)
private def b2091_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2091 13 w70 w19) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6187 15 w5 w131) (leaf 22571 15 w5 w27)) (Row314RegisteredPathCover.Tree.branch (leaf 14379 15 w7 w23) (leaf 30763 15 w53 w54))))
private theorem p2091_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2091 4096 :=
  cover inv provides shifted (by decide +kernel) b2091_12 2091 4096 (by decide +kernel)
private theorem p43_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 2048 :=
  halves 43 2048 (p43_12 inv) (p2091_12 inv)
private def b1067_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1067 15 w70 w19) (Row314RegisteredPathCover.Tree.branch (leaf 17451 16 w7 w23) (Row314RegisteredPathCover.Tree.branch (leaf 50219 17 w5 w65) (Row314RegisteredPathCover.Tree.branch (leaf 115755 18 w7 w188) (Row314RegisteredPathCover.Tree.branch (leaf 246827 19 w79 w19) (Row314RegisteredPathCover.Tree.branch (leaf 508971 20 w7 w100) (leaf 1033259 20 w7 w236)))))))
private theorem p1067_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1067 16384 :=
  cover inv provides shifted (by decide +kernel) b1067_14 1067 16384 (by decide +kernel)
private def b9259_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 9259 15 w5 w65) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 25643 17 w14 w15) (Row314RegisteredPathCover.Tree.branch (leaf 91179 18 w7 w131) (leaf 222251 18 w7 w37))) (leaf 58411 16 w14 w144)))
private theorem p9259_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9259 16384 :=
  cover inv provides shifted (by decide +kernel) b9259_14 9259 16384 (by decide +kernel)
private theorem p1067_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1067 8192 :=
  halves 1067 8192 (p1067_14 inv) (p9259_14 inv)
private def b5163_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5163 14 w5 w65) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13355 16 w79 w15) (leaf 46123 16 w70 w75)) (Row314RegisteredPathCover.Tree.branch (leaf 29739 16 w7 w11) (leaf 62507 16 w70 w161))))
private theorem p5163_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5163 8192 :=
  cover inv provides shifted (by decide +kernel) b5163_13 5163 8192 (by decide +kernel)
private theorem p1067_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1067 4096 :=
  halves 1067 4096 (p1067_13 inv) (p5163_13 inv)
private def b3115_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3115 14 w70 w75) (leaf 11307 14 w79 w15))
private theorem p3115_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3115 8192 :=
  cover inv provides shifted (by decide +kernel) b3115_13 3115 8192 (by decide +kernel)
private def b7211_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7211 15 w79 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23595 17 w5 w107) (Row314RegisteredPathCover.Tree.branch (leaf 89131 18 w7 w131) (leaf 220203 18 w7 w6))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 56363 18 w70 w58) (Row314RegisteredPathCover.Tree.branch (leaf 187435 19 w5 w107) (leaf 449579 19 w5 w100))) (leaf 121899 17 w70 w11))))
private theorem p7211_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7211 16384 :=
  cover inv provides shifted (by decide +kernel) b7211_14 7211 16384 (by decide +kernel)
private def b15403_15 : Row314RegisteredPathCover.Tree Slot := (leaf 15403 15 w7 w67)
private theorem p15403_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15403 32768 :=
  cover inv provides shifted (by decide +kernel) b15403_15 15403 32768 (by decide +kernel)
private def b31787_16 : Row314RegisteredPathCover.Tree Slot := (leaf 31787 16 w5 w100)
private theorem p31787_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31787 65536 :=
  cover inv provides shifted (by decide +kernel) b31787_16 31787 65536 (by decide +kernel)
private def b64555_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 64555 20 w7 w71) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 588843 23 w7 w165) (leaf 4783147 23 w7 w6)) (leaf 2685995 22 w200 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 1637419 22 w70 w42) (leaf 3734571 22 w70 w11)))) (leaf 326699 19 w5 w136)) (leaf 195627 18 w84 w19))
private theorem p64555_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64555 131072 :=
  cover inv provides shifted (by decide +kernel) b64555_17 64555 131072 (by decide +kernel)
private def b130091_17 : Row314RegisteredPathCover.Tree Slot := (leaf 130091 17 w79 w15)
private theorem p130091_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 130091 131072 :=
  cover inv provides shifted (by decide +kernel) b130091_17 130091 131072 (by decide +kernel)
private theorem p64555_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64555 65536 :=
  halves 64555 65536 (p64555_17 inv) (p130091_17 inv)
private theorem p31787_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31787 32768 :=
  halves 31787 32768 (p31787_16 inv) (p64555_16 inv)
private theorem p15403_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15403 16384 :=
  halves 15403 16384 (p15403_15 inv) (p31787_15 inv)
private theorem p7211_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7211 8192 :=
  halves 7211 8192 (p7211_14 inv) (p15403_14 inv)
private theorem p3115_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3115 4096 :=
  halves 3115 4096 (p3115_13 inv) (p7211_13 inv)
private theorem p1067_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1067 2048 :=
  halves 1067 2048 (p1067_12 inv) (p3115_12 inv)
private theorem p43_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 1024 :=
  halves 43 1024 (p43_11 inv) (p1067_11 inv)
private def b555_12 : Row314RegisteredPathCover.Tree Slot := (leaf 555 12 w5 w27)
private theorem p555_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 555 4096 :=
  cover inv provides shifted (by decide +kernel) b555_12 555 4096 (by decide +kernel)
private def b2603_17 : Row314RegisteredPathCover.Tree Slot := (leaf 2603 17 w138 w163)
private theorem p2603_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2603 131072 :=
  cover inv provides shifted (by decide +kernel) b2603_17 2603 131072 (by decide +kernel)
private def b68139_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 68139 19 w5 w207) (leaf 330283 19 w7 w142))
private theorem p68139_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 68139 262144 :=
  cover inv provides shifted (by decide +kernel) b68139_18 68139 262144 (by decide +kernel)
private def b199211_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 199211 20 w7 w142) (Row314RegisteredPathCover.Tree.branch (leaf 723499 21 w69 w19) (Row314RegisteredPathCover.Tree.branch (leaf 1772075 22 w138 w15) (Row314RegisteredPathCover.Tree.branch (leaf 3869227 23 w138 w131) (Row314RegisteredPathCover.Tree.branch (leaf 8063531 24 w70 w131) (leaf 16452139 24 w53 w95)))))) (leaf 461355 19 w70 w163))
private theorem p199211_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 199211 262144 :=
  cover inv provides shifted (by decide +kernel) b199211_18 199211 262144 (by decide +kernel)
private theorem p68139_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 68139 131072 :=
  halves 68139 131072 (p68139_18 inv) (p199211_18 inv)
private theorem p2603_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2603 65536 :=
  halves 2603 65536 (p2603_17 inv) (p68139_17 inv)
private def b35371_18 : Row314RegisteredPathCover.Tree Slot := (leaf 35371 18 w138 w163)
private theorem p35371_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35371 262144 :=
  cover inv provides shifted (by decide +kernel) b35371_18 35371 262144 (by decide +kernel)
private def b166443_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 166443 19 w7 w100) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 428587 23 w138 w19) (leaf 4622891 23 w70 w23)) (leaf 2525739 22 w69 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1477163 23 w69 w19) (leaf 5671467 23 w70 w40)) (leaf 3574315 22 w7 w118))) (leaf 952875 20 w14 w163)))
private theorem p166443_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 166443 262144 :=
  cover inv provides shifted (by decide +kernel) b166443_18 166443 262144 (by decide +kernel)
private theorem p35371_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35371 131072 :=
  halves 35371 131072 (p35371_18 inv) (p166443_18 inv)
private def b100907_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 100907 18 w7 w100) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 231979 20 w70 w58) (leaf 756267 20 w70 w42)) (leaf 494123 19 w138 w163)))
private theorem p100907_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100907 131072 :=
  cover inv provides shifted (by decide +kernel) b100907_17 100907 131072 (by decide +kernel)
private theorem p35371_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35371 65536 :=
  halves 35371 65536 (p35371_17 inv) (p100907_17 inv)
private theorem p2603_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2603 32768 :=
  halves 2603 32768 (p2603_16 inv) (p35371_16 inv)
private def b18987_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18987 21 w7 w188) (leaf 1067563 21 w7 w6)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 543275 22 w5 w242) (Row314RegisteredPathCover.Tree.branch (leaf 2640427 23 w138 w76) (Row314RegisteredPathCover.Tree.branch (leaf 6834731 24 w7 w188) (leaf 15223339 24 w7 w6)))) (leaf 1591851 21 w5 w233)))
private theorem p18987_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18987 524288 :=
  cover inv provides shifted (by decide +kernel) b18987_19 18987 524288 (by decide +kernel)
private def b281131_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 281131 20 w7 w6) (leaf 805419 20 w5 w233))
private theorem p281131_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 281131 524288 :=
  cover inv provides shifted (by decide +kernel) b281131_19 281131 524288 (by decide +kernel)
private theorem p18987_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18987 262144 :=
  halves 18987 262144 (p18987_19 inv) (p281131_19 inv)
private def b150059_18 : Row314RegisteredPathCover.Tree Slot := (leaf 150059 18 w126 w15)
private theorem p150059_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 150059 262144 :=
  cover inv provides shifted (by decide +kernel) b150059_18 150059 262144 (by decide +kernel)
private theorem p18987_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18987 131072 :=
  halves 18987 131072 (p18987_18 inv) (p150059_18 inv)
private def b84523_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 84523 18 w7 w188) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 215595 20 w7 w213) (leaf 739883 20 w7 w65)) (Row314RegisteredPathCover.Tree.branch (leaf 477739 20 w5 w219) (leaf 1002027 20 w138 w163))))
private theorem p84523_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 84523 131072 :=
  cover inv provides shifted (by decide +kernel) b84523_17 84523 131072 (by decide +kernel)
private theorem p18987_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18987 65536 :=
  halves 18987 65536 (p18987_17 inv) (p84523_17 inv)
private def b51755_16 : Row314RegisteredPathCover.Tree Slot := (leaf 51755 16 w7 w100)
private theorem p51755_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51755 65536 :=
  cover inv provides shifted (by decide +kernel) b51755_16 51755 65536 (by decide +kernel)
private theorem p18987_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18987 32768 :=
  halves 18987 32768 (p18987_16 inv) (p51755_16 inv)
private theorem p2603_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2603 16384 :=
  halves 2603 16384 (p2603_15 inv) (p18987_15 inv)
private def b10795_16 : Row314RegisteredPathCover.Tree Slot := (leaf 10795 16 w7 w142)
private theorem p10795_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10795 65536 :=
  cover inv provides shifted (by decide +kernel) b10795_16 10795 65536 (by decide +kernel)
private def b43563_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 43563 19 w70 w58) (leaf 305707 19 w138 w54)) (Row314RegisteredPathCover.Tree.branch (leaf 174635 19 w7 w65) (leaf 436779 19 w7 w219)))
private theorem p43563_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43563 131072 :=
  cover inv provides shifted (by decide +kernel) b43563_17 43563 131072 (by decide +kernel)
private def b109099_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 109099 20 w7 w58) (leaf 633387 20 w138 w230))
private theorem p109099_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109099 524288 :=
  cover inv provides shifted (by decide +kernel) b109099_19 109099 524288 (by decide +kernel)
private def b371243_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 371243 21 w138 w42) (Row314RegisteredPathCover.Tree.branch (leaf 1419819 22 w70 w71) (Row314RegisteredPathCover.Tree.branch (leaf 3516971 23 w84 w161) (leaf 7711275 23 w70 w42))))
private theorem p371243_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371243 1048576 :=
  cover inv provides shifted (by decide +kernel) b371243_20 371243 1048576 (by decide +kernel)
private def b895531_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 895531 22 w138 w42) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2992683 26 w138 w15) (leaf 36547115 26 w138 w290)) (Row314RegisteredPathCover.Tree.branch (leaf 19769899 26 w70 w117) (leaf 53324331 26 w300 w301))) (leaf 11381291 24 w70 w11)) (leaf 7186987 23 w7 w58)))
private theorem p895531_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 895531 2097152 :=
  cover inv provides shifted (by decide +kernel) b895531_21 895531 2097152 (by decide +kernel)
private def b1944107_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1944107 22 w7 w58) (Row314RegisteredPathCover.Tree.branch (leaf 4041259 23 w5 w233) (Row314RegisteredPathCover.Tree.branch (leaf 8235563 24 w84 w241) (leaf 16624171 24 w70 w198))))
private theorem p1944107_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1944107 2097152 :=
  cover inv provides shifted (by decide +kernel) b1944107_21 1944107 2097152 (by decide +kernel)
private theorem p895531_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 895531 1048576 :=
  halves 895531 1048576 (p895531_21 inv) (p1944107_21 inv)
private theorem p371243_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 371243 524288 :=
  halves 371243 524288 (p371243_20 inv) (p895531_20 inv)
private theorem p109099_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109099 262144 :=
  halves 109099 262144 (p109099_19 inv) (p371243_19 inv)
private def b240171_18 : Row314RegisteredPathCover.Tree Slot := (leaf 240171 18 w138 w54)
private theorem p240171_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 240171 262144 :=
  cover inv provides shifted (by decide +kernel) b240171_18 240171 262144 (by decide +kernel)
private theorem p109099_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109099 131072 :=
  halves 109099 131072 (p109099_18 inv) (p240171_18 inv)
private theorem p43563_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43563 65536 :=
  halves 43563 65536 (p43563_17 inv) (p109099_17 inv)
private theorem p10795_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10795 32768 :=
  halves 10795 32768 (p10795_16 inv) (p43563_16 inv)
private def b27179_15 : Row314RegisteredPathCover.Tree Slot := (leaf 27179 15 w7 w100)
private theorem p27179_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27179 32768 :=
  cover inv provides shifted (by decide +kernel) b27179_15 27179 32768 (by decide +kernel)
private theorem p10795_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10795 16384 :=
  halves 10795 16384 (p10795_15 inv) (p27179_15 inv)
private theorem p2603_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2603 8192 :=
  halves 2603 8192 (p2603_14 inv) (p10795_14 inv)
private def b6699_13 : Row314RegisteredPathCover.Tree Slot := (leaf 6699 13 w5 w107)
private theorem p6699_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6699 8192 :=
  cover inv provides shifted (by decide +kernel) b6699_13 6699 8192 (by decide +kernel)
private theorem p2603_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2603 4096 :=
  halves 2603 4096 (p2603_13 inv) (p6699_13 inv)
private theorem p555_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 555 2048 :=
  halves 555 2048 (p555_12 inv) (p2603_12 inv)
private def b1579_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1579 13 w5 w100) (leaf 5675 13 w5 w27)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3627 14 w5 w27) (leaf 11819 14 w5 w100)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7723 15 w5 w100) (leaf 24107 15 w5 w27)) (Row314RegisteredPathCover.Tree.branch (leaf 15915 15 w85 w54) (leaf 32299 15 w94 w95)))))
private theorem p1579_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1579 2048 :=
  cover inv provides shifted (by decide +kernel) b1579_11 1579 2048 (by decide +kernel)
private theorem p555_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 555 1024 :=
  halves 555 1024 (p555_11 inv) (p1579_11 inv)
private theorem p43_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 512 :=
  halves 43 512 (p43_10 inv) (p555_10 inv)
private def b299_9 : Row314RegisteredPathCover.Tree Slot := (leaf 299 9 w7 w39)
private theorem p299_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 299 512 :=
  cover inv provides shifted (by decide +kernel) b299_9 299 512 (by decide +kernel)
private theorem p43_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 256 :=
  halves 43 256 (p43_9 inv) (p299_9 inv)
private def b171_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 171 11 w5 w56) (leaf 1195 11 w5 w27)) (Row314RegisteredPathCover.Tree.branch (leaf 683 11 w7 w15) (leaf 1707 11 w70 w15))) (Row314RegisteredPathCover.Tree.branch (leaf 427 10 w5 w27) (leaf 939 10 w5 w49)))
private theorem p171_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 171 256 :=
  cover inv provides shifted (by decide +kernel) b171_8 171 256 (by decide +kernel)
private theorem p43_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 128 :=
  halves 43 128 (p43_8 inv) (p171_8 inv)
private def b107_13 : Row314RegisteredPathCover.Tree Slot := (leaf 107 13 w14 w15)
private theorem p107_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 8192 :=
  cover inv provides shifted (by decide +kernel) b107_13 107 8192 (by decide +kernel)
private def b4203_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4203 16 w7 w140) (leaf 36971 16 w7 w6))
private theorem p4203_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4203 32768 :=
  cover inv provides shifted (by decide +kernel) b4203_15 4203 32768 (by decide +kernel)
private def b20587_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20587 18 w7 w140) (leaf 151659 18 w111 w159)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 86123 19 w70 w40) (leaf 348267 19 w111 w159)) (Row314RegisteredPathCover.Tree.branch (leaf 217195 19 w7 w184) (leaf 479339 19 w7 w140)))) (leaf 53355 16 w70 w54))
private theorem p20587_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20587 32768 :=
  cover inv provides shifted (by decide +kernel) b20587_15 20587 32768 (by decide +kernel)
private theorem p4203_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4203 16384 :=
  halves 4203 16384 (p4203_15 inv) (p20587_15 inv)
private def b12395_14 : Row314RegisteredPathCover.Tree Slot := (leaf 12395 14 w7 w58)
private theorem p12395_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12395 16384 :=
  cover inv provides shifted (by decide +kernel) b12395_14 12395 16384 (by decide +kernel)
private theorem p4203_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4203 8192 :=
  halves 4203 8192 (p4203_14 inv) (p12395_14 inv)
private theorem p107_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 4096 :=
  halves 107 4096 (p107_13 inv) (p4203_13 inv)
private def b2155_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2155 12 w70 w40)
private theorem p2155_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2155 4096 :=
  cover inv provides shifted (by decide +kernel) b2155_12 2155 4096 (by decide +kernel)
private theorem p107_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 2048 :=
  halves 107 2048 (p107_12 inv) (p2155_12 inv)
private def b1131_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1131 15 w69 w15) (leaf 17515 15 w69 w21)) (Row314RegisteredPathCover.Tree.branch (leaf 9323 15 w70 w39) (leaf 25707 15 w70 w21))) (Row314RegisteredPathCover.Tree.branch (leaf 5227 14 w70 w39) (leaf 13419 14 w70 w21))) (leaf 3179 12 w14 w15))
private theorem p1131_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1131 2048 :=
  cover inv provides shifted (by decide +kernel) b1131_11 1131 2048 (by decide +kernel)
private theorem p107_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 1024 :=
  halves 107 1024 (p107_11 inv) (p1131_11 inv)
private def b619_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 619 14 w70 w40) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8811 17 w85 w54) (Row314RegisteredPathCover.Tree.branch (leaf 74347 18 w70 w11) (Row314RegisteredPathCover.Tree.branch (leaf 205419 19 w7 w140) (leaf 467563 19 w7 w110)))) (leaf 41579 16 w5 w155)) (leaf 25195 15 w7 w67)))
private theorem p619_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 619 8192 :=
  cover inv provides shifted (by decide +kernel) b619_13 619 8192 (by decide +kernel)
private def b4715_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4715 16 w70 w40) (Row314RegisteredPathCover.Tree.branch (leaf 37483 17 w14 w76) (leaf 103019 17 w5 w136))) (leaf 21099 15 w5 w43)) (leaf 12907 14 w14 w15))
private theorem p4715_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4715 8192 :=
  cover inv provides shifted (by decide +kernel) b4715_13 4715 8192 (by decide +kernel)
private theorem p619_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 619 4096 :=
  halves 619 4096 (p619_13 inv) (p4715_13 inv)
private def b2667_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2667 16 w70 w19) (leaf 35435 16 w7 w21)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19051 17 w70 w19) (leaf 84587 17 w5 w6)) (Row314RegisteredPathCover.Tree.branch (leaf 51819 17 w7 w146) (leaf 117355 17 w7 w15)))) (Row314RegisteredPathCover.Tree.branch (leaf 10859 15 w7 w21) (leaf 27243 15 w14 w19)))
private theorem p2667_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2667 8192 :=
  cover inv provides shifted (by decide +kernel) b2667_13 2667 8192 (by decide +kernel)
private def b6763_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6763 16 w69 w19) (Row314RegisteredPathCover.Tree.branch (leaf 39531 17 w5 w168) (leaf 105067 17 w7 w100))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23147 18 w69 w19) (leaf 154219 18 w5 w65)) (Row314RegisteredPathCover.Tree.branch (leaf 88683 18 w14 w128) (leaf 219755 18 w14 w15))) (leaf 55915 16 w36 w40)))
private theorem p6763_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6763 16384 :=
  cover inv provides shifted (by decide +kernel) b6763_14 6763 16384 (by decide +kernel)
private def b14955_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14955 16 w5 w65) (Row314RegisteredPathCover.Tree.branch (leaf 47723 17 w111 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 113259 19 w14 w15) (leaf 375403 19 w7 w146)) (leaf 244331 18 w34 w128)))) (leaf 31339 15 w36 w40))
private theorem p14955_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14955 16384 :=
  cover inv provides shifted (by decide +kernel) b14955_14 14955 16384 (by decide +kernel)
private theorem p6763_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6763 8192 :=
  halves 6763 8192 (p6763_14 inv) (p14955_14 inv)
private theorem p2667_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2667 4096 :=
  halves 2667 4096 (p2667_13 inv) (p6763_13 inv)
private theorem p619_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 619 2048 :=
  halves 619 2048 (p619_12 inv) (p2667_12 inv)
private def b1643_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1643 13 w14 w19) (leaf 5739 13 w70 w19)) (Row314RegisteredPathCover.Tree.branch (leaf 3691 13 w7 w67) (Row314RegisteredPathCover.Tree.branch (leaf 7787 14 w14 w19) (leaf 15979 14 w70 w19))))
private theorem p1643_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1643 2048 :=
  cover inv provides shifted (by decide +kernel) b1643_11 1643 2048 (by decide +kernel)
private theorem p619_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 619 1024 :=
  halves 619 1024 (p619_11 inv) (p1643_11 inv)
private theorem p107_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 512 :=
  halves 107 512 (p107_10 inv) (p619_10 inv)
private def b363_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 363 13 w7 w58) (leaf 4459 13 w7 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 2411 13 w5 w102) (leaf 6507 13 w70 w76))) (Row314RegisteredPathCover.Tree.branch (leaf 1387 12 w7 w58) (leaf 3435 12 w14 w19)))
private theorem p363_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 363 1024 :=
  cover inv provides shifted (by decide +kernel) b363_10 363 1024 (by decide +kernel)
private def b875_11 : Row314RegisteredPathCover.Tree Slot := (leaf 875 11 w7 w58)
private theorem p875_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 875 2048 :=
  cover inv provides shifted (by decide +kernel) b875_11 875 2048 (by decide +kernel)
private def b1899_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1899 14 w72 w95) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10091 17 w7 w65) (leaf 75627 17 w7 w19)) (Row314RegisteredPathCover.Tree.branch (leaf 42859 17 w5 w38) (leaf 108395 17 w70 w54))) (Row314RegisteredPathCover.Tree.branch (leaf 26475 16 w70 w54) (leaf 59243 16 w7 w65)))) (leaf 5995 13 w53 w54))
private theorem p1899_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1899 4096 :=
  cover inv provides shifted (by decide +kernel) b1899_12 1899 4096 (by decide +kernel)
private def b3947_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3947 12 w69 w19)
private theorem p3947_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3947 4096 :=
  cover inv provides shifted (by decide +kernel) b3947_12 3947 4096 (by decide +kernel)
private theorem p1899_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1899 2048 :=
  halves 1899 2048 (p1899_12 inv) (p3947_12 inv)
private theorem p875_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 875 1024 :=
  halves 875 1024 (p875_11 inv) (p1899_11 inv)
private theorem p363_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 363 512 :=
  halves 363 512 (p363_10 inv) (p875_10 inv)
private theorem p107_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 256 :=
  halves 107 256 (p107_9 inv) (p363_9 inv)
private def b235_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 235 11 w7 w6) (leaf 1259 11 w7 w42)) (Row314RegisteredPathCover.Tree.branch (leaf 747 11 w53 w54) (Row314RegisteredPathCover.Tree.branch (leaf 1771 12 w7 w6) (leaf 3819 12 w7 w42))))
private theorem p235_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 235 512 :=
  cover inv provides shifted (by decide +kernel) b235_9 235 512 (by decide +kernel)
private def b491_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 491 12 w7 w23) (leaf 2539 12 w34 w54))
private theorem p491_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 491 2048 :=
  cover inv provides shifted (by decide +kernel) b491_11 491 2048 (by decide +kernel)
private def b1515_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1515 15 w7 w127) (leaf 17899 15 w7 w37)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9707 16 w7 w127) (leaf 42475 16 w7 w37)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26091 17 w5 w165) (leaf 91627 17 w5 w27)) (leaf 58859 16 w5 w107)))) (leaf 5611 13 w7 w23))
private theorem p1515_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1515 4096 :=
  cover inv provides shifted (by decide +kernel) b1515_12 1515 4096 (by decide +kernel)
private def b3563_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3563 14 w7 w23) (Row314RegisteredPathCover.Tree.branch (leaf 11755 15 w7 w71) (leaf 28139 15 w5 w65))) (Row314RegisteredPathCover.Tree.branch (leaf 7659 14 w5 w6) (leaf 15851 14 w34 w54)))
private theorem p3563_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3563 4096 :=
  cover inv provides shifted (by decide +kernel) b3563_12 3563 4096 (by decide +kernel)
private theorem p1515_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1515 2048 :=
  halves 1515 2048 (p1515_12 inv) (p3563_12 inv)
private theorem p491_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 491 1024 :=
  halves 491 1024 (p491_11 inv) (p1515_11 inv)
private def b1003_10 : Row314RegisteredPathCover.Tree Slot := (leaf 1003 10 w53 w54)
private theorem p1003_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1003 1024 :=
  cover inv provides shifted (by decide +kernel) b1003_10 1003 1024 (by decide +kernel)
private theorem p491_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 491 512 :=
  halves 491 512 (p491_10 inv) (p1003_10 inv)
private theorem p235_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 235 256 :=
  halves 235 256 (p235_9 inv) (p491_9 inv)
private theorem p107_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107 128 :=
  halves 107 128 (p107_8 inv) (p235_8 inv)
private theorem p43_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43 64 :=
  halves 43 64 (p43_7 inv) (p107_7 inv)
private theorem p11_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11 32 :=
  halves 11 32 (p11_6 inv) (p43_6 inv)
private def b27_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 27 9 w36 w19) (leaf 283 9 w7 w11))
private theorem p27_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27 256 :=
  cover inv provides shifted (by decide +kernel) b27_8 27 256 (by decide +kernel)
private def b155_10 : Row314RegisteredPathCover.Tree Slot := (leaf 155 10 w5 w41)
private theorem p155_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 155 1024 :=
  cover inv provides shifted (by decide +kernel) b155_10 155 1024 (by decide +kernel)
private def b667_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 667 13 w5 w37) (leaf 4763 13 w5 w42)) (leaf 2715 12 w7 w11))
private theorem p667_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 667 2048 :=
  cover inv provides shifted (by decide +kernel) b667_11 667 2048 (by decide +kernel)
private def b1691_13 : Row314RegisteredPathCover.Tree Slot := (leaf 1691 13 w7 w11)
private theorem p1691_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1691 8192 :=
  cover inv provides shifted (by decide +kernel) b1691_13 1691 8192 (by decide +kernel)
private def b5787_14 : Row314RegisteredPathCover.Tree Slot := (leaf 5787 14 w5 w6)
private theorem p5787_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5787 16384 :=
  cover inv provides shifted (by decide +kernel) b5787_14 5787 16384 (by decide +kernel)
private def b13979_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13979 17 w70 w148) (leaf 79515 17 w70 w19))
private theorem p13979_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13979 65536 :=
  cover inv provides shifted (by decide +kernel) b13979_16 13979 65536 (by decide +kernel)
private def b46747_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 46747 18 w70 w19) (leaf 177819 18 w70 w148))
private theorem p46747_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 46747 131072 :=
  cover inv provides shifted (by decide +kernel) b46747_17 46747 131072 (by decide +kernel)
private def b112283_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 112283 19 w70 w123) (leaf 374427 19 w70 w19))
private theorem p112283_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 112283 262144 :=
  cover inv provides shifted (by decide +kernel) b112283_18 112283 262144 (by decide +kernel)
private def b243355_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 243355 20 w70 w19) (leaf 767643 20 w70 w123)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 505499 21 w70 w123) (leaf 1554075 21 w70 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1029787 22 w70 w123) (leaf 3126939 22 w70 w19)) (leaf 2078363 21 w36 w245))))
private theorem p243355_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 243355 262144 :=
  cover inv provides shifted (by decide +kernel) b243355_18 243355 262144 (by decide +kernel)
private theorem p112283_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 112283 131072 :=
  halves 112283 131072 (p112283_18 inv) (p243355_18 inv)
private theorem p46747_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 46747 65536 :=
  halves 46747 65536 (p46747_17 inv) (p112283_17 inv)
private theorem p13979_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13979 32768 :=
  halves 13979 32768 (p13979_16 inv) (p46747_16 inv)
private def b30363_15 : Row314RegisteredPathCover.Tree Slot := (leaf 30363 15 w14 w15)
private theorem p30363_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30363 32768 :=
  cover inv provides shifted (by decide +kernel) b30363_15 30363 32768 (by decide +kernel)
private theorem p13979_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13979 16384 :=
  halves 13979 16384 (p13979_15 inv) (p30363_15 inv)
private theorem p5787_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5787 8192 :=
  halves 5787 8192 (p5787_14 inv) (p13979_14 inv)
private theorem p1691_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1691 4096 :=
  halves 1691 4096 (p1691_13 inv) (p5787_13 inv)
private def b3739_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3739 13 w14 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7835 15 w7 w11) (leaf 24219 15 w14 w19)) (leaf 16027 14 w53 w42)))
private theorem p3739_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3739 4096 :=
  cover inv provides shifted (by decide +kernel) b3739_12 3739 4096 (by decide +kernel)
private theorem p1691_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1691 2048 :=
  halves 1691 2048 (p1691_12 inv) (p3739_12 inv)
private theorem p667_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 667 1024 :=
  halves 667 1024 (p667_11 inv) (p1691_11 inv)
private theorem p155_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 155 512 :=
  halves 155 512 (p155_10 inv) (p667_10 inv)
private def b411_9 : Row314RegisteredPathCover.Tree Slot := (leaf 411 9 w14 w19)
private theorem p411_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 411 512 :=
  cover inv provides shifted (by decide +kernel) b411_9 411 512 (by decide +kernel)
private theorem p155_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 155 256 :=
  halves 155 256 (p155_9 inv) (p411_9 inv)
private theorem p27_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27 128 :=
  halves 27 128 (p27_8 inv) (p155_8 inv)
private def b91_8 : Row314RegisteredPathCover.Tree Slot := (leaf 91 8 w7 w11)
private theorem p91_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 91 256 :=
  cover inv provides shifted (by decide +kernel) b91_8 91 256 (by decide +kernel)
private def b219_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 219 16 w138 w95) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 32987 18 w5 w56) (Row314RegisteredPathCover.Tree.branch (leaf 164059 19 w138 w80) (Row314RegisteredPathCover.Tree.branch (leaf 426203 20 w69 w40) (Row314RegisteredPathCover.Tree.branch (leaf 950491 21 w34 w6) (leaf 1999067 21 w138 w40))))) (leaf 98523 17 w84 w40))) (leaf 16603 15 w34 w11))
private theorem p219_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 16384 :=
  cover inv provides shifted (by decide +kernel) b219_14 219 16384 (by decide +kernel)
private def b8411_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8411 16 w34 w11) (leaf 41179 16 w34 w15)) (leaf 24795 15 w138 w95))
private theorem p8411_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8411 16384 :=
  cover inv provides shifted (by decide +kernel) b8411_14 8411 16384 (by decide +kernel)
private theorem p219_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 8192 :=
  halves 219 8192 (p219_14 inv) (p8411_14 inv)
private def b4315_13 : Row314RegisteredPathCover.Tree Slot := (leaf 4315 13 w7 w37)
private theorem p4315_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4315 8192 :=
  cover inv provides shifted (by decide +kernel) b4315_13 4315 8192 (by decide +kernel)
private theorem p219_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 4096 :=
  halves 219 4096 (p219_13 inv) (p4315_13 inv)
private def b2267_14 : Row314RegisteredPathCover.Tree Slot := (leaf 2267 14 w34 w6)
private theorem p2267_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2267 16384 :=
  cover inv provides shifted (by decide +kernel) b2267_14 2267 16384 (by decide +kernel)
private def b10459_15 : Row314RegisteredPathCover.Tree Slot := (leaf 10459 15 w7 w37)
private theorem p10459_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10459 32768 :=
  cover inv provides shifted (by decide +kernel) b10459_15 10459 32768 (by decide +kernel)
private def b26843_16 : Row314RegisteredPathCover.Tree Slot := (leaf 26843 16 w5 w151)
private theorem p26843_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26843 65536 :=
  cover inv provides shifted (by decide +kernel) b26843_16 26843 65536 (by decide +kernel)
private def b59611_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 59611 23 w7 w236) (leaf 4253915 23 w7 w151)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2156763 24 w70 w40) (leaf 10545371 24 w70 w285)) (leaf 6351067 23 w70 w15))) (Row314RegisteredPathCover.Tree.branch (leaf 1108187 22 w7 w151) (leaf 3205339 22 w7 w236))) (leaf 583899 20 w158 w159))
private theorem p59611_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59611 524288 :=
  cover inv provides shifted (by decide +kernel) b59611_19 59611 524288 (by decide +kernel)
private def b321755_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 321755 23 w158 w159) (leaf 4516059 23 w72 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2418907 24 w53 w15) (leaf 10807515 24 w5 w42)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6613211 25 w53 w239) (leaf 23390427 25 w53 w15)) (leaf 15001819 24 w72 w54))))
private theorem p321755_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 321755 2097152 :=
  cover inv provides shifted (by decide +kernel) b321755_21 321755 2097152 (by decide +kernel)
private def b1370331_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1370331 23 w268 w269) (leaf 5564635 23 w138 w239)) (leaf 3467483 22 w158 w159))
private theorem p1370331_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1370331 2097152 :=
  cover inv provides shifted (by decide +kernel) b1370331_21 1370331 2097152 (by decide +kernel)
private theorem p321755_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 321755 1048576 :=
  halves 321755 1048576 (p321755_21 inv) (p1370331_21 inv)
private def b846043_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 846043 23 w5 w153) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5040347 25 w70 w48) (leaf 21817563 25 w70 w166)) (leaf 13428955 24 w70 w39)))
private theorem p846043_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 846043 4194304 :=
  cover inv provides shifted (by decide +kernel) b846043_22 846043 4194304 (by decide +kernel)
private def b2943195_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2943195 27 w72 w231) (leaf 70052059 27 w268 w269)) (Row314RegisteredPathCover.Tree.branch (leaf 36497627 27 w138 w239) (Row314RegisteredPathCover.Tree.branch (leaf 103606491 28 w274 w159) (leaf 237824219 28 w331 w257))))
private theorem p2943195_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2943195 33554432 :=
  cover inv provides shifted (by decide +kernel) b2943195_25 2943195 33554432 (by decide +kernel)
private def b19720411_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19720411 28 w5 w155) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 153938139 30 w53 w41) (Row314RegisteredPathCover.Tree.branch (leaf 690809051 31 w53 w145) (leaf 1764550875 31 w5 w209))) (leaf 422373595 29 w85 w257))) (leaf 86829275 27 w70 w239)) (leaf 53274843 26 w138 w239))
private theorem p19720411_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19720411 33554432 :=
  cover inv provides shifted (by decide +kernel) b19720411_25 19720411 33554432 (by decide +kernel)
private theorem p2943195_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2943195 16777216 :=
  halves 2943195 16777216 (p2943195_25 inv) (p19720411_25 inv)
private def b11331803_24 : Row314RegisteredPathCover.Tree Slot := (leaf 11331803 24 w5 w286)
private theorem p11331803_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11331803 16777216 :=
  cover inv provides shifted (by decide +kernel) b11331803_24 11331803 16777216 (by decide +kernel)
private theorem p2943195_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2943195 8388608 :=
  halves 2943195 8388608 (p2943195_24 inv) (p11331803_24 inv)
private def b7137499_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7137499 25 w5 w286) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23914715 28 w5 w284) (leaf 158132443 28 w111 w257)) (leaf 91023579 27 w288 w159)) (leaf 57469147 26 w72 w163)))
private theorem p7137499_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7137499 16777216 :=
  cover inv provides shifted (by decide +kernel) b7137499_24 7137499 16777216 (by decide +kernel)
private def b15526107_26 : Row314RegisteredPathCover.Tree Slot := (leaf 15526107 26 w5 w284)
private theorem p15526107_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15526107 67108864 :=
  cover inv provides shifted (by decide +kernel) b15526107_26 15526107 67108864 (by decide +kernel)
private def b49080539_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 49080539 28 w288 w159) (Row314RegisteredPathCover.Tree.branch (leaf 183298267 29 w186 w257) (Row314RegisteredPathCover.Tree.branch (leaf 451733723 30 w85 w257) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 988604635 32 w223 w231) (leaf 3136088283 32 w138 w257)) (leaf 2062346459 31 w364 w231)))))
private theorem p49080539_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49080539 134217728 :=
  cover inv provides shifted (by decide +kernel) b49080539_27 49080539 134217728 (by decide +kernel)
private def b116189403_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 116189403 29 w288 w159) (leaf 384624859 29 w138 w345)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 250407131 30 w152 w352) (Row314RegisteredPathCover.Tree.branch (leaf 787278043 31 w138 w352) (leaf 1861019867 31 w268 w128))) (Row314RegisteredPathCover.Tree.branch (leaf 518842587 30 w288 w159) (leaf 1055713499 30 w138 w352))))
private theorem p116189403_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 116189403 134217728 :=
  cover inv provides shifted (by decide +kernel) b116189403_27 116189403 134217728 (by decide +kernel)
private theorem p49080539_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49080539 67108864 :=
  halves 49080539 67108864 (p49080539_27 inv) (p116189403_27 inv)
private theorem p15526107_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15526107 33554432 :=
  halves 15526107 33554432 (p15526107_26 inv) (p49080539_26 inv)
private def b32303323_25 : Row314RegisteredPathCover.Tree Slot := (leaf 32303323 25 w72 w163)
private theorem p32303323_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32303323 33554432 :=
  cover inv provides shifted (by decide +kernel) b32303323_25 32303323 33554432 (by decide +kernel)
private theorem p15526107_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15526107 16777216 :=
  halves 15526107 16777216 (p15526107_25 inv) (p32303323_25 inv)
private theorem p7137499_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7137499 8388608 :=
  halves 7137499 8388608 (p7137499_24 inv) (p15526107_24 inv)
private theorem p2943195_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2943195 4194304 :=
  halves 2943195 4194304 (p2943195_23 inv) (p7137499_23 inv)
private theorem p846043_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 846043 2097152 :=
  halves 846043 2097152 (p846043_22 inv) (p2943195_22 inv)
private def b1894619_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1894619 21 w158 w159)
private theorem p1894619_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1894619 2097152 :=
  cover inv provides shifted (by decide +kernel) b1894619_21 1894619 2097152 (by decide +kernel)
private theorem p846043_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 846043 1048576 :=
  halves 846043 1048576 (p846043_21 inv) (p1894619_21 inv)
private theorem p321755_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 321755 524288 :=
  halves 321755 524288 (p321755_20 inv) (p846043_20 inv)
private theorem p59611_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59611 262144 :=
  halves 59611 262144 (p59611_19 inv) (p321755_19 inv)
private def b190683_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 190683 19 w158 w159) (Row314RegisteredPathCover.Tree.branch (leaf 452827 20 w7 w81) (Row314RegisteredPathCover.Tree.branch (leaf 977115 21 w5 w139) (Row314RegisteredPathCover.Tree.branch (leaf 2025691 22 w5 w155) (leaf 4122843 22 w70 w40)))))
private theorem p190683_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 190683 262144 :=
  cover inv provides shifted (by decide +kernel) b190683_18 190683 262144 (by decide +kernel)
private theorem p59611_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59611 131072 :=
  halves 59611 131072 (p59611_18 inv) (p190683_18 inv)
private def b125147_19 : Row314RegisteredPathCover.Tree Slot := (leaf 125147 19 w5 w155)
private theorem p125147_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125147 524288 :=
  cover inv provides shifted (by decide +kernel) b125147_19 125147 524288 (by decide +kernel)
private def b387291_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 387291 26 w7 w110) (Row314RegisteredPathCover.Tree.branch (leaf 33941723 27 w14 w96) (Row314RegisteredPathCover.Tree.branch (leaf 101050587 28 w138 w148) (leaf 235268315 28 w138 w330))))
private theorem p387291_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 33554432 :=
  cover inv provides shifted (by decide +kernel) b387291_25 387291 33554432 (by decide +kernel)
private def b17164507_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17164507 29 w111 w335) (leaf 285599963 29 w111 w341)) (leaf 151382235 28 w5 w242)) (Row314RegisteredPathCover.Tree.branch (leaf 84273371 28 w111 w58) (leaf 218491099 28 w7 w31))) (leaf 50718939 26 w5 w233))
private theorem p17164507_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17164507 33554432 :=
  cover inv provides shifted (by decide +kernel) b17164507_25 17164507 33554432 (by decide +kernel)
private theorem p387291_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 16777216 :=
  halves 387291 16777216 (p387291_25 inv) (p17164507_25 inv)
private def b8775899_24 : Row314RegisteredPathCover.Tree Slot := (leaf 8775899 24 w5 w283)
private theorem p8775899_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8775899 16777216 :=
  cover inv provides shifted (by decide +kernel) b8775899_24 8775899 16777216 (by decide +kernel)
private theorem p387291_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 8388608 :=
  halves 387291 8388608 (p387291_24 inv) (p8775899_24 inv)
private def b4581595_25 : Row314RegisteredPathCover.Tree Slot := (leaf 4581595 25 w138 w159)
private theorem p4581595_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4581595 33554432 :=
  cover inv provides shifted (by decide +kernel) b4581595_25 4581595 33554432 (by decide +kernel)
private def b21358811_26 : Row314RegisteredPathCover.Tree Slot := (leaf 21358811 26 w5 w283)
private theorem p21358811_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21358811 67108864 :=
  cover inv provides shifted (by decide +kernel) b21358811_26 21358811 67108864 (by decide +kernel)
private def b54913243_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54913243 30 w7 w338) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 591784155 32 w111 w370) (leaf 2739267803 32 w5 w171)) (leaf 1665525979 31 w111 w366))) (leaf 323348699 29 w7 w148))
private theorem p54913243_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54913243 268435456 :=
  cover inv provides shifted (by decide +kernel) b54913243_28 54913243 268435456 (by decide +kernel)
private def b189130971_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 189130971 30 w111 w270) (leaf 726001883 30 w7 w148)) (Row314RegisteredPathCover.Tree.branch (leaf 457566427 30 w53 w179) (Row314RegisteredPathCover.Tree.branch (leaf 994437339 31 w53 w239) (leaf 2068179163 31 w7 w148))))
private theorem p189130971_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189130971 268435456 :=
  cover inv provides shifted (by decide +kernel) b189130971_28 189130971 268435456 (by decide +kernel)
private theorem p54913243_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54913243 134217728 :=
  halves 54913243 134217728 (p54913243_28 inv) (p189130971_28 inv)
private def b122022107_27 : Row314RegisteredPathCover.Tree Slot := (leaf 122022107 27 w111 w15)
private theorem p122022107_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 122022107 134217728 :=
  cover inv provides shifted (by decide +kernel) b122022107_27 122022107 134217728 (by decide +kernel)
private theorem p54913243_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54913243 67108864 :=
  halves 54913243 67108864 (p54913243_27 inv) (p122022107_27 inv)
private theorem p21358811_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21358811 33554432 :=
  halves 21358811 33554432 (p21358811_26 inv) (p54913243_26 inv)
private theorem p4581595_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4581595 16777216 :=
  halves 4581595 16777216 (p4581595_25 inv) (p21358811_25 inv)
private def b12970203_24 : Row314RegisteredPathCover.Tree Slot := (leaf 12970203 24 w7 w110)
private theorem p12970203_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12970203 16777216 :=
  cover inv provides shifted (by decide +kernel) b12970203_24 12970203 16777216 (by decide +kernel)
private theorem p4581595_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4581595 8388608 :=
  halves 4581595 8388608 (p4581595_24 inv) (p12970203_24 inv)
private theorem p387291_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 4194304 :=
  halves 387291 4194304 (p387291_23 inv) (p4581595_23 inv)
private def b2484443_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2484443 22 w5 w151)
private theorem p2484443_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2484443 4194304 :=
  cover inv provides shifted (by decide +kernel) b2484443_22 2484443 4194304 (by decide +kernel)
private theorem p387291_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 2097152 :=
  halves 387291 2097152 (p387291_22 inv) (p2484443_22 inv)
private def b1435867_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1435867 21 w72 w112)
private theorem p1435867_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1435867 2097152 :=
  cover inv provides shifted (by decide +kernel) b1435867_21 1435867 2097152 (by decide +kernel)
private theorem p387291_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 1048576 :=
  halves 387291 1048576 (p387291_21 inv) (p1435867_21 inv)
private def b911579_20 : Row314RegisteredPathCover.Tree Slot := (leaf 911579 20 w5 w136)
private theorem p911579_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 911579 1048576 :=
  cover inv provides shifted (by decide +kernel) b911579_20 911579 1048576 (by decide +kernel)
private theorem p387291_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 387291 524288 :=
  halves 387291 524288 (p387291_20 inv) (p911579_20 inv)
private theorem p125147_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125147 262144 :=
  halves 125147 262144 (p125147_19 inv) (p387291_19 inv)
private def b256219_22 : Row314RegisteredPathCover.Tree Slot := (leaf 256219 22 w5 w136)
private theorem p256219_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256219 4194304 :=
  cover inv provides shifted (by decide +kernel) b256219_22 256219 4194304 (by decide +kernel)
private def b2353371_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2353371 24 w7 w11) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10741979 28 w223 w54) (leaf 144959707 28 w274 w159)) (Row314RegisteredPathCover.Tree.branch (leaf 77850843 28 w138 w96) (leaf 212068571 28 w138 w239))) (leaf 44296411 26 w5 w298)) (leaf 27519195 25 w5 w294))) (leaf 6547675 23 w7 w189))
private theorem p2353371_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2353371 4194304 :=
  cover inv provides shifted (by decide +kernel) b2353371_22 2353371 4194304 (by decide +kernel)
private theorem p256219_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256219 2097152 :=
  halves 256219 2097152 (p256219_22 inv) (p2353371_22 inv)
private def b1304795_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1304795 21 w5 w209)
private theorem p1304795_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1304795 2097152 :=
  cover inv provides shifted (by decide +kernel) b1304795_21 1304795 2097152 (by decide +kernel)
private theorem p256219_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256219 1048576 :=
  halves 256219 1048576 (p256219_21 inv) (p1304795_21 inv)
private def b780507_20 : Row314RegisteredPathCover.Tree Slot := (leaf 780507 20 w5 w155)
private theorem p780507_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 780507 1048576 :=
  cover inv provides shifted (by decide +kernel) b780507_20 780507 1048576 (by decide +kernel)
private theorem p256219_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256219 524288 :=
  halves 256219 524288 (p256219_20 inv) (p780507_20 inv)
private def b518363_19 : Row314RegisteredPathCover.Tree Slot := (leaf 518363 19 w5 w139)
private theorem p518363_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 518363 524288 :=
  cover inv provides shifted (by decide +kernel) b518363_19 518363 524288 (by decide +kernel)
private theorem p256219_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256219 262144 :=
  halves 256219 262144 (p256219_19 inv) (p518363_19 inv)
private theorem p125147_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125147 131072 :=
  halves 125147 131072 (p125147_18 inv) (p256219_18 inv)
private theorem p59611_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59611 65536 :=
  halves 59611 65536 (p59611_17 inv) (p125147_17 inv)
private theorem p26843_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26843 32768 :=
  halves 26843 32768 (p26843_16 inv) (p59611_16 inv)
private theorem p10459_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10459 16384 :=
  halves 10459 16384 (p10459_15 inv) (p26843_15 inv)
private theorem p2267_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2267 8192 :=
  halves 2267 8192 (p2267_14 inv) (p10459_14 inv)
private def b6363_13 : Row314RegisteredPathCover.Tree Slot := (leaf 6363 13 w34 w11)
private theorem p6363_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6363 8192 :=
  cover inv provides shifted (by decide +kernel) b6363_13 6363 8192 (by decide +kernel)
private theorem p2267_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2267 4096 :=
  halves 2267 4096 (p2267_13 inv) (p6363_13 inv)
private theorem p219_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 2048 :=
  halves 219 2048 (p219_12 inv) (p2267_12 inv)
private def b1243_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1243 11 w34 w32)
private theorem p1243_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1243 2048 :=
  cover inv provides shifted (by decide +kernel) b1243_11 1243 2048 (by decide +kernel)
private theorem p219_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 1024 :=
  halves 219 1024 (p219_11 inv) (p1243_11 inv)
private def b731_14 : Row314RegisteredPathCover.Tree Slot := (leaf 731 14 w7 w56)
private theorem p731_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 731 16384 :=
  cover inv provides shifted (by decide +kernel) b731_14 731 16384 (by decide +kernel)
private def b8923_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8923 16 w53 w15) (Row314RegisteredPathCover.Tree.branch (leaf 41691 17 w53 w32) (Row314RegisteredPathCover.Tree.branch (leaf 107227 18 w5 w182) (leaf 238299 18 w53 w11))))
private theorem p8923_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8923 32768 :=
  cover inv provides shifted (by decide +kernel) b8923_15 8923 32768 (by decide +kernel)
private def b25307_17 : Row314RegisteredPathCover.Tree Slot := (leaf 25307 17 w53 w42)
private theorem p25307_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25307 131072 :=
  cover inv provides shifted (by decide +kernel) b25307_17 25307 131072 (by decide +kernel)
private def b90843_18 : Row314RegisteredPathCover.Tree Slot := (leaf 90843 18 w5 w37)
private theorem p90843_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 90843 262144 :=
  cover inv provides shifted (by decide +kernel) b90843_18 90843 262144 (by decide +kernel)
private def b221915_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 221915 21 w53 w237) (Row314RegisteredPathCover.Tree.branch (leaf 1270491 22 w53 w65) (leaf 3367643 22 w5 w65))) (Row314RegisteredPathCover.Tree.branch (leaf 746203 21 w208 w19) (leaf 1794779 21 w5 w65)))
private theorem p221915_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 221915 524288 :=
  cover inv provides shifted (by decide +kernel) b221915_19 221915 524288 (by decide +kernel)
private def b484059_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 484059 22 w5 w249) (leaf 2581211 22 w69 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1532635 23 w5 w249) (leaf 5726939 23 w53 w258)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3629787 24 w53 w67) (leaf 12018395 24 w53 w258)) (Row314RegisteredPathCover.Tree.branch (leaf 7824091 24 w14 w112) (leaf 16212699 24 w5 w249)))))
private theorem p484059_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 484059 1048576 :=
  cover inv provides shifted (by decide +kernel) b484059_20 484059 1048576 (by decide +kernel)
private def b1008347_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1008347 24 w208 w112) (leaf 9396955 24 w186 w95)) (leaf 5202651 23 w111 w112)) (leaf 3105499 22 w36 w19)) (Row314RegisteredPathCover.Tree.branch (leaf 2056923 22 w53 w67) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4154075 24 w36 w19) (leaf 12542683 24 w5 w65)) (leaf 8348379 23 w53 w277))))
private theorem p1008347_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1008347 1048576 :=
  cover inv provides shifted (by decide +kernel) b1008347_20 1008347 1048576 (by decide +kernel)
private theorem p484059_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 484059 524288 :=
  halves 484059 524288 (p484059_20 inv) (p1008347_20 inv)
private theorem p221915_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 221915 262144 :=
  halves 221915 262144 (p221915_19 inv) (p484059_19 inv)
private theorem p90843_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 90843 131072 :=
  halves 90843 131072 (p90843_18 inv) (p221915_18 inv)
private theorem p25307_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25307 65536 :=
  halves 25307 65536 (p25307_17 inv) (p90843_17 inv)
private def b58075_16 : Row314RegisteredPathCover.Tree Slot := (leaf 58075 16 w53 w32)
private theorem p58075_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 58075 65536 :=
  cover inv provides shifted (by decide +kernel) b58075_16 58075 65536 (by decide +kernel)
private theorem p25307_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25307 32768 :=
  halves 25307 32768 (p25307_16 inv) (p58075_16 inv)
private theorem p8923_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8923 16384 :=
  halves 8923 16384 (p8923_15 inv) (p25307_15 inv)
private theorem p731_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 731 8192 :=
  halves 731 8192 (p731_14 inv) (p8923_14 inv)
private def b4827_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4827 17 w79 w15) (leaf 70363 17 w69 w15)) (leaf 37595 16 w53 w95)) (leaf 21211 15 w7 w56))
private theorem p4827_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4827 16384 :=
  cover inv provides shifted (by decide +kernel) b4827_14 4827 16384 (by decide +kernel)
private def b13019_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13019 15 w69 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29403 17 w111 w95) (leaf 94939 17 w7 w56)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 62171 18 w7 w56) (leaf 193243 18 w53 w95)) (leaf 127707 17 w70 w95))))
private theorem p13019_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13019 16384 :=
  cover inv provides shifted (by decide +kernel) b13019_14 13019 16384 (by decide +kernel)
private theorem p4827_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4827 8192 :=
  halves 4827 8192 (p4827_14 inv) (p13019_14 inv)
private theorem p731_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 731 4096 :=
  halves 731 4096 (p731_13 inv) (p4827_13 inv)
private def b2779_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2779 12 w34 w32)
private theorem p2779_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2779 4096 :=
  cover inv provides shifted (by decide +kernel) b2779_12 2779 4096 (by decide +kernel)
private theorem p731_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 731 2048 :=
  halves 731 2048 (p731_12 inv) (p2779_12 inv)
private def b1755_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1755 12 w7 w56)
private theorem p1755_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1755 4096 :=
  cover inv provides shifted (by decide +kernel) b1755_12 1755 4096 (by decide +kernel)
private def b3803_13 : Row314RegisteredPathCover.Tree Slot := (leaf 3803 13 w34 w32)
private theorem p3803_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803 8192 :=
  cover inv provides shifted (by decide +kernel) b3803_13 3803 8192 (by decide +kernel)
private def b7899_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7899 19 w5 w136) (Row314RegisteredPathCover.Tree.branch (leaf 270043 20 w186 w54) (leaf 794331 20 w34 w58)))
private theorem p7899_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7899 262144 :=
  cover inv provides shifted (by decide +kernel) b7899_18 7899 262144 (by decide +kernel)
private def b138971_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 138971 20 w72 w54) (Row314RegisteredPathCover.Tree.branch (leaf 663259 21 w34 w19) (Row314RegisteredPathCover.Tree.branch (leaf 1711835 22 w5 w136) (leaf 3808987 22 w5 w166)))) (Row314RegisteredPathCover.Tree.branch (leaf 401115 20 w5 w166) (leaf 925403 20 w5 w136)))
private theorem p138971_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 138971 262144 :=
  cover inv provides shifted (by decide +kernel) b138971_18 138971 262144 (by decide +kernel)
private theorem p7899_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7899 131072 :=
  halves 7899 131072 (p7899_18 inv) (p138971_18 inv)
private def b73435_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 73435 19 w34 w19) (leaf 335579 19 w111 w54)) (leaf 204507 18 w5 w136))
private theorem p73435_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 73435 131072 :=
  cover inv provides shifted (by decide +kernel) b73435_17 73435 131072 (by decide +kernel)
private theorem p7899_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7899 65536 :=
  halves 7899 65536 (p7899_17 inv) (p73435_17 inv)
private def b40667_16 : Row314RegisteredPathCover.Tree Slot := (leaf 40667 16 w5 w154)
private theorem p40667_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40667 65536 :=
  cover inv provides shifted (by decide +kernel) b40667_16 40667 65536 (by decide +kernel)
private theorem p7899_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7899 32768 :=
  halves 7899 32768 (p7899_16 inv) (p40667_16 inv)
private def b24283_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24283 19 w5 w154) (leaf 286427 19 w5 w172)) (leaf 155355 18 w5 w196)) (Row314RegisteredPathCover.Tree.branch (leaf 89819 18 w5 w172) (leaf 220891 18 w5 w154))) (Row314RegisteredPathCover.Tree.branch (leaf 57051 17 w5 w172) (leaf 122587 17 w5 w154)))
private theorem p24283_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24283 32768 :=
  cover inv provides shifted (by decide +kernel) b24283_15 24283 32768 (by decide +kernel)
private theorem p7899_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7899 16384 :=
  halves 7899 16384 (p7899_15 inv) (p24283_15 inv)
private def b16091_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16091 21 w152 w95) (Row314RegisteredPathCover.Tree.branch (leaf 1064667 22 w70 w95) (leaf 3161819 22 w70 w193))) (leaf 540379 20 w53 w95)) (Row314RegisteredPathCover.Tree.branch (leaf 278235 20 w138 w54) (leaf 802523 20 w34 w23))) (leaf 147163 18 w34 w67))
private theorem p16091_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16091 131072 :=
  cover inv provides shifted (by decide +kernel) b16091_17 16091 131072 (by decide +kernel)
private def b81627_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 81627 19 w5 w141) (leaf 343771 19 w34 w151)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 212699 20 w5 w151) (leaf 736987 20 w5 w141)) (Row314RegisteredPathCover.Tree.branch (leaf 474843 20 w14 w19) (leaf 999131 20 w69 w19))))
private theorem p81627_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 81627 131072 :=
  cover inv provides shifted (by decide +kernel) b81627_17 81627 131072 (by decide +kernel)
private theorem p16091_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16091 65536 :=
  halves 16091 65536 (p16091_17 inv) (p81627_17 inv)
private def b48859_16 : Row314RegisteredPathCover.Tree Slot := (leaf 48859 16 w158 w159)
private theorem p48859_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48859 65536 :=
  cover inv provides shifted (by decide +kernel) b48859_16 48859 65536 (by decide +kernel)
private theorem p16091_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16091 32768 :=
  halves 16091 32768 (p16091_16 inv) (p48859_16 inv)
private def b32475_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 32475 18 w34 w11) (leaf 163547 18 w5 w173)) (Row314RegisteredPathCover.Tree.branch (leaf 98011 18 w5 w190) (leaf 229083 18 w73 w19))) (Row314RegisteredPathCover.Tree.branch (leaf 65243 17 w5 w173) (leaf 130779 17 w34 w42)))
private theorem p32475_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32475 32768 :=
  cover inv provides shifted (by decide +kernel) b32475_15 32475 32768 (by decide +kernel)
private theorem p16091_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16091 16384 :=
  halves 16091 16384 (p16091_15 inv) (p32475_15 inv)
private theorem p7899_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7899 8192 :=
  halves 7899 8192 (p7899_14 inv) (p16091_14 inv)
private theorem p3803_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3803 4096 :=
  halves 3803 4096 (p3803_13 inv) (p7899_13 inv)
private theorem p1755_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1755 2048 :=
  halves 1755 2048 (p1755_12 inv) (p3803_12 inv)
private theorem p731_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 731 1024 :=
  halves 731 1024 (p731_11 inv) (p1755_11 inv)
private theorem p219_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 512 :=
  halves 219 512 (p219_10 inv) (p731_10 inv)
private def b475_17 : Row314RegisteredPathCover.Tree Slot := (leaf 475 17 w73 w40)
private theorem p475_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 131072 :=
  cover inv provides shifted (by decide +kernel) b475_17 475 131072 (by decide +kernel)
private def b66011_18 : Row314RegisteredPathCover.Tree Slot := (leaf 66011 18 w5 w187)
private theorem p66011_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66011 262144 :=
  cover inv provides shifted (by decide +kernel) b66011_18 66011 262144 (by decide +kernel)
private def b197083_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 197083 21 w85 w112) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1245659 23 w5 w267) (leaf 5439963 23 w84 w96)) (leaf 3342811 22 w5 w65)))
private theorem p197083_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197083 1048576 :=
  cover inv provides shifted (by decide +kernel) b197083_20 197083 1048576 (by decide +kernel)
private def b721371_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 721371 24 w5 w173) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9109979 27 w7 w71) (leaf 76218843 27 w84 w15)) (leaf 42664411 26 w138 w80)) (Row314RegisteredPathCover.Tree.branch (leaf 25887195 26 w7 w71) (leaf 59441627 26 w7 w258))))
private theorem p721371_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 721371 8388608 :=
  cover inv provides shifted (by decide +kernel) b721371_23 721371 8388608 (by decide +kernel)
private def b4915675_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4915675 25 w7 w137) (leaf 21692891 25 w7 w239)) (leaf 13304283 24 w7 w258))
private theorem p4915675_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4915675 8388608 :=
  cover inv provides shifted (by decide +kernel) b4915675_23 4915675 8388608 (by decide +kernel)
private theorem p721371_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 721371 4194304 :=
  halves 721371 4194304 (p721371_23 inv) (p4915675_23 inv)
private def b2818523_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2818523 22 w85 w112)
private theorem p2818523_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2818523 4194304 :=
  cover inv provides shifted (by decide +kernel) b2818523_22 2818523 4194304 (by decide +kernel)
private theorem p721371_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 721371 2097152 :=
  halves 721371 2097152 (p721371_22 inv) (p2818523_22 inv)
private def b1769947_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1769947 21 w5 w65)
private theorem p1769947_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1769947 2097152 :=
  cover inv provides shifted (by decide +kernel) b1769947_21 1769947 2097152 (by decide +kernel)
private theorem p721371_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 721371 1048576 :=
  halves 721371 1048576 (p721371_21 inv) (p1769947_21 inv)
private theorem p197083_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197083 524288 :=
  halves 197083 524288 (p197083_20 inv) (p721371_20 inv)
private def b459227_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 459227 20 w85 w112) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 983515 23 w84 w40) (leaf 5177819 23 w84 w80)) (Row314RegisteredPathCover.Tree.branch (leaf 3080667 23 w7 w137) (leaf 7274971 23 w7 w42))) (leaf 2032091 21 w73 w15)))
private theorem p459227_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 459227 524288 :=
  cover inv provides shifted (by decide +kernel) b459227_19 459227 524288 (by decide +kernel)
private theorem p197083_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197083 262144 :=
  halves 197083 262144 (p197083_19 inv) (p459227_19 inv)
private theorem p66011_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66011 131072 :=
  halves 66011 131072 (p66011_18 inv) (p197083_18 inv)
private theorem p475_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 65536 :=
  halves 475 65536 (p475_17 inv) (p66011_17 inv)
private def b33243_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 33243 17 w34 w166) (leaf 98779 17 w7 w11))
private theorem p33243_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33243 65536 :=
  cover inv provides shifted (by decide +kernel) b33243_16 33243 65536 (by decide +kernel)
private theorem p475_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 32768 :=
  halves 475 32768 (p475_16 inv) (p33243_16 inv)
private def b16859_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16859 18 w7 w151) (leaf 147931 18 w5 w181)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 82395 19 w5 w151) (leaf 344539 19 w5 w181)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 213467 20 w7 w140) (leaf 737755 20 w53 w231)) (Row314RegisteredPathCover.Tree.branch (leaf 475611 20 w5 w151) (leaf 999899 20 w5 w181)))))
private theorem p16859_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16859 65536 :=
  cover inv provides shifted (by decide +kernel) b16859_16 16859 65536 (by decide +kernel)
private def b49627_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 49627 18 w186 w112) (leaf 180699 18 w34 w38)) (leaf 115163 17 w34 w181))
private theorem p49627_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49627 65536 :=
  cover inv provides shifted (by decide +kernel) b49627_16 49627 65536 (by decide +kernel)
private theorem p16859_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16859 32768 :=
  halves 16859 32768 (p16859_16 inv) (p49627_16 inv)
private theorem p475_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 16384 :=
  halves 475 16384 (p475_15 inv) (p16859_15 inv)
private def b8667_14 : Row314RegisteredPathCover.Tree Slot := (leaf 8667 14 w34 w37)
private theorem p8667_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8667 16384 :=
  cover inv provides shifted (by decide +kernel) b8667_14 8667 16384 (by decide +kernel)
private theorem p475_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 8192 :=
  halves 475 8192 (p475_14 inv) (p8667_14 inv)
private def b4571_13 : Row314RegisteredPathCover.Tree Slot := (leaf 4571 13 w5 w38)
private theorem p4571_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4571 8192 :=
  cover inv provides shifted (by decide +kernel) b4571_13 4571 8192 (by decide +kernel)
private theorem p475_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 4096 :=
  halves 475 4096 (p475_13 inv) (p4571_13 inv)
private def b2523_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2523 18 w5 w38) (Row314RegisteredPathCover.Tree.branch (leaf 133595 19 w7 w11) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 395739 21 w138 w80) (leaf 1444315 21 w138 w54)) (Row314RegisteredPathCover.Tree.branch (leaf 920027 21 w84 w161) (Row314RegisteredPathCover.Tree.branch (leaf 1968603 22 w138 w80) (leaf 4065755 22 w5 w11))))))
private theorem p2523_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2523 131072 :=
  cover inv provides shifted (by decide +kernel) b2523_17 2523 131072 (by decide +kernel)
private def b68059_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 68059 18 w84 w161) (leaf 199131 18 w7 w11))
private theorem p68059_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 68059 131072 :=
  cover inv provides shifted (by decide +kernel) b68059_17 68059 131072 (by decide +kernel)
private theorem p2523_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2523 65536 :=
  halves 2523 65536 (p2523_17 inv) (p68059_17 inv)
private def b35291_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 35291 18 w138 w54) (leaf 166363 18 w138 w80)) (leaf 100827 17 w5 w38))
private theorem p35291_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35291 65536 :=
  cover inv provides shifted (by decide +kernel) b35291_16 35291 65536 (by decide +kernel)
private theorem p2523_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2523 32768 :=
  halves 2523 32768 (p2523_16 inv) (p35291_16 inv)
private def b18907_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18907 17 w152 w11) (leaf 84443 17 w152 w56)) (leaf 51675 16 w5 w38))
private theorem p18907_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18907 32768 :=
  cover inv provides shifted (by decide +kernel) b18907_15 18907 32768 (by decide +kernel)
private theorem p2523_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2523 16384 :=
  halves 2523 16384 (p2523_15 inv) (p18907_15 inv)
private def b10715_15 : Row314RegisteredPathCover.Tree Slot := (leaf 10715 15 w5 w38)
private theorem p10715_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10715 32768 :=
  cover inv provides shifted (by decide +kernel) b10715_15 10715 32768 (by decide +kernel)
private def b27099_16 : Row314RegisteredPathCover.Tree Slot := (leaf 27099 16 w84 w40)
private theorem p27099_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27099 65536 :=
  cover inv provides shifted (by decide +kernel) b27099_16 27099 65536 (by decide +kernel)
private def b59867_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 59867 20 w53 w54) (Row314RegisteredPathCover.Tree.branch (leaf 584155 21 w152 w23) (leaf 1632731 21 w7 w23))) (leaf 322011 19 w152 w48))
private theorem p59867_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59867 262144 :=
  cover inv provides shifted (by decide +kernel) b59867_18 59867 262144 (by decide +kernel)
private def b190939_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 190939 21 w7 w230) (leaf 1239515 21 w5 w181)) (leaf 715227 20 w5 w196)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 453083 21 w5 w196) (leaf 1501659 21 w5 w140)) (Row314RegisteredPathCover.Tree.branch (leaf 977371 21 w152 w40) (leaf 2025947 21 w152 w48))))
private theorem p190939_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 190939 262144 :=
  cover inv provides shifted (by decide +kernel) b190939_18 190939 262144 (by decide +kernel)
private theorem p59867_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59867 131072 :=
  halves 59867 131072 (p59867_18 inv) (p190939_18 inv)
private def b125403_17 : Row314RegisteredPathCover.Tree Slot := (leaf 125403 17 w7 w32)
private theorem p125403_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125403 131072 :=
  cover inv provides shifted (by decide +kernel) b125403_17 125403 131072 (by decide +kernel)
private theorem p59867_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59867 65536 :=
  halves 59867 65536 (p59867_17 inv) (p125403_17 inv)
private theorem p27099_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27099 32768 :=
  halves 27099 32768 (p27099_16 inv) (p59867_16 inv)
private theorem p10715_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10715 16384 :=
  halves 10715 16384 (p10715_15 inv) (p27099_15 inv)
private theorem p2523_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2523 8192 :=
  halves 2523 8192 (p2523_14 inv) (p10715_14 inv)
private def b6619_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6619 16 w7 w110) (leaf 39387 16 w14 w40)) (leaf 23003 15 w7 w137)) (leaf 14811 14 w5 w38))
private theorem p6619_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6619 8192 :=
  cover inv provides shifted (by decide +kernel) b6619_13 6619 8192 (by decide +kernel)
private theorem p2523_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2523 4096 :=
  halves 2523 4096 (p2523_13 inv) (p6619_13 inv)
private theorem p475_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 2048 :=
  halves 475 2048 (p475_12 inv) (p2523_12 inv)
private def b1499_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1499 11 w7 w67)
private theorem p1499_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1499 2048 :=
  cover inv provides shifted (by decide +kernel) b1499_11 1499 2048 (by decide +kernel)
private theorem p475_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 1024 :=
  halves 475 1024 (p475_11 inv) (p1499_11 inv)
private def b987_10 : Row314RegisteredPathCover.Tree Slot := (leaf 987 10 w34 w32)
private theorem p987_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 987 1024 :=
  cover inv provides shifted (by decide +kernel) b987_10 987 1024 (by decide +kernel)
private theorem p475_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 475 512 :=
  halves 475 512 (p475_10 inv) (p987_10 inv)
private theorem p219_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 219 256 :=
  halves 219 256 (p219_9 inv) (p475_9 inv)
private theorem p91_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 91 128 :=
  halves 91 128 (p91_8 inv) (p219_8 inv)
private theorem p27_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27 64 :=
  halves 27 64 (p27_7 inv) (p91_7 inv)
private def b59_7 : Row314RegisteredPathCover.Tree Slot := (leaf 59 7 w7 w11)
private theorem p59_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59 128 :=
  cover inv provides shifted (by decide +kernel) b59_7 59 128 (by decide +kernel)
private def b123_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 123 9 w5 w37) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 379 11 w5 w31) (leaf 1403 11 w5 w65)) (Row314RegisteredPathCover.Tree.branch (leaf 891 11 w7 w6) (Row314RegisteredPathCover.Tree.branch (leaf 1915 12 w5 w65) (leaf 3963 12 w5 w42)))))
private theorem p123_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 123 256 :=
  cover inv provides shifted (by decide +kernel) b123_8 123 256 (by decide +kernel)
private def b251_13 : Row314RegisteredPathCover.Tree Slot := (leaf 251 13 w94 w95)
private theorem p251_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 251 8192 :=
  cover inv provides shifted (by decide +kernel) b251_13 251 8192 (by decide +kernel)
private def b4347_14 : Row314RegisteredPathCover.Tree Slot := (leaf 4347 14 w5 w27)
private theorem p4347_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4347 16384 :=
  cover inv provides shifted (by decide +kernel) b4347_14 4347 16384 (by decide +kernel)
private def b12539_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12539 18 w152 w123) (leaf 143611 18 w5 w185)) (leaf 78075 17 w34 w176)) (leaf 45307 16 w5 w107))
private theorem p12539_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12539 32768 :=
  cover inv provides shifted (by decide +kernel) b12539_15 12539 32768 (by decide +kernel)
private def b28923_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 28923 22 w177 w19) (leaf 2126075 22 w5 w242)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1077499 23 w5 w242) (Row314RegisteredPathCover.Tree.branch (leaf 5271803 24 w111 w75) (leaf 13660411 24 w34 w257))) (leaf 3174651 22 w73 w19)))
private theorem p28923_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28923 1048576 :=
  cover inv provides shifted (by decide +kernel) b28923_20 28923 1048576 (by decide +kernel)
private def b553211_24 : Row314RegisteredPathCover.Tree Slot := (leaf 553211 24 w84 w75)
private theorem p553211_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 553211 16777216 :=
  cover inv provides shifted (by decide +kernel) b553211_24 553211 16777216 (by decide +kernel)
private def b8941819_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8941819 29 w111 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 277377275 32 w223 w95) (leaf 2424860923 32 w94 w272)) (leaf 1351119099 31 w364 w95)) (leaf 814248187 30 w5 w233)))
private theorem p8941819_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941819 268435456 :=
  cover inv provides shifted (by decide +kernel) b8941819_28 8941819 268435456 (by decide +kernel)
private def b143159547_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 143159547 30 w342 w19) (leaf 680030459 30 w342 w272))
private theorem p143159547_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 143159547 536870912 :=
  cover inv provides shifted (by decide +kernel) b143159547_29 143159547 536870912 (by decide +kernel)
private def b411595003_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 411595003 31 w69 w239) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1485336827 33 w85 w95) (Row314RegisteredPathCover.Tree.branch (leaf 5780304123 34 w69 w387) (Row314RegisteredPathCover.Tree.branch (leaf 14370238715 35 w53 w95) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31550107899 37 w94 w95) (leaf 100269584635 37 w69 w396)) (leaf 65909846267 36 w69 w117))))) (leaf 3632820475 32 w69 w160)))
private theorem p411595003_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 411595003 1073741824 :=
  cover inv provides shifted (by decide +kernel) b411595003_30 411595003 1073741824 (by decide +kernel)
private def b948465915_30 : Row314RegisteredPathCover.Tree Slot := (leaf 948465915 30 w111 w75)
private theorem p948465915_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 948465915 1073741824 :=
  cover inv provides shifted (by decide +kernel) b948465915_30 948465915 1073741824 (by decide +kernel)
private theorem p411595003_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 411595003 536870912 :=
  halves 411595003 536870912 (p411595003_30 inv) (p948465915_30 inv)
private theorem p143159547_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 143159547 268435456 :=
  halves 143159547 268435456 (p143159547_29 inv) (p411595003_29 inv)
private theorem p8941819_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941819 134217728 :=
  halves 8941819 134217728 (p8941819_28 inv) (p143159547_28 inv)
private def b76050683_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 76050683 31 w62 w95) (leaf 1149792507 31 w69 w272)) (leaf 612921595 30 w129 w239)) (leaf 344486139 29 w343 w95)) (leaf 210268411 28 w111 w75))
private theorem p76050683_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 76050683 134217728 :=
  cover inv provides shifted (by decide +kernel) b76050683_27 76050683 134217728 (by decide +kernel)
private theorem p8941819_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941819 67108864 :=
  halves 8941819 67108864 (p8941819_27 inv) (p76050683_27 inv)
private def b42496251_26 : Row314RegisteredPathCover.Tree Slot := (leaf 42496251 26 w208 w159)
private theorem p42496251_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42496251 67108864 :=
  cover inv provides shifted (by decide +kernel) b42496251_26 42496251 67108864 (by decide +kernel)
private theorem p8941819_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941819 33554432 :=
  halves 8941819 33554432 (p8941819_26 inv) (p42496251_26 inv)
private def b25719035_25 : Row314RegisteredPathCover.Tree Slot := (leaf 25719035 25 w138 w272)
private theorem p25719035_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25719035 33554432 :=
  cover inv provides shifted (by decide +kernel) b25719035_25 25719035 33554432 (by decide +kernel)
private theorem p8941819_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941819 16777216 :=
  halves 8941819 16777216 (p8941819_25 inv) (p25719035_25 inv)
private theorem p553211_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 553211 8388608 :=
  halves 553211 8388608 (p553211_24 inv) (p8941819_24 inv)
private def b4747515_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4747515 24 w208 w159) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13136123 28 w274 w159) (Row314RegisteredPathCover.Tree.branch (leaf 147353851 29 w69 w293) (Row314RegisteredPathCover.Tree.branch (leaf 415789307 30 w79 w19) (leaf 952660219 30 w138 w272)))) (leaf 80244987 27 w208 w54)) (leaf 46690555 26 w84 w75)) (leaf 29913339 25 w111 w179)))
private theorem p4747515_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4747515 8388608 :=
  cover inv provides shifted (by decide +kernel) b4747515_23 4747515 8388608 (by decide +kernel)
private theorem p553211_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 553211 4194304 :=
  halves 553211 4194304 (p553211_23 inv) (p4747515_23 inv)
private def b2650363_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2650363 22 w94 w257)
private theorem p2650363_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2650363 4194304 :=
  cover inv provides shifted (by decide +kernel) b2650363_22 2650363 4194304 (by decide +kernel)
private theorem p553211_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 553211 2097152 :=
  halves 553211 2097152 (p553211_22 inv) (p2650363_22 inv)
private def b1601787_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1601787 21 w5 w242)
private theorem p1601787_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1601787 2097152 :=
  cover inv provides shifted (by decide +kernel) b1601787_21 1601787 2097152 (by decide +kernel)
private theorem p553211_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 553211 1048576 :=
  halves 553211 1048576 (p553211_21 inv) (p1601787_21 inv)
private theorem p28923_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28923 524288 :=
  halves 28923 524288 (p28923_20 inv) (p553211_20 inv)
private def b291067_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 291067 21 w53 w54) (leaf 1339643 21 w111 w19))
private theorem p291067_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 291067 1048576 :=
  cover inv provides shifted (by decide +kernel) b291067_20 291067 1048576 (by decide +kernel)
private def b815355_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 815355 25 w111 w239) (leaf 17592571 25 w138 w257))
private theorem p815355_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 815355 16777216 :=
  cover inv provides shifted (by decide +kernel) b815355_24 815355 16777216 (by decide +kernel)
private def b9203963_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 9203963 26 w5 w176) (leaf 42758395 26 w111 w239))
private theorem p9203963_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9203963 33554432 :=
  cover inv provides shifted (by decide +kernel) b9203963_25 9203963 33554432 (by decide +kernel)
private def b25981179_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 25981179 29 w5 w330) (leaf 294416635 29 w94 w112)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 160198907 30 w5 w330) (leaf 697069819 30 w73 w32)) (leaf 428634363 29 w274 w159))) (leaf 93090043 27 w111 w239)) (leaf 59535611 26 w138 w257))
private theorem p25981179_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25981179 33554432 :=
  cover inv provides shifted (by decide +kernel) b25981179_25 25981179 33554432 (by decide +kernel)
private theorem p9203963_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9203963 16777216 :=
  halves 9203963 16777216 (p9203963_25 inv) (p25981179_25 inv)
private theorem p815355_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 815355 8388608 :=
  halves 815355 8388608 (p815355_24 inv) (p9203963_24 inv)
private def b5009659_23 : Row314RegisteredPathCover.Tree Slot := (leaf 5009659 23 w129 w54)
private theorem p5009659_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5009659 8388608 :=
  cover inv provides shifted (by decide +kernel) b5009659_23 5009659 8388608 (by decide +kernel)
private theorem p815355_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 815355 4194304 :=
  halves 815355 4194304 (p815355_23 inv) (p5009659_23 inv)
private def b2912507_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2912507 22 w111 w19)
private theorem p2912507_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2912507 4194304 :=
  cover inv provides shifted (by decide +kernel) b2912507_22 2912507 4194304 (by decide +kernel)
private theorem p815355_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 815355 2097152 :=
  halves 815355 2097152 (p815355_22 inv) (p2912507_22 inv)
private def b1863931_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1863931 21 w111 w75)
private theorem p1863931_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1863931 2097152 :=
  cover inv provides shifted (by decide +kernel) b1863931_21 1863931 2097152 (by decide +kernel)
private theorem p815355_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 815355 1048576 :=
  halves 815355 1048576 (p815355_21 inv) (p1863931_21 inv)
private theorem p291067_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 291067 524288 :=
  halves 291067 524288 (p291067_20 inv) (p815355_20 inv)
private theorem p28923_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28923 262144 :=
  halves 28923 262144 (p28923_19 inv) (p291067_19 inv)
private def b159995_18 : Row314RegisteredPathCover.Tree Slot := (leaf 159995 18 w111 w123)
private theorem p159995_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 159995 262144 :=
  cover inv provides shifted (by decide +kernel) b159995_18 159995 262144 (by decide +kernel)
private theorem p28923_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28923 131072 :=
  halves 28923 131072 (p28923_18 inv) (p159995_18 inv)
private def b94459_17 : Row314RegisteredPathCover.Tree Slot := (leaf 94459 17 w5 w178)
private theorem p94459_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 94459 131072 :=
  cover inv provides shifted (by decide +kernel) b94459_17 94459 131072 (by decide +kernel)
private theorem p28923_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28923 65536 :=
  halves 28923 65536 (p28923_17 inv) (p94459_17 inv)
private def b61691_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 61691 17 w111 w159) (Row314RegisteredPathCover.Tree.branch (leaf 127227 18 w5 w178) (leaf 258299 18 w5 w143)))
private theorem p61691_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61691 65536 :=
  cover inv provides shifted (by decide +kernel) b61691_16 61691 65536 (by decide +kernel)
private theorem p28923_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28923 32768 :=
  halves 28923 32768 (p28923_16 inv) (p61691_16 inv)
private theorem p12539_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12539 16384 :=
  halves 12539 16384 (p12539_15 inv) (p28923_15 inv)
private theorem p4347_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4347 8192 :=
  halves 4347 8192 (p4347_14 inv) (p12539_14 inv)
private theorem p251_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 251 4096 :=
  halves 251 4096 (p251_13 inv) (p4347_13 inv)
private def b2299_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2299 14 w69 w32) (leaf 10491 14 w36 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6395 16 w14 w19) (Row314RegisteredPathCover.Tree.branch (leaf 39163 17 w5 w167) (leaf 104699 17 w5 w27))) (leaf 22779 15 w36 w19)) (leaf 14587 14 w84 w19)))
private theorem p2299_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2299 4096 :=
  cover inv provides shifted (by decide +kernel) b2299_12 2299 4096 (by decide +kernel)
private theorem p251_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 251 2048 :=
  halves 251 2048 (p251_12 inv) (p2299_12 inv)
private def b1275_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1275 13 w5 w21) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5371 15 w34 w40) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 21755 18 w5 w23) (Row314RegisteredPathCover.Tree.branch (leaf 152827 19 w130 w40) (leaf 414971 19 w53 w39))) (leaf 87291 17 w94 w95)) (leaf 54523 16 w34 w75))) (leaf 13563 14 w53 w123)))
private theorem p1275_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1275 4096 :=
  cover inv provides shifted (by decide +kernel) b1275_12 1275 4096 (by decide +kernel)
private def b3323_15 : Row314RegisteredPathCover.Tree Slot := (leaf 3323 15 w5 w21)
private theorem p3323_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3323 32768 :=
  cover inv provides shifted (by decide +kernel) b3323_15 3323 32768 (by decide +kernel)
private def b19707_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19707 23 w5 w143) (leaf 4214011 23 w5 w176)) (leaf 2116859 22 w53 w179)) (leaf 1068283 21 w14 w75)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 543995 23 w5 w27) (leaf 4738299 23 w152 w159)) (leaf 2641147 22 w53 w40)) (leaf 1592571 21 w53 w179)))
private theorem p19707_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19707 524288 :=
  cover inv provides shifted (by decide +kernel) b19707_19 19707 524288 (by decide +kernel)
private def b281851_19 : Row314RegisteredPathCover.Tree Slot := (leaf 281851 19 w34 w75)
private theorem p281851_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 281851 524288 :=
  cover inv provides shifted (by decide +kernel) b281851_19 281851 524288 (by decide +kernel)
private theorem p19707_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19707 262144 :=
  halves 19707 262144 (p19707_19 inv) (p281851_19 inv)
private def b150779_20 : Row314RegisteredPathCover.Tree Slot := (leaf 150779 20 w34 w75)
private theorem p150779_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 150779 1048576 :=
  cover inv provides shifted (by decide +kernel) b150779_20 150779 1048576 (by decide +kernel)
private def b675067_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 675067 23 w266 w54) (Row314RegisteredPathCover.Tree.branch (leaf 4869371 24 w62 w54) (leaf 13257979 24 w288 w159)))
private theorem p675067_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 675067 4194304 :=
  cover inv provides shifted (by decide +kernel) b675067_22 675067 4194304 (by decide +kernel)
private def b2772219_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2772219 25 w34 w15) (leaf 19549435 25 w34 w179))
private theorem p2772219_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2772219 16777216 :=
  cover inv provides shifted (by decide +kernel) b2772219_24 2772219 16777216 (by decide +kernel)
private def b11160827_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 11160827 27 w34 w179) (leaf 78269691 27 w34 w15))
private theorem p11160827_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11160827 67108864 :=
  cover inv provides shifted (by decide +kernel) b11160827_26 11160827 67108864 (by decide +kernel)
private def b44715259_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 44715259 28 w73 w179) (leaf 178932987 28 w73 w32))
private theorem p44715259_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44715259 134217728 :=
  cover inv provides shifted (by decide +kernel) b44715259_27 44715259 134217728 (by decide +kernel)
private def b111824123_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 111824123 30 w111 w159) (leaf 648695035 30 w73 w32))
private theorem p111824123_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 111824123 536870912 :=
  cover inv provides shifted (by decide +kernel) b111824123_29 111824123 536870912 (by decide +kernel)
private def b380259579_29 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 380259579 32 w111 w159) (leaf 2527743227 32 w73 w32)) (Row314RegisteredPathCover.Tree.branch (leaf 1454001403 32 w288 w350) (Row314RegisteredPathCover.Tree.branch (leaf 3601485051 33 w5 w196) (leaf 7896452347 33 w111 w159)))) (Row314RegisteredPathCover.Tree.branch (leaf 917130491 31 w73 w32) (leaf 1990872315 31 w111 w159)))
private theorem p380259579_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 380259579 536870912 :=
  cover inv provides shifted (by decide +kernel) b380259579_29 380259579 536870912 (by decide +kernel)
private theorem p111824123_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 111824123 268435456 :=
  halves 111824123 268435456 (p111824123_29 inv) (p380259579_29 inv)
private def b246041851_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 246041851 29 w73 w32) (leaf 514477307 29 w73 w179))
private theorem p246041851_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 246041851 268435456 :=
  cover inv provides shifted (by decide +kernel) b246041851_28 246041851 268435456 (by decide +kernel)
private theorem p111824123_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 111824123 134217728 :=
  halves 111824123 134217728 (p111824123_28 inv) (p246041851_28 inv)
private theorem p44715259_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44715259 67108864 :=
  halves 44715259 67108864 (p44715259_27 inv) (p111824123_27 inv)
private theorem p11160827_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11160827 33554432 :=
  halves 11160827 33554432 (p11160827_26 inv) (p44715259_26 inv)
private def b27938043_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 27938043 26 w34 w179) (leaf 61492475 26 w34 w15))
private theorem p27938043_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27938043 33554432 :=
  cover inv provides shifted (by decide +kernel) b27938043_25 27938043 33554432 (by decide +kernel)
private theorem p11160827_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11160827 16777216 :=
  halves 11160827 16777216 (p11160827_25 inv) (p27938043_25 inv)
private theorem p2772219_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2772219 8388608 :=
  halves 2772219 8388608 (p2772219_24 inv) (p11160827_24 inv)
private def b6966523_23 : Row314RegisteredPathCover.Tree Slot := (leaf 6966523 23 w62 w54)
private theorem p6966523_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6966523 8388608 :=
  cover inv provides shifted (by decide +kernel) b6966523_23 6966523 8388608 (by decide +kernel)
private theorem p2772219_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2772219 4194304 :=
  halves 2772219 4194304 (p2772219_23 inv) (p6966523_23 inv)
private theorem p675067_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 675067 2097152 :=
  halves 675067 2097152 (p675067_22 inv) (p2772219_22 inv)
private def b1723643_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1723643 25 w34 w19) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18500859 27 w53 w80) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 85609723 29 w34 w228) (leaf 354045179 29 w34 w71)) (Row314RegisteredPathCover.Tree.branch (leaf 219827451 29 w111 w75) (leaf 488262907 29 w169 w75)))) (leaf 52055291 26 w111 w80))) (leaf 10112251 24 w53 w179))
private theorem p1723643_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1723643 8388608 :=
  cover inv provides shifted (by decide +kernel) b1723643_23 1723643 8388608 (by decide +kernel)
private def b5917947_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5917947 26 w266 w54) (leaf 39472379 26 w53 w179))
private theorem p5917947_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5917947 33554432 :=
  cover inv provides shifted (by decide +kernel) b5917947_25 5917947 33554432 (by decide +kernel)
private def b22695163_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 22695163 27 w34 w37) (leaf 89804027 27 w266 w54))
private theorem p22695163_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22695163 67108864 :=
  cover inv provides shifted (by decide +kernel) b22695163_26 22695163 67108864 (by decide +kernel)
private def b56249595_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 56249595 27 w53 w179) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 123358459 29 w339 w231) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 391793915 31 w34 w59) (leaf 1465535739 31 w34 w78)) (Row314RegisteredPathCover.Tree.branch (leaf 928664827 31 w84 w40) (leaf 2002406651 31 w53 w40)))) (leaf 257576187 28 w73 w75)))
private theorem p56249595_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 56249595 67108864 :=
  cover inv provides shifted (by decide +kernel) b56249595_26 56249595 67108864 (by decide +kernel)
private theorem p22695163_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22695163 33554432 :=
  halves 22695163 33554432 (p22695163_26 inv) (p56249595_26 inv)
private theorem p5917947_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5917947 16777216 :=
  halves 5917947 16777216 (p5917947_25 inv) (p22695163_25 inv)
private def b14306555_24 : Row314RegisteredPathCover.Tree Slot := (leaf 14306555 24 w34 w19)
private theorem p14306555_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14306555 16777216 :=
  cover inv provides shifted (by decide +kernel) b14306555_24 14306555 16777216 (by decide +kernel)
private theorem p5917947_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5917947 8388608 :=
  halves 5917947 8388608 (p5917947_24 inv) (p14306555_24 inv)
private theorem p1723643_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1723643 4194304 :=
  halves 1723643 4194304 (p1723643_23 inv) (p5917947_23 inv)
private def b3820795_22 : Row314RegisteredPathCover.Tree Slot := (leaf 3820795 22 w34 w15)
private theorem p3820795_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3820795 4194304 :=
  cover inv provides shifted (by decide +kernel) b3820795_22 3820795 4194304 (by decide +kernel)
private theorem p1723643_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1723643 2097152 :=
  halves 1723643 2097152 (p1723643_22 inv) (p3820795_22 inv)
private theorem p675067_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 675067 1048576 :=
  halves 675067 1048576 (p675067_21 inv) (p1723643_21 inv)
private theorem p150779_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 150779 524288 :=
  halves 150779 524288 (p150779_20 inv) (p675067_20 inv)
private def b412923_21 : Row314RegisteredPathCover.Tree Slot := (leaf 412923 21 w34 w75)
private theorem p412923_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 412923 2097152 :=
  cover inv provides shifted (by decide +kernel) b412923_21 412923 2097152 (by decide +kernel)
private def b1461499_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1461499 27 w53 w54) (leaf 68570363 27 w53 w310)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 35015931 28 w5 w168) (leaf 169233659 28 w53 w310)) (leaf 102124795 27 w5 w245))) (leaf 18238715 25 w111 w54)) (leaf 9850107 24 w53 w80))
private theorem p1461499_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1461499 8388608 :=
  cover inv provides shifted (by decide +kernel) b1461499_23 1461499 8388608 (by decide +kernel)
private def b5655803_24 : Row314RegisteredPathCover.Tree Slot := (leaf 5655803 24 w111 w80)
private theorem p5655803_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5655803 16777216 :=
  cover inv provides shifted (by decide +kernel) b5655803_24 5655803 16777216 (by decide +kernel)
private def b14044411_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14044411 27 w5 w207) (leaf 81153275 27 w5 w176)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 47598843 28 w5 w316) (leaf 181816571 28 w5 w21)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 114707707 29 w62 w319) (leaf 383143163 29 w62 w54)) (leaf 248925435 28 w111 w334)))) (leaf 30821627 25 w53 w80))
private theorem p14044411_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14044411 16777216 :=
  cover inv provides shifted (by decide +kernel) b14044411_24 14044411 16777216 (by decide +kernel)
private theorem p5655803_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5655803 8388608 :=
  halves 5655803 8388608 (p5655803_24 inv) (p14044411_24 inv)
private theorem p1461499_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1461499 4194304 :=
  halves 1461499 4194304 (p1461499_23 inv) (p5655803_23 inv)
private def b3558651_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3558651 23 w186 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7752955 25 w34 w19) (leaf 24530171 25 w34 w245)) (Row314RegisteredPathCover.Tree.branch (leaf 16141563 25 w152 w80) (Row314RegisteredPathCover.Tree.branch (leaf 32918779 26 w34 w80) (leaf 66473211 26 w34 w19)))))
private theorem p3558651_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3558651 4194304 :=
  cover inv provides shifted (by decide +kernel) b3558651_22 3558651 4194304 (by decide +kernel)
private theorem p1461499_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1461499 2097152 :=
  halves 1461499 2097152 (p1461499_22 inv) (p3558651_22 inv)
private theorem p412923_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 412923 1048576 :=
  halves 412923 1048576 (p412923_21 inv) (p1461499_21 inv)
private def b937211_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 937211 23 w34 w75) (leaf 5131515 23 w5 w123)) (leaf 3034363 22 w111 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1985787 23 w53 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6180091 25 w5 w123) (leaf 22957307 25 w5 w168)) (leaf 14568699 24 w53 w19))) (leaf 4082939 22 w5 w140)))
private theorem p937211_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 937211 1048576 :=
  cover inv provides shifted (by decide +kernel) b937211_20 937211 1048576 (by decide +kernel)
private theorem p412923_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 412923 524288 :=
  halves 412923 524288 (p412923_20 inv) (p937211_20 inv)
private theorem p150779_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 150779 262144 :=
  halves 150779 262144 (p150779_19 inv) (p412923_19 inv)
private theorem p19707_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19707 131072 :=
  halves 19707 131072 (p19707_18 inv) (p150779_18 inv)
private def b85243_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 85243 21 w53 w15) (Row314RegisteredPathCover.Tree.branch (leaf 1133819 22 w94 w83) (leaf 3230971 22 w200 w54)))
private theorem p85243_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 85243 1048576 :=
  cover inv provides shifted (by decide +kernel) b85243_20 85243 1048576 (by decide +kernel)
private def b609531_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 609531 23 w53 w54) (leaf 4803835 23 w53 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 2706683 23 w152 w159) (leaf 6900987 23 w14 w54))) (Row314RegisteredPathCover.Tree.branch (leaf 1658107 22 w53 w54) (leaf 3755259 22 w53 w15)))
private theorem p609531_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 609531 1048576 :=
  cover inv provides shifted (by decide +kernel) b609531_20 609531 1048576 (by decide +kernel)
private theorem p85243_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 85243 524288 :=
  halves 85243 524288 (p85243_20 inv) (p609531_20 inv)
private def b347387_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 347387 23 w34 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4541691 26 w53 w123) (leaf 38096123 26 w5 w37)) (leaf 21318907 25 w34 w160)) (leaf 12930299 24 w14 w75)))
private theorem p347387_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 347387 4194304 :=
  cover inv provides shifted (by decide +kernel) b347387_22 347387 4194304 (by decide +kernel)
private def b2444539_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2444539 23 w53 w123) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6638843 25 w53 w23) (leaf 23416059 25 w274 w54)) (leaf 15027451 24 w53 w41)))
private theorem p2444539_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2444539 4194304 :=
  cover inv provides shifted (by decide +kernel) b2444539_22 2444539 4194304 (by decide +kernel)
private theorem p347387_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 347387 2097152 :=
  halves 347387 2097152 (p347387_22 inv) (p2444539_22 inv)
private def b1395963_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1395963 22 w53 w123) (leaf 3493115 22 w53 w219))
private theorem p1395963_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1395963 2097152 :=
  cover inv provides shifted (by decide +kernel) b1395963_21 1395963 2097152 (by decide +kernel)
private theorem p347387_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 347387 1048576 :=
  halves 347387 1048576 (p347387_21 inv) (p1395963_21 inv)
private def b871675_20 : Row314RegisteredPathCover.Tree Slot := (leaf 871675 20 w53 w15)
private theorem p871675_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 871675 1048576 :=
  cover inv provides shifted (by decide +kernel) b871675_20 871675 1048576 (by decide +kernel)
private theorem p347387_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 347387 524288 :=
  halves 347387 524288 (p347387_20 inv) (p871675_20 inv)
private theorem p85243_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 85243 262144 :=
  halves 85243 262144 (p85243_19 inv) (p347387_19 inv)
private def b216315_18 : Row314RegisteredPathCover.Tree Slot := (leaf 216315 18 w34 w96)
private theorem p216315_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 216315 262144 :=
  cover inv provides shifted (by decide +kernel) b216315_18 216315 262144 (by decide +kernel)
private theorem p85243_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 85243 131072 :=
  halves 85243 131072 (p85243_18 inv) (p216315_18 inv)
private theorem p19707_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19707 65536 :=
  halves 19707 65536 (p19707_17 inv) (p85243_17 inv)
private def b52475_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 52475 23 w53 w11) (leaf 4246779 23 w53 w228)) (Row314RegisteredPathCover.Tree.branch (leaf 2149627 23 w53 w270) (leaf 6343931 23 w5 w123))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1101051 23 w53 w23) (Row314RegisteredPathCover.Tree.branch (leaf 5295355 24 w53 w167) (leaf 13683963 24 w289 w75))) (leaf 3198203 22 w53 w11)))
private theorem p52475_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52475 1048576 :=
  cover inv provides shifted (by decide +kernel) b52475_20 52475 1048576 (by decide +kernel)
private def b576763_20 : Row314RegisteredPathCover.Tree Slot := (leaf 576763 20 w53 w19)
private theorem p576763_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 576763 1048576 :=
  cover inv provides shifted (by decide +kernel) b576763_20 576763 1048576 (by decide +kernel)
private theorem p52475_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52475 524288 :=
  halves 52475 524288 (p52475_20 inv) (p576763_20 inv)
private def b314619_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 314619 21 w152 w40) (Row314RegisteredPathCover.Tree.branch (leaf 1363195 22 w53 w19) (Row314RegisteredPathCover.Tree.branch (leaf 3460347 23 w84 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7654651 25 w274 w159) (leaf 24431867 25 w5 w292)) (leaf 16043259 24 w177 w15)))))
private theorem p314619_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 314619 1048576 :=
  cover inv provides shifted (by decide +kernel) b314619_20 314619 1048576 (by decide +kernel)
private def b838907_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 838907 23 w53 w67) (leaf 5033211 23 w5 w182)) (Row314RegisteredPathCover.Tree.branch (leaf 2936059 23 w111 w159) (leaf 7130363 23 w274 w159))) (leaf 1887483 21 w53 w19))
private theorem p838907_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 838907 1048576 :=
  cover inv provides shifted (by decide +kernel) b838907_20 838907 1048576 (by decide +kernel)
private theorem p314619_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 314619 524288 :=
  halves 314619 524288 (p314619_20 inv) (p838907_20 inv)
private theorem p52475_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52475 262144 :=
  halves 52475 262144 (p52475_19 inv) (p314619_19 inv)
private def b183547_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 183547 19 w53 w19) (leaf 445691 19 w53 w217))
private theorem p183547_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 183547 262144 :=
  cover inv provides shifted (by decide +kernel) b183547_18 183547 262144 (by decide +kernel)
private theorem p52475_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52475 131072 :=
  halves 52475 131072 (p52475_18 inv) (p183547_18 inv)
private def b118011_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 118011 18 w53 w179) (Row314RegisteredPathCover.Tree.branch (leaf 249083 19 w73 w15) (Row314RegisteredPathCover.Tree.branch (leaf 511227 20 w5 w217) (leaf 1035515 20 w169 w15))))
private theorem p118011_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 118011 131072 :=
  cover inv provides shifted (by decide +kernel) b118011_17 118011 131072 (by decide +kernel)
private theorem p52475_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52475 65536 :=
  halves 52475 65536 (p52475_17 inv) (p118011_17 inv)
private theorem p19707_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19707 32768 :=
  halves 19707 32768 (p19707_16 inv) (p52475_16 inv)
private theorem p3323_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3323 16384 :=
  halves 3323 16384 (p3323_15 inv) (p19707_15 inv)
private def b11515_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11515 20 w169 w15) (Row314RegisteredPathCover.Tree.branch (leaf 535803 21 w34 w19) (leaf 1584379 21 w34 w123))) (Row314RegisteredPathCover.Tree.branch (leaf 273659 20 w34 w123) (leaf 797947 20 w34 w19))) (Row314RegisteredPathCover.Tree.branch (leaf 142587 19 w34 w19) (leaf 404731 19 w34 w123))) (leaf 77051 17 w5 w21))
private theorem p11515_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11515 65536 :=
  cover inv provides shifted (by decide +kernel) b11515_16 11515 65536 (by decide +kernel)
private def b44283_18 : Row314RegisteredPathCover.Tree Slot := (leaf 44283 18 w5 w21)
private theorem p44283_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44283 262144 :=
  cover inv provides shifted (by decide +kernel) b44283_18 44283 262144 (by decide +kernel)
private def b175355_26 : Row314RegisteredPathCover.Tree Slot := (leaf 175355 26 w79 w15)
private theorem p175355_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 67108864 :=
  cover inv provides shifted (by decide +kernel) b175355_26 175355 67108864 (by decide +kernel)
private def b33729787_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 33729787 31 w169 w350) (Row314RegisteredPathCover.Tree.branch (leaf 1107471611 32 w79 w241) (leaf 3254955259 32 w266 w241)))
private theorem p33729787_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33729787 1073741824 :=
  cover inv provides shifted (by decide +kernel) b33729787_30 33729787 1073741824 (by decide +kernel)
private def b570600699_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 570600699 31 w79 w241) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1644342523 34 w208 w159) (leaf 10234277115 34 w169 w350)) (Row314RegisteredPathCover.Tree.branch (leaf 5939309819 34 w5 w388) (leaf 14529244411 34 w223 w324))) (Row314RegisteredPathCover.Tree.branch (leaf 3791826171 33 w79 w310) (leaf 8086793467 33 w169 w350))))
private theorem p570600699_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 570600699 1073741824 :=
  cover inv provides shifted (by decide +kernel) b570600699_30 570600699 1073741824 (by decide +kernel)
private theorem p33729787_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33729787 536870912 :=
  halves 33729787 536870912 (p33729787_30 inv) (p570600699_30 inv)
private def b302165243_29 : Row314RegisteredPathCover.Tree Slot := (leaf 302165243 29 w342 w241)
private theorem p302165243_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 302165243 536870912 :=
  cover inv provides shifted (by decide +kernel) b302165243_29 302165243 536870912 (by decide +kernel)
private theorem p33729787_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33729787 268435456 :=
  halves 33729787 268435456 (p33729787_29 inv) (p302165243_29 inv)
private def b167947515_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 167947515 30 w79 w350) (Row314RegisteredPathCover.Tree.branch (leaf 704818427 31 w130 w241) (leaf 1778560251 31 w342 w241))) (Row314RegisteredPathCover.Tree.branch (leaf 436382971 30 w94 w112) (leaf 973253883 30 w94 w83)))
private theorem p167947515_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167947515 268435456 :=
  cover inv provides shifted (by decide +kernel) b167947515_28 167947515 268435456 (by decide +kernel)
private theorem p33729787_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33729787 134217728 :=
  halves 33729787 134217728 (p33729787_28 inv) (p167947515_28 inv)
private def b100838651_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 100838651 31 w79 w241) (leaf 1174580475 31 w266 w241)) (Row314RegisteredPathCover.Tree.branch (leaf 637709563 31 w169 w361) (leaf 1711451387 31 w53 w159))) (Row314RegisteredPathCover.Tree.branch (leaf 369274107 30 w266 w241) (leaf 906145019 30 w79 w241))) (Row314RegisteredPathCover.Tree.branch (leaf 235056379 29 w266 w241) (leaf 503491835 29 w79 w241)))
private theorem p100838651_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100838651 134217728 :=
  cover inv provides shifted (by decide +kernel) b100838651_27 100838651 134217728 (by decide +kernel)
private theorem p33729787_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33729787 67108864 :=
  halves 33729787 67108864 (p33729787_27 inv) (p100838651_27 inv)
private theorem p175355_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 33554432 :=
  halves 175355 33554432 (p175355_26 inv) (p33729787_26 inv)
private def b16952571_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16952571 28 w5 w182) (leaf 151170299 28 w5 w228)) (Row314RegisteredPathCover.Tree.branch (leaf 84061435 28 w152 w241) (leaf 218279163 28 w79 w32))) (Row314RegisteredPathCover.Tree.branch (leaf 50507003 27 w5 w182) (leaf 117615867 27 w5 w228)))
private theorem p16952571_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16952571 33554432 :=
  cover inv provides shifted (by decide +kernel) b16952571_25 16952571 33554432 (by decide +kernel)
private theorem p175355_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 16777216 :=
  halves 175355 16777216 (p175355_25 inv) (p16952571_25 inv)
private def b8563963_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8563963 25 w79 w123) (leaf 25341179 25 w79 w15))
private theorem p8563963_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8563963 16777216 :=
  cover inv provides shifted (by decide +kernel) b8563963_24 8563963 16777216 (by decide +kernel)
private theorem p175355_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 8388608 :=
  halves 175355 8388608 (p175355_24 inv) (p8563963_24 inv)
private def b4369659_23 : Row314RegisteredPathCover.Tree Slot := (leaf 4369659 23 w266 w54)
private theorem p4369659_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4369659 8388608 :=
  cover inv provides shifted (by decide +kernel) b4369659_23 4369659 8388608 (by decide +kernel)
private theorem p175355_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 4194304 :=
  halves 175355 4194304 (p175355_23 inv) (p4369659_23 inv)
private def b2272507_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2272507 22 w255 w75)
private theorem p2272507_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2272507 4194304 :=
  cover inv provides shifted (by decide +kernel) b2272507_22 2272507 4194304 (by decide +kernel)
private theorem p175355_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 2097152 :=
  halves 175355 2097152 (p175355_22 inv) (p2272507_22 inv)
private def b1223931_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1223931 21 w152 w123)
private theorem p1223931_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1223931 2097152 :=
  cover inv provides shifted (by decide +kernel) b1223931_21 1223931 2097152 (by decide +kernel)
private theorem p175355_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 1048576 :=
  halves 175355 1048576 (p175355_21 inv) (p1223931_21 inv)
private def b699643_24 : Row314RegisteredPathCover.Tree Slot := (leaf 699643 24 w169 w15)
private theorem p699643_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 699643 16777216 :=
  cover inv provides shifted (by decide +kernel) b699643_24 699643 16777216 (by decide +kernel)
private def b9088251_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9088251 28 w85 w54) (Row314RegisteredPathCover.Tree.branch (leaf 143305979 29 w62 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 411741435 31 w5 w360) (leaf 1485483259 31 w5 w21)) (Row314RegisteredPathCover.Tree.branch (leaf 948612347 31 w34 w362) (Row314RegisteredPathCover.Tree.branch (leaf 2022354171 32 w34 w225) (leaf 4169837819 32 w34 w11)))))) (leaf 76197115 27 w152 w123))
private theorem p9088251_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9088251 67108864 :=
  cover inv provides shifted (by decide +kernel) b9088251_26 9088251 67108864 (by decide +kernel)
private def b42642683_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 42642683 29 w152 w76) (Row314RegisteredPathCover.Tree.branch (leaf 311078139 30 w5 w187) (leaf 847949051 30 w5 w356))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 176860411 30 w138 w351) (leaf 713731323 30 w152 w76)) (leaf 445295867 29 w34 w58)))
private theorem p42642683_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42642683 134217728 :=
  cover inv provides shifted (by decide +kernel) b42642683_27 42642683 134217728 (by decide +kernel)
private def b109751547_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 109751547 28 w152 w76) (Row314RegisteredPathCover.Tree.branch (leaf 243969275 29 w34 w336) (Row314RegisteredPathCover.Tree.branch (leaf 512404731 30 w5 w182) (leaf 1049275643 30 w34 w11))))
private theorem p109751547_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109751547 134217728 :=
  cover inv provides shifted (by decide +kernel) b109751547_27 109751547 134217728 (by decide +kernel)
private theorem p42642683_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42642683 67108864 :=
  halves 42642683 67108864 (p42642683_27 inv) (p109751547_27 inv)
private theorem p9088251_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9088251 33554432 :=
  halves 9088251 33554432 (p9088251_26 inv) (p42642683_26 inv)
private def b25865467_25 : Row314RegisteredPathCover.Tree Slot := (leaf 25865467 25 w84 w75)
private theorem p25865467_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25865467 33554432 :=
  cover inv provides shifted (by decide +kernel) b25865467_25 25865467 33554432 (by decide +kernel)
private theorem p9088251_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9088251 16777216 :=
  halves 9088251 16777216 (p9088251_25 inv) (p25865467_25 inv)
private theorem p699643_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 699643 8388608 :=
  halves 699643 8388608 (p699643_24 inv) (p9088251_24 inv)
private def b4893947_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4893947 24 w152 w123) (leaf 13282555 24 w84 w75))
private theorem p4893947_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4893947 8388608 :=
  cover inv provides shifted (by decide +kernel) b4893947_23 4893947 8388608 (by decide +kernel)
private theorem p699643_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 699643 4194304 :=
  halves 699643 4194304 (p699643_23 inv) (p4893947_23 inv)
private def b2796795_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2796795 23 w152 w123) (leaf 6991099 23 w169 w15))
private theorem p2796795_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2796795 4194304 :=
  cover inv provides shifted (by decide +kernel) b2796795_22 2796795 4194304 (by decide +kernel)
private theorem p699643_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 699643 2097152 :=
  halves 699643 2097152 (p699643_22 inv) (p2796795_22 inv)
private def b1748219_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1748219 24 w255 w75) (Row314RegisteredPathCover.Tree.branch (leaf 10136827 25 w62 w95) (Row314RegisteredPathCover.Tree.branch (leaf 26914043 26 w152 w95) (leaf 60468475 26 w34 w303)))) (leaf 5942523 23 w34 w80)) (leaf 3845371 22 w152 w123))
private theorem p1748219_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1748219 2097152 :=
  cover inv provides shifted (by decide +kernel) b1748219_21 1748219 2097152 (by decide +kernel)
private theorem p699643_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 699643 1048576 :=
  halves 699643 1048576 (p699643_21 inv) (p1748219_21 inv)
private theorem p175355_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 524288 :=
  halves 175355 524288 (p175355_20 inv) (p699643_20 inv)
private def b437499_20 : Row314RegisteredPathCover.Tree Slot := (leaf 437499 20 w152 w123)
private theorem p437499_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 437499 1048576 :=
  cover inv provides shifted (by decide +kernel) b437499_20 437499 1048576 (by decide +kernel)
private def b961787_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 961787 23 w169 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5156091 28 w84 w241) (leaf 139373819 28 w152 w241)) (leaf 72264955 27 w5 w37)) (leaf 38710523 26 w208 w80)) (leaf 21933307 25 w208 w179)) (leaf 13544699 24 w36 w75))) (leaf 3058939 22 w34 w123))
private theorem p961787_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 961787 2097152 :=
  cover inv provides shifted (by decide +kernel) b961787_21 961787 2097152 (by decide +kernel)
private def b2010363_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2010363 23 w34 w123) (leaf 6204667 23 w5 w37)) (leaf 4107515 22 w169 w15))
private theorem p2010363_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2010363 2097152 :=
  cover inv provides shifted (by decide +kernel) b2010363_21 2010363 2097152 (by decide +kernel)
private theorem p961787_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 961787 1048576 :=
  halves 961787 1048576 (p961787_21 inv) (p2010363_21 inv)
private theorem p437499_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 437499 524288 :=
  halves 437499 524288 (p437499_20 inv) (p961787_20 inv)
private theorem p175355_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 175355 262144 :=
  halves 175355 262144 (p175355_19 inv) (p437499_19 inv)
private theorem p44283_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44283 131072 :=
  halves 44283 131072 (p44283_18 inv) (p175355_18 inv)
private def b109819_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 109819 18 w62 w123) (Row314RegisteredPathCover.Tree.branch (leaf 240891 19 w208 w159) (Row314RegisteredPathCover.Tree.branch (leaf 503035 20 w34 w228) (leaf 1027323 20 w5 w21))))
private theorem p109819_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109819 131072 :=
  cover inv provides shifted (by decide +kernel) b109819_17 109819 131072 (by decide +kernel)
private theorem p44283_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44283 65536 :=
  halves 44283 65536 (p44283_17 inv) (p109819_17 inv)
private theorem p11515_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11515 32768 :=
  halves 11515 32768 (p11515_16 inv) (p44283_16 inv)
private def b27899_17 : Row314RegisteredPathCover.Tree Slot := (leaf 27899 17 w69 w15)
private theorem p27899_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27899 131072 :=
  cover inv provides shifted (by decide +kernel) b27899_17 27899 131072 (by decide +kernel)
private def b93435_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 93435 22 w5 w23) (leaf 2190587 22 w208 w159))
private theorem p93435_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93435 2097152 :=
  cover inv provides shifted (by decide +kernel) b93435_21 93435 2097152 (by decide +kernel)
private def b1142011_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1142011 25 w53 w123) (leaf 17919227 25 w53 w230)) (leaf 9530619 24 w5 w23))
private theorem p1142011_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1142011 8388608 :=
  cover inv provides shifted (by decide +kernel) b1142011_23 1142011 8388608 (by decide +kernel)
private def b5336315_24 : Row314RegisteredPathCover.Tree Slot := (leaf 5336315 24 w208 w159)
private theorem p5336315_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5336315 16777216 :=
  cover inv provides shifted (by decide +kernel) b5336315_24 5336315 16777216 (by decide +kernel)
private def b13724923_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13724923 27 w5 w23) (Row314RegisteredPathCover.Tree.branch (leaf 80833787 28 w73 w272) (Row314RegisteredPathCover.Tree.branch (leaf 215051515 29 w53 w54) (leaf 483486971 29 w53 w347)))) (leaf 47279355 26 w94 w163))
private theorem p13724923_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13724923 33554432 :=
  cover inv provides shifted (by decide +kernel) b13724923_25 13724923 33554432 (by decide +kernel)
private def b30502139_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 30502139 26 w5 w23) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 64056571 28 w208 w319) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 198274299 30 w53 w334) (leaf 735145211 30 w53 w54)) (leaf 466709755 29 w53 w41))) (leaf 131165435 27 w84 w75)))
private theorem p30502139_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30502139 33554432 :=
  cover inv provides shifted (by decide +kernel) b30502139_25 30502139 33554432 (by decide +kernel)
private theorem p13724923_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13724923 16777216 :=
  halves 13724923 16777216 (p13724923_25 inv) (p30502139_25 inv)
private theorem p5336315_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5336315 8388608 :=
  halves 5336315 8388608 (p5336315_24 inv) (p13724923_24 inv)
private theorem p1142011_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1142011 4194304 :=
  halves 1142011 4194304 (p1142011_23 inv) (p5336315_23 inv)
private def b3239163_22 : Row314RegisteredPathCover.Tree Slot := (leaf 3239163 22 w94 w95)
private theorem p3239163_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3239163 4194304 :=
  cover inv provides shifted (by decide +kernel) b3239163_22 3239163 4194304 (by decide +kernel)
private theorem p1142011_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1142011 2097152 :=
  halves 1142011 2097152 (p1142011_22 inv) (p3239163_22 inv)
private theorem p93435_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93435 1048576 :=
  halves 93435 1048576 (p93435_21 inv) (p1142011_21 inv)
private def b617723_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 617723 21 w94 w95) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1666299 23 w5 w172) (leaf 5860603 23 w5 w176)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3763451 24 w5 w176) (leaf 12152059 24 w5 w217)) (Row314RegisteredPathCover.Tree.branch (leaf 7957755 24 w85 w257) (Row314RegisteredPathCover.Tree.branch (leaf 16346363 25 w274 w159) (leaf 33123579 25 w34 w96))))))
private theorem p617723_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 617723 1048576 :=
  cover inv provides shifted (by decide +kernel) b617723_20 617723 1048576 (by decide +kernel)
private theorem p93435_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93435 524288 :=
  halves 93435 524288 (p93435_20 inv) (p617723_20 inv)
private def b355579_19 : Row314RegisteredPathCover.Tree Slot := (leaf 355579 19 w53 w54)
private theorem p355579_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 355579 524288 :=
  cover inv provides shifted (by decide +kernel) b355579_19 355579 524288 (by decide +kernel)
private theorem p93435_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93435 262144 :=
  halves 93435 262144 (p93435_19 inv) (p355579_19 inv)
private def b224507_21 : Row314RegisteredPathCover.Tree Slot := (leaf 224507 21 w5 w182)
private theorem p224507_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 224507 2097152 :=
  cover inv provides shifted (by decide +kernel) b224507_21 224507 2097152 (by decide +kernel)
private def b1273083_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1273083 23 w34 w75) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5467387 26 w53 w163) (leaf 39021819 26 w53 w179)) (leaf 22244603 25 w5 w172)) (Row314RegisteredPathCover.Tree.branch (leaf 13855995 25 w53 w163) (leaf 30633211 25 w53 w179))))
private theorem p1273083_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1273083 4194304 :=
  cover inv provides shifted (by decide +kernel) b1273083_22 1273083 4194304 (by decide +kernel)
private def b3370235_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3370235 24 w208 w163) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11758843 26 w84 w96) (Row314RegisteredPathCover.Tree.branch (leaf 45313275 27 w53 w96) (leaf 112422139 27 w85 w231))) (leaf 28536059 25 w34 w75)))
private theorem p3370235_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3370235 8388608 :=
  cover inv provides shifted (by decide +kernel) b3370235_23 3370235 8388608 (by decide +kernel)
private def b7564539_24 : Row314RegisteredPathCover.Tree Slot := (leaf 7564539 24 w34 w75)
private theorem p7564539_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7564539 16777216 :=
  cover inv provides shifted (by decide +kernel) b7564539_24 7564539 16777216 (by decide +kernel)
private def b15953147_25 : Row314RegisteredPathCover.Tree Slot := (leaf 15953147 25 w208 w95)
private theorem p15953147_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15953147 33554432 :=
  cover inv provides shifted (by decide +kernel) b15953147_25 15953147 33554432 (by decide +kernel)
private def b32730363_26 : Row314RegisteredPathCover.Tree Slot := (leaf 32730363 26 w126 w193)
private theorem p32730363_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32730363 67108864 :=
  cover inv provides shifted (by decide +kernel) b32730363_26 32730363 67108864 (by decide +kernel)
private def b66284795_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 66284795 29 w5 w338) (Row314RegisteredPathCover.Tree.branch (leaf 334720251 30 w5 w173) (leaf 871591163 30 w5 w207)))
private theorem p66284795_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66284795 268435456 :=
  cover inv provides shifted (by decide +kernel) b66284795_28 66284795 268435456 (by decide +kernel)
private def b200502523_28 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 200502523 30 w111 w240) (Row314RegisteredPathCover.Tree.branch (leaf 737373435 31 w186 w272) (Row314RegisteredPathCover.Tree.branch (leaf 1811115259 32 w5 w338) (leaf 3958598907 32 w300 w301)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 468937979 31 w5 w196) (leaf 1542679803 31 w111 w293)) (leaf 1005808891 30 w5 w338)))
private theorem p200502523_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 200502523 268435456 :=
  cover inv provides shifted (by decide +kernel) b200502523_28 200502523 268435456 (by decide +kernel)
private theorem p66284795_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66284795 134217728 :=
  halves 66284795 134217728 (p66284795_28 inv) (p200502523_28 inv)
private def b133393659_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 133393659 30 w5 w192) (leaf 670264571 30 w84 w161)) (leaf 401829115 29 w53 w179)) (Row314RegisteredPathCover.Tree.branch (leaf 267611387 29 w62 w272) (Row314RegisteredPathCover.Tree.branch (leaf 536046843 30 w53 w272) (leaf 1072917755 30 w53 w179))))
private theorem p133393659_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133393659 134217728 :=
  cover inv provides shifted (by decide +kernel) b133393659_27 133393659 134217728 (by decide +kernel)
private theorem p66284795_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66284795 67108864 :=
  halves 66284795 67108864 (p66284795_27 inv) (p133393659_27 inv)
private theorem p32730363_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32730363 33554432 :=
  halves 32730363 33554432 (p32730363_26 inv) (p66284795_26 inv)
private theorem p15953147_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15953147 16777216 :=
  halves 15953147 16777216 (p15953147_25 inv) (p32730363_25 inv)
private theorem p7564539_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7564539 8388608 :=
  halves 7564539 8388608 (p7564539_24 inv) (p15953147_24 inv)
private theorem p3370235_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3370235 4194304 :=
  halves 3370235 4194304 (p3370235_23 inv) (p7564539_23 inv)
private theorem p1273083_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1273083 2097152 :=
  halves 1273083 2097152 (p1273083_22 inv) (p3370235_22 inv)
private theorem p224507_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 224507 1048576 :=
  halves 224507 1048576 (p224507_21 inv) (p1273083_21 inv)
private def b748795_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 748795 23 w34 w163) (leaf 4943099 23 w34 w15)) (leaf 2845947 22 w5 w182))
private theorem p748795_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 748795 2097152 :=
  cover inv provides shifted (by decide +kernel) b748795_21 748795 2097152 (by decide +kernel)
private def b1797371_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1797371 23 w5 w182) (leaf 5991675 23 w53 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3894523 24 w5 w182) (Row314RegisteredPathCover.Tree.branch (leaf 12283131 25 w53 w54) (leaf 29060347 25 w62 w54))) (Row314RegisteredPathCover.Tree.branch (leaf 8088827 24 w62 w54) (leaf 16477435 24 w53 w54))))
private theorem p1797371_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1797371 2097152 :=
  cover inv provides shifted (by decide +kernel) b1797371_21 1797371 2097152 (by decide +kernel)
private theorem p748795_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 748795 1048576 :=
  halves 748795 1048576 (p748795_21 inv) (p1797371_21 inv)
private theorem p224507_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 224507 524288 :=
  halves 224507 524288 (p224507_20 inv) (p748795_20 inv)
private def b486651_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 486651 20 w53 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1010939 22 w111 w159) (Row314RegisteredPathCover.Tree.branch (leaf 3108091 23 w94 w95) (Row314RegisteredPathCover.Tree.branch (leaf 7302395 24 w34 w15) (leaf 15691003 24 w34 w54)))) (Row314RegisteredPathCover.Tree.branch (leaf 2059515 22 w94 w95) (leaf 4156667 22 w34 w15))))
private theorem p486651_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 486651 524288 :=
  cover inv provides shifted (by decide +kernel) b486651_19 486651 524288 (by decide +kernel)
private theorem p224507_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 224507 262144 :=
  halves 224507 262144 (p224507_19 inv) (p486651_19 inv)
private theorem p93435_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93435 131072 :=
  halves 93435 131072 (p93435_18 inv) (p224507_18 inv)
private theorem p27899_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27899 65536 :=
  halves 27899 65536 (p27899_17 inv) (p93435_17 inv)
private def b60667_16 : Row314RegisteredPathCover.Tree Slot := (leaf 60667 16 w5 w21)
private theorem p60667_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60667 65536 :=
  cover inv provides shifted (by decide +kernel) b60667_16 60667 65536 (by decide +kernel)
private theorem p27899_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27899 32768 :=
  halves 27899 32768 (p27899_16 inv) (p60667_16 inv)
private theorem p11515_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11515 16384 :=
  halves 11515 16384 (p11515_15 inv) (p27899_15 inv)
private theorem p3323_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3323 8192 :=
  halves 3323 8192 (p3323_14 inv) (p11515_14 inv)
private def b7419_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7419 17 w14 w75) (leaf 72955 17 w53 w123))
private theorem p7419_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7419 65536 :=
  cover inv provides shifted (by decide +kernel) b7419_16 7419 65536 (by decide +kernel)
private def b40187_17 : Row314RegisteredPathCover.Tree Slot := (leaf 40187 17 w5 w37)
private theorem p40187_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40187 131072 :=
  cover inv provides shifted (by decide +kernel) b40187_17 40187 131072 (by decide +kernel)
private def b105723_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 105723 22 w158 w159) (leaf 2202875 22 w158 w112)) (Row314RegisteredPathCover.Tree.branch (leaf 1154299 22 w111 w112) (Row314RegisteredPathCover.Tree.branch (leaf 3251451 23 w169 w15) (leaf 7445755 23 w111 w15)))) (leaf 630011 20 w138 w112)) (leaf 367867 19 w111 w159)) (leaf 236795 18 w53 w123))
private theorem p105723_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 105723 131072 :=
  cover inv provides shifted (by decide +kernel) b105723_17 105723 131072 (by decide +kernel)
private theorem p40187_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40187 65536 :=
  halves 40187 65536 (p40187_17 inv) (p105723_17 inv)
private theorem p7419_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7419 32768 :=
  halves 7419 32768 (p7419_16 inv) (p40187_16 inv)
private def b23803_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 23803 16 w53 w148) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 56571 18 w53 w19) (leaf 187643 18 w5 w153)) (Row314RegisteredPathCover.Tree.branch (leaf 122107 18 w111 w123) (Row314RegisteredPathCover.Tree.branch (leaf 253179 19 w53 w123) (leaf 515323 19 w53 w19)))))
private theorem p23803_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23803 32768 :=
  cover inv provides shifted (by decide +kernel) b23803_15 23803 32768 (by decide +kernel)
private theorem p7419_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7419 16384 :=
  halves 7419 16384 (p7419_15 inv) (p23803_15 inv)
private def b15611_14 : Row314RegisteredPathCover.Tree Slot := (leaf 15611 14 w5 w21)
private theorem p15611_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15611 16384 :=
  cover inv provides shifted (by decide +kernel) b15611_14 15611 16384 (by decide +kernel)
private theorem p7419_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7419 8192 :=
  halves 7419 8192 (p7419_14 inv) (p15611_14 inv)
private theorem p3323_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3323 4096 :=
  halves 3323 4096 (p3323_13 inv) (p7419_13 inv)
private theorem p1275_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1275 2048 :=
  halves 1275 2048 (p1275_12 inv) (p3323_12 inv)
private theorem p251_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 251 1024 :=
  halves 251 1024 (p251_11 inv) (p1275_11 inv)
private def b763_10 : Row314RegisteredPathCover.Tree Slot := (leaf 763 10 w5 w37)
private theorem p763_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 763 1024 :=
  cover inv provides shifted (by decide +kernel) b763_10 763 1024 (by decide +kernel)
private theorem p251_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 251 512 :=
  halves 251 512 (p251_10 inv) (p763_10 inv)
private def b507_9 : Row314RegisteredPathCover.Tree Slot := (leaf 507 9 w7 w6)
private theorem p507_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 507 512 :=
  cover inv provides shifted (by decide +kernel) b507_9 507 512 (by decide +kernel)
private theorem p251_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 251 256 :=
  halves 251 256 (p251_9 inv) (p507_9 inv)
private theorem p123_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 123 128 :=
  halves 123 128 (p123_8 inv) (p251_8 inv)
private theorem p59_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59 64 :=
  halves 59 64 (p59_7 inv) (p123_7 inv)
private theorem p27_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27 32 :=
  halves 27 32 (p27_6 inv) (p59_6 inv)
private theorem p11_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11 16 :=
  halves 11 16 (p11_5 inv) (p27_5 inv)
private theorem p3_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 8 :=
  halves 3 8 (p3_4 inv) (p11_4 inv)
private def b7_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7 11 w53 w54) (Row314RegisteredPathCover.Tree.branch (leaf 1031 12 w5 w6) (leaf 3079 12 w84 w40))) (leaf 519 10 w14 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 263 10 w5 w6) (Row314RegisteredPathCover.Tree.branch (leaf 775 11 w14 w15) (leaf 1799 11 w14 w40))))
private theorem p7_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 256 :=
  cover inv provides shifted (by decide +kernel) b7_8 7 256 (by decide +kernel)
private def b135_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 135 12 w72 w54) (leaf 2183 12 w72 w80)) (leaf 1159 11 w5 w37))
private theorem p135_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 1024 :=
  cover inv provides shifted (by decide +kernel) b135_10 135 1024 (by decide +kernel)
private def b647_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 647 12 w5 w37) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2695 14 w34 w67) (leaf 10887 14 w84 w19)) (Row314RegisteredPathCover.Tree.branch (leaf 6791 14 w53 w80) (leaf 14983 14 w34 w11)))) (leaf 1671 11 w34 w15))
private theorem p647_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 647 1024 :=
  cover inv provides shifted (by decide +kernel) b647_10 647 1024 (by decide +kernel)
private theorem p135_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 512 :=
  halves 135 512 (p135_10 inv) (p647_10 inv)
private def b391_9 : Row314RegisteredPathCover.Tree Slot := (leaf 391 9 w5 w6)
private theorem p391_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 391 512 :=
  cover inv provides shifted (by decide +kernel) b391_9 391 512 (by decide +kernel)
private theorem p135_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 256 :=
  halves 135 256 (p135_9 inv) (p391_9 inv)
private theorem p7_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 128 :=
  halves 7 128 (p7_8 inv) (p135_8 inv)
private def b71_8 : Row314RegisteredPathCover.Tree Slot := (leaf 71 8 w5 w6)
private theorem p71_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71 256 :=
  cover inv provides shifted (by decide +kernel) b71_8 71 256 (by decide +kernel)
private def b199_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 199 12 w5 w1) (leaf 2247 12 w5 w81)) (leaf 1223 11 w34 w40))
private theorem p199_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 199 1024 :=
  cover inv provides shifted (by decide +kernel) b199_10 199 1024 (by decide +kernel)
private def b711_12 : Row314RegisteredPathCover.Tree Slot := (leaf 711 12 w34 w40)
private theorem p711_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 711 4096 :=
  cover inv provides shifted (by decide +kernel) b711_12 711 4096 (by decide +kernel)
private def b2759_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2759 14 w111 w112) (Row314RegisteredPathCover.Tree.branch (leaf 10951 15 w34 w112) (Row314RegisteredPathCover.Tree.branch (leaf 27335 16 w152 w54) (leaf 60103 16 w5 w107))))
private theorem p2759_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2759 8192 :=
  cover inv provides shifted (by decide +kernel) b2759_13 2759 8192 (by decide +kernel)
private def b6855_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6855 15 w111 w112) (Row314RegisteredPathCover.Tree.branch (leaf 23239 16 w62 w54) (Row314RegisteredPathCover.Tree.branch (leaf 56007 17 w5 w171) (leaf 121543 17 w84 w19)))) (leaf 15047 14 w126 w11))
private theorem p6855_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6855 8192 :=
  cover inv provides shifted (by decide +kernel) b6855_13 6855 8192 (by decide +kernel)
private theorem p2759_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2759 4096 :=
  halves 2759 4096 (p2759_13 inv) (p6855_13 inv)
private theorem p711_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 711 2048 :=
  halves 711 2048 (p711_12 inv) (p2759_12 inv)
private def b1735_13 : Row314RegisteredPathCover.Tree Slot := (leaf 1735 13 w34 w40)
private theorem p1735_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1735 8192 :=
  cover inv provides shifted (by decide +kernel) b1735_13 1735 8192 (by decide +kernel)
private def b5831_16 : Row314RegisteredPathCover.Tree Slot := (leaf 5831 16 w5 w141)
private theorem p5831_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5831 65536 :=
  cover inv provides shifted (by decide +kernel) b5831_16 5831 65536 (by decide +kernel)
private def b38599_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 38599 18 w5 w185) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 169671 23 w5 w263) (leaf 4363975 23 w34 w240)) (leaf 2266823 22 w111 w240)) (leaf 1218247 21 w111 w40)) (leaf 693959 20 w34 w58)) (leaf 431815 19 w152 w159))) (leaf 104135 17 w14 w40))
private theorem p38599_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38599 65536 :=
  cover inv provides shifted (by decide +kernel) b38599_16 38599 65536 (by decide +kernel)
private theorem p5831_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5831 32768 :=
  halves 5831 32768 (p5831_16 inv) (p38599_16 inv)
private def b22215_15 : Row314RegisteredPathCover.Tree Slot := (leaf 22215 15 w5 w136)
private theorem p22215_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22215 32768 :=
  cover inv provides shifted (by decide +kernel) b22215_15 22215 32768 (by decide +kernel)
private theorem p5831_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5831 16384 :=
  halves 5831 16384 (p5831_15 inv) (p22215_15 inv)
private def b14023_14 : Row314RegisteredPathCover.Tree Slot := (leaf 14023 14 w5 w1)
private theorem p14023_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14023 16384 :=
  cover inv provides shifted (by decide +kernel) b14023_14 14023 16384 (by decide +kernel)
private theorem p5831_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5831 8192 :=
  halves 5831 8192 (p5831_14 inv) (p14023_14 inv)
private theorem p1735_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1735 4096 :=
  halves 1735 4096 (p1735_13 inv) (p5831_13 inv)
private def b3783_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3783 19 w200 w159) (Row314RegisteredPathCover.Tree.branch (leaf 265927 20 w223 w112) (leaf 790215 20 w111 w159)))
private theorem p3783_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 262144 :=
  cover inv provides shifted (by decide +kernel) b3783_18 3783 262144 (by decide +kernel)
private def b134855_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 134855 22 w208 w112) (leaf 2232007 22 w34 w240)) (leaf 1183431 21 w111 w240)) (Row314RegisteredPathCover.Tree.branch (leaf 659143 21 w34 w238) (leaf 1707719 21 w208 w159)))
private theorem p134855_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 134855 524288 :=
  cover inv provides shifted (by decide +kernel) b134855_19 134855 524288 (by decide +kernel)
private def b396999_20 : Row314RegisteredPathCover.Tree Slot := (leaf 396999 20 w200 w159)
private theorem p396999_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 396999 1048576 :=
  cover inv provides shifted (by decide +kernel) b396999_20 396999 1048576 (by decide +kernel)
private def b921287_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 921287 23 w126 w11) (leaf 5115591 23 w223 w112)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3018439 24 w111 w159) (leaf 11407047 24 w186 w54)) (Row314RegisteredPathCover.Tree.branch (leaf 7212743 24 w126 w238) (leaf 15601351 24 w223 w112)))) (Row314RegisteredPathCover.Tree.branch (leaf 1969863 22 w223 w112) (leaf 4067015 22 w111 w159)))
private theorem p921287_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 921287 1048576 :=
  cover inv provides shifted (by decide +kernel) b921287_20 921287 1048576 (by decide +kernel)
private theorem p396999_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 396999 524288 :=
  halves 396999 524288 (p396999_20 inv) (p921287_20 inv)
private theorem p134855_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 134855 262144 :=
  halves 134855 262144 (p134855_19 inv) (p396999_19 inv)
private theorem p3783_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 131072 :=
  halves 3783 131072 (p3783_18 inv) (p134855_18 inv)
private def b69319_17 : Row314RegisteredPathCover.Tree Slot := (leaf 69319 17 w5 w27)
private theorem p69319_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 69319 131072 :=
  cover inv provides shifted (by decide +kernel) b69319_17 69319 131072 (by decide +kernel)
private theorem p3783_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 65536 :=
  halves 3783 65536 (p3783_17 inv) (p69319_17 inv)
private def b36551_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 36551 22 w126 w240) (leaf 2133703 22 w111 w179)) (Row314RegisteredPathCover.Tree.branch (leaf 1085127 22 w177 w19) (leaf 3182279 22 w177 w40))) (Row314RegisteredPathCover.Tree.branch (leaf 560839 21 w111 w179) (leaf 1609415 21 w177 w40))) (leaf 298695 19 w5 w27))
private theorem p36551_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36551 262144 :=
  cover inv provides shifted (by decide +kernel) b36551_18 36551 262144 (by decide +kernel)
private def b167623_20 : Row314RegisteredPathCover.Tree Slot := (leaf 167623 20 w152 w54)
private theorem p167623_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167623 1048576 :=
  cover inv provides shifted (by decide +kernel) b167623_20 167623 1048576 (by decide +kernel)
private def b691911_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 691911 23 w138 w80) (Row314RegisteredPathCover.Tree.branch (leaf 4886215 24 w111 w19) (leaf 13274823 24 w111 w54))) (leaf 2789063 22 w5 w27)) (Row314RegisteredPathCover.Tree.branch (leaf 1740487 22 w111 w19) (Row314RegisteredPathCover.Tree.branch (leaf 3837639 23 w126 w147) (Row314RegisteredPathCover.Tree.branch (leaf 8031943 24 w126 w11) (leaf 16420551 24 w111 w48)))))
private theorem p691911_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 691911 1048576 :=
  cover inv provides shifted (by decide +kernel) b691911_20 691911 1048576 (by decide +kernel)
private theorem p167623_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167623 524288 :=
  halves 167623 524288 (p167623_20 inv) (p691911_20 inv)
private def b429767_19 : Row314RegisteredPathCover.Tree Slot := (leaf 429767 19 w111 w179)
private theorem p429767_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 429767 524288 :=
  cover inv provides shifted (by decide +kernel) b429767_19 429767 524288 (by decide +kernel)
private theorem p167623_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167623 262144 :=
  halves 167623 262144 (p167623_19 inv) (p429767_19 inv)
private theorem p36551_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36551 131072 :=
  halves 36551 131072 (p36551_18 inv) (p167623_18 inv)
private def b102087_18 : Row314RegisteredPathCover.Tree Slot := (leaf 102087 18 w5 w27)
private theorem p102087_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102087 262144 :=
  cover inv provides shifted (by decide +kernel) b102087_18 102087 262144 (by decide +kernel)
private def b233159_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 233159 22 w5 w38) (leaf 2330311 22 w72 w54)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1281735 23 w5 w23) (Row314RegisteredPathCover.Tree.branch (leaf 5476039 24 w5 w280) (Row314RegisteredPathCover.Tree.branch (leaf 13864647 25 w5 w170) (leaf 30641863 25 w72 w80)))) (Row314RegisteredPathCover.Tree.branch (leaf 3378887 23 w72 w54) (leaf 7573191 23 w72 w80))))
private theorem p233159_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233159 1048576 :=
  cover inv provides shifted (by decide +kernel) b233159_20 233159 1048576 (by decide +kernel)
private def b757447_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 757447 21 w169 w19) (leaf 1806023 21 w129 w54))
private theorem p757447_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 757447 1048576 :=
  cover inv provides shifted (by decide +kernel) b757447_20 757447 1048576 (by decide +kernel)
private theorem p233159_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233159 524288 :=
  halves 233159 524288 (p233159_20 inv) (p757447_20 inv)
private def b495303_21 : Row314RegisteredPathCover.Tree Slot := (leaf 495303 21 w34 w112)
private theorem p495303_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495303 2097152 :=
  cover inv provides shifted (by decide +kernel) b495303_21 495303 2097152 (by decide +kernel)
private def b1543879_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1543879 25 w111 w290) (leaf 18321095 25 w111 w19)) (leaf 9932487 24 w111 w40)) (leaf 5738183 23 w208 w54))
private theorem p1543879_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1543879 4194304 :=
  cover inv provides shifted (by decide +kernel) b1543879_22 1543879 4194304 (by decide +kernel)
private def b3641031_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3641031 24 w129 w240) (Row314RegisteredPathCover.Tree.branch (leaf 12029639 25 w85 w54) (leaf 28806855 25 w85 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 7835335 24 w85 w54) (leaf 16223943 24 w85 w240)))
private theorem p3641031_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3641031 4194304 :=
  cover inv provides shifted (by decide +kernel) b3641031_22 3641031 4194304 (by decide +kernel)
private theorem p1543879_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1543879 2097152 :=
  halves 1543879 2097152 (p1543879_22 inv) (p3641031_22 inv)
private theorem p495303_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495303 1048576 :=
  halves 495303 1048576 (p495303_21 inv) (p1543879_21 inv)
private def b1019591_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1019591 23 w152 w159) (leaf 5213895 23 w152 w80)) (leaf 3116743 22 w34 w112)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2068167 24 w200 w159) (leaf 10456775 24 w72 w159)) (leaf 6262471 23 w34 w112)) (leaf 4165319 22 w129 w80)))
private theorem p1019591_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1019591 1048576 :=
  cover inv provides shifted (by decide +kernel) b1019591_20 1019591 1048576 (by decide +kernel)
private theorem p495303_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495303 524288 :=
  halves 495303 524288 (p495303_20 inv) (p1019591_20 inv)
private theorem p233159_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233159 262144 :=
  halves 233159 262144 (p233159_19 inv) (p495303_19 inv)
private theorem p102087_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102087 131072 :=
  halves 102087 131072 (p102087_18 inv) (p233159_18 inv)
private theorem p36551_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36551 65536 :=
  halves 36551 65536 (p36551_17 inv) (p102087_17 inv)
private theorem p3783_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 32768 :=
  halves 3783 32768 (p3783_16 inv) (p36551_16 inv)
private def b20167_15 : Row314RegisteredPathCover.Tree Slot := (leaf 20167 15 w34 w40)
private theorem p20167_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20167 32768 :=
  cover inv provides shifted (by decide +kernel) b20167_15 20167 32768 (by decide +kernel)
private theorem p3783_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 16384 :=
  halves 3783 16384 (p3783_15 inv) (p20167_15 inv)
private def b11975_16 : Row314RegisteredPathCover.Tree Slot := (leaf 11975 16 w34 w40)
private theorem p11975_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11975 65536 :=
  cover inv provides shifted (by decide +kernel) b11975_16 11975 65536 (by decide +kernel)
private def b44743_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 44743 20 w5 w136) (leaf 569031 20 w5 w38)) (Row314RegisteredPathCover.Tree.branch (leaf 306887 20 w34 w225) (Row314RegisteredPathCover.Tree.branch (leaf 831175 21 w5 w136) (leaf 1879751 21 w5 w38)))) (leaf 175815 18 w126 w11))
private theorem p44743_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44743 131072 :=
  cover inv provides shifted (by decide +kernel) b44743_17 44743 131072 (by decide +kernel)
private def b110279_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 110279 19 w5 w209) (leaf 372423 19 w152 w159)) (leaf 241351 18 w5 w136))
private theorem p110279_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 110279 131072 :=
  cover inv provides shifted (by decide +kernel) b110279_17 110279 131072 (by decide +kernel)
private theorem p44743_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44743 65536 :=
  halves 44743 65536 (p44743_17 inv) (p110279_17 inv)
private theorem p11975_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11975 32768 :=
  halves 11975 32768 (p11975_16 inv) (p44743_16 inv)
private def b28359_18 : Row314RegisteredPathCover.Tree Slot := (leaf 28359 18 w5 w27)
private theorem p28359_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28359 262144 :=
  cover inv provides shifted (by decide +kernel) b28359_18 28359 262144 (by decide +kernel)
private def b159431_19 : Row314RegisteredPathCover.Tree Slot := (leaf 159431 19 w111 w54)
private theorem p159431_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 159431 524288 :=
  cover inv provides shifted (by decide +kernel) b159431_19 159431 524288 (by decide +kernel)
private def b421575_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 421575 25 w14 w128) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17198791 27 w5 w254) (leaf 84307655 27 w5 w312)) (Row314RegisteredPathCover.Tree.branch (leaf 50753223 27 w129 w159) (leaf 117862087 27 w111 w40)))) (leaf 8810183 24 w152 w112))
private theorem p421575_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 421575 8388608 :=
  cover inv provides shifted (by decide +kernel) b421575_23 421575 8388608 (by decide +kernel)
private def b4615879_24 : Row314RegisteredPathCover.Tree Slot := (leaf 4615879 24 w5 w254)
private theorem p4615879_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4615879 16777216 :=
  cover inv provides shifted (by decide +kernel) b4615879_24 4615879 16777216 (by decide +kernel)
private def b13004487_25 : Row314RegisteredPathCover.Tree Slot := (leaf 13004487 25 w152 w96)
private theorem p13004487_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13004487 33554432 :=
  cover inv provides shifted (by decide +kernel) b13004487_25 13004487 33554432 (by decide +kernel)
private def b29781703_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29781703 29 w126 w336) (Row314RegisteredPathCover.Tree.branch (leaf 298217159 30 w5 w329) (leaf 835088071 30 w5 w107))) (Row314RegisteredPathCover.Tree.branch (leaf 163999431 29 w5 w329) (leaf 432434887 29 w5 w107))) (Row314RegisteredPathCover.Tree.branch (leaf 96890567 28 w5 w107) (leaf 231108295 28 w5 w329))) (leaf 63336135 26 w152 w112))
private theorem p29781703_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29781703 33554432 :=
  cover inv provides shifted (by decide +kernel) b29781703_25 29781703 33554432 (by decide +kernel)
private theorem p13004487_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13004487 16777216 :=
  halves 13004487 16777216 (p13004487_25 inv) (p29781703_25 inv)
private theorem p4615879_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4615879 8388608 :=
  halves 4615879 8388608 (p4615879_24 inv) (p13004487_24 inv)
private theorem p421575_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 421575 4194304 :=
  halves 421575 4194304 (p421575_23 inv) (p4615879_23 inv)
private def b2518727_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2518727 24 w169 w40) (leaf 10907335 24 w34 w112)) (leaf 6713031 23 w5 w254))
private theorem p2518727_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2518727 4194304 :=
  cover inv provides shifted (by decide +kernel) b2518727_22 2518727 4194304 (by decide +kernel)
private theorem p421575_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 421575 2097152 :=
  halves 421575 2097152 (p421575_22 inv) (p2518727_22 inv)
private def b1470151_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1470151 22 w5 w254) (leaf 3567303 22 w152 w261))
private theorem p1470151_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1470151 2097152 :=
  cover inv provides shifted (by decide +kernel) b1470151_21 1470151 2097152 (by decide +kernel)
private theorem p421575_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 421575 1048576 :=
  halves 421575 1048576 (p421575_21 inv) (p1470151_21 inv)
private def b945863_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 945863 23 w169 w40) (leaf 5140167 23 w111 w19)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3043015 24 w169 w40) (leaf 11431623 24 w111 w19)) (Row314RegisteredPathCover.Tree.branch (leaf 7237319 24 w34 w281) (leaf 15625927 24 w5 w225)))) (Row314RegisteredPathCover.Tree.branch (leaf 1994439 22 w169 w40) (leaf 4091591 22 w111 w19)))
private theorem p945863_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 945863 1048576 :=
  cover inv provides shifted (by decide +kernel) b945863_20 945863 1048576 (by decide +kernel)
private theorem p421575_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 421575 524288 :=
  halves 421575 524288 (p421575_20 inv) (p945863_20 inv)
private theorem p159431_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 159431 262144 :=
  halves 159431 262144 (p159431_19 inv) (p421575_19 inv)
private theorem p28359_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28359 131072 :=
  halves 28359 131072 (p28359_18 inv) (p159431_18 inv)
private def b93895_17 : Row314RegisteredPathCover.Tree Slot := (leaf 93895 17 w34 w40)
private theorem p93895_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93895 131072 :=
  cover inv provides shifted (by decide +kernel) b93895_17 93895 131072 (by decide +kernel)
private theorem p28359_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28359 65536 :=
  halves 28359 65536 (p28359_17 inv) (p93895_17 inv)
private def b61127_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 61127 18 w34 w40) (leaf 192199 18 w5 w197))
private theorem p61127_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61127 131072 :=
  cover inv provides shifted (by decide +kernel) b61127_17 61127 131072 (by decide +kernel)
private def b126663_19 : Row314RegisteredPathCover.Tree Slot := (leaf 126663 19 w34 w40)
private theorem p126663_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 126663 524288 :=
  cover inv provides shifted (by decide +kernel) b126663_19 126663 524288 (by decide +kernel)
private def b388807_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 388807 21 w5 w27) (leaf 1437383 21 w5 w215))
private theorem p388807_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388807 1048576 :=
  cover inv provides shifted (by decide +kernel) b388807_20 388807 1048576 (by decide +kernel)
private def b913095_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 913095 22 w5 w215) (leaf 3010247 22 w5 w27)) (Row314RegisteredPathCover.Tree.branch (leaf 1961671 22 w14 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4058823 24 w126 w240) (leaf 12447431 24 w111 w179)) (Row314RegisteredPathCover.Tree.branch (leaf 8253127 24 w5 w27) (leaf 16641735 24 w5 w215)))))
private theorem p913095_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 913095 1048576 :=
  cover inv provides shifted (by decide +kernel) b913095_20 913095 1048576 (by decide +kernel)
private theorem p388807_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 388807 524288 :=
  halves 388807 524288 (p388807_20 inv) (p913095_20 inv)
private theorem p126663_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 126663 262144 :=
  halves 126663 262144 (p126663_19 inv) (p388807_19 inv)
private def b257735_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 257735 19 w5 w215) (Row314RegisteredPathCover.Tree.branch (leaf 519879 20 w5 w229) (Row314RegisteredPathCover.Tree.branch (leaf 1044167 21 w5 w155) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2092743 23 w5 w209) (leaf 6287047 23 w126 w240)) (leaf 4189895 22 w262 w163)))))
private theorem p257735_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 257735 262144 :=
  cover inv provides shifted (by decide +kernel) b257735_18 257735 262144 (by decide +kernel)
private theorem p126663_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 126663 131072 :=
  halves 126663 131072 (p126663_18 inv) (p257735_18 inv)
private theorem p61127_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61127 65536 :=
  halves 61127 65536 (p61127_17 inv) (p126663_17 inv)
private theorem p28359_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28359 32768 :=
  halves 28359 32768 (p28359_16 inv) (p61127_16 inv)
private theorem p11975_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11975 16384 :=
  halves 11975 16384 (p11975_15 inv) (p28359_15 inv)
private theorem p3783_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 8192 :=
  halves 3783 8192 (p3783_14 inv) (p11975_14 inv)
private def b7879_15 : Row314RegisteredPathCover.Tree Slot := (leaf 7879 15 w126 w11)
private theorem p7879_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7879 32768 :=
  cover inv provides shifted (by decide +kernel) b7879_15 7879 32768 (by decide +kernel)
private def b24263_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24263 19 w111 w205) (Row314RegisteredPathCover.Tree.branch (leaf 286407 20 w14 w19) (leaf 810695 20 w62 w54))) (Row314RegisteredPathCover.Tree.branch (leaf 155335 19 w5 w211) (leaf 417479 19 w62 w54))) (leaf 89799 17 w5 w23))
private theorem p24263_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24263 65536 :=
  cover inv provides shifted (by decide +kernel) b24263_16 24263 65536 (by decide +kernel)
private def b57031_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 57031 17 w129 w54) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 122567 21 w126 w11) (Row314RegisteredPathCover.Tree.branch (leaf 1171143 22 w5 w168) (leaf 3268295 22 w72 w83))) (leaf 646855 20 w5 w23)) (leaf 384711 19 w200 w54)) (leaf 253639 18 w200 w179)))
private theorem p57031_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 57031 65536 :=
  cover inv provides shifted (by decide +kernel) b57031_16 57031 65536 (by decide +kernel)
private theorem p24263_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24263 32768 :=
  halves 24263 32768 (p24263_16 inv) (p57031_16 inv)
private theorem p7879_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7879 16384 :=
  halves 7879 16384 (p7879_15 inv) (p24263_15 inv)
private def b16071_14 : Row314RegisteredPathCover.Tree Slot := (leaf 16071 14 w34 w40)
private theorem p16071_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16071 16384 :=
  cover inv provides shifted (by decide +kernel) b16071_14 16071 16384 (by decide +kernel)
private theorem p7879_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7879 8192 :=
  halves 7879 8192 (p7879_14 inv) (p16071_14 inv)
private theorem p3783_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3783 4096 :=
  halves 3783 4096 (p3783_13 inv) (p7879_13 inv)
private theorem p1735_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1735 2048 :=
  halves 1735 2048 (p1735_12 inv) (p3783_12 inv)
private theorem p711_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 711 1024 :=
  halves 711 1024 (p711_11 inv) (p1735_11 inv)
private theorem p199_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 199 512 :=
  halves 199 512 (p199_10 inv) (p711_10 inv)
private def b455_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 455 12 w34 w75) (Row314RegisteredPathCover.Tree.branch (leaf 2503 13 w14 w19) (leaf 6599 13 w34 w19))) (Row314RegisteredPathCover.Tree.branch (leaf 1479 12 w34 w19) (leaf 3527 12 w14 w19)))
private theorem p455_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455 1024 :=
  cover inv provides shifted (by decide +kernel) b455_10 455 1024 (by decide +kernel)
private def b967_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 967 15 w14 w40) (leaf 17351 15 w14 w80))
private theorem p967_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 967 16384 :=
  cover inv provides shifted (by decide +kernel) b967_14 967 16384 (by decide +kernel)
private def b9159_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9159 17 w14 w40) (leaf 74695 17 w14 w80)) (Row314RegisteredPathCover.Tree.branch (leaf 41927 17 w152 w159) (Row314RegisteredPathCover.Tree.branch (leaf 107463 18 w62 w112) (leaf 238535 18 w14 w40)))) (Row314RegisteredPathCover.Tree.branch (leaf 25543 16 w14 w80) (leaf 58311 16 w14 w40)))
private theorem p9159_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9159 16384 :=
  cover inv provides shifted (by decide +kernel) b9159_14 9159 16384 (by decide +kernel)
private theorem p967_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 967 8192 :=
  halves 967 8192 (p967_14 inv) (p9159_14 inv)
private def b5063_13 : Row314RegisteredPathCover.Tree Slot := (leaf 5063 13 w14 w15)
private theorem p5063_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5063 8192 :=
  cover inv provides shifted (by decide +kernel) b5063_13 5063 8192 (by decide +kernel)
private theorem p967_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 967 4096 :=
  halves 967 4096 (p967_13 inv) (p5063_13 inv)
private def b3015_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3015 14 w14 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11207 16 w5 w143) (leaf 43975 16 w138 w112)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 27591 17 w5 w143) (leaf 93127 17 w85 w54)) (Row314RegisteredPathCover.Tree.branch (leaf 60359 17 w138 w112) (Row314RegisteredPathCover.Tree.branch (leaf 125895 18 w85 w54) (leaf 256967 18 w5 w143))))))
private theorem p3015_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3015 8192 :=
  cover inv provides shifted (by decide +kernel) b3015_13 3015 8192 (by decide +kernel)
private def b7111_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7111 15 w14 w15) (Row314RegisteredPathCover.Tree.branch (leaf 23495 16 w5 w147) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 56263 18 w111 w56) (leaf 187335 18 w111 w40)) (Row314RegisteredPathCover.Tree.branch (leaf 121799 18 w111 w160) (leaf 252871 18 w202 w19)))))
private theorem p7111_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7111 16384 :=
  cover inv provides shifted (by decide +kernel) b7111_14 7111 16384 (by decide +kernel)
private def b15303_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15303 18 w126 w11) (Row314RegisteredPathCover.Tree.branch (leaf 146375 19 w111 w80) (leaf 408519 19 w14 w15))) (Row314RegisteredPathCover.Tree.branch (leaf 80839 18 w5 w156) (leaf 211911 18 w111 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 48071 17 w111 w80) (leaf 113607 17 w14 w15)))
private theorem p15303_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15303 32768 :=
  cover inv provides shifted (by decide +kernel) b15303_15 15303 32768 (by decide +kernel)
private def b31687_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 31687 16 w14 w15) (leaf 64455 16 w111 w80))
private theorem p31687_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31687 32768 :=
  cover inv provides shifted (by decide +kernel) b31687_15 31687 32768 (by decide +kernel)
private theorem p15303_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15303 16384 :=
  halves 15303 16384 (p15303_15 inv) (p31687_15 inv)
private theorem p7111_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7111 8192 :=
  halves 7111 8192 (p7111_14 inv) (p15303_14 inv)
private theorem p3015_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3015 4096 :=
  halves 3015 4096 (p3015_13 inv) (p7111_13 inv)
private theorem p967_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 967 2048 :=
  halves 967 2048 (p967_12 inv) (p3015_12 inv)
private def b1991_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1991 16 w5 w139) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 34759 18 w5 w181) (leaf 165831 18 w53 w95)) (leaf 100295 17 w5 w155))) (Row314RegisteredPathCover.Tree.branch (leaf 18375 16 w5 w141) (Row314RegisteredPathCover.Tree.branch (leaf 51143 17 w5 w104) (leaf 116679 17 w5 w107))))
private theorem p1991_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1991 16384 :=
  cover inv provides shifted (by decide +kernel) b1991_14 1991 16384 (by decide +kernel)
private def b10183_17 : Row314RegisteredPathCover.Tree Slot := (leaf 10183 17 w14 w19)
private theorem p10183_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10183 131072 :=
  cover inv provides shifted (by decide +kernel) b10183_17 10183 131072 (by decide +kernel)
private def b75719_20 : Row314RegisteredPathCover.Tree Slot := (leaf 75719 20 w34 w75)
private theorem p75719_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75719 1048576 :=
  cover inv provides shifted (by decide +kernel) b75719_20 75719 1048576 (by decide +kernel)
private def b600007_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 600007 25 w5 w238) (Row314RegisteredPathCover.Tree.branch (leaf 17377223 26 w72 w95) (Row314RegisteredPathCover.Tree.branch (leaf 50931655 27 w111 w239) (leaf 118040519 27 w72 w123)))) (leaf 8988615 24 w53 w239)) (Row314RegisteredPathCover.Tree.branch (leaf 4794311 24 w84 w75) (Row314RegisteredPathCover.Tree.branch (leaf 13182919 25 w72 w76) (leaf 29960135 25 w72 w123))))
private theorem p600007_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 600007 4194304 :=
  cover inv provides shifted (by decide +kernel) b600007_22 600007 4194304 (by decide +kernel)
private def b2697159_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2697159 23 w84 w75) (leaf 6891463 23 w53 w239))
private theorem p2697159_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2697159 4194304 :=
  cover inv provides shifted (by decide +kernel) b2697159_22 2697159 4194304 (by decide +kernel)
private theorem p600007_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 600007 2097152 :=
  halves 600007 2097152 (p600007_22 inv) (p2697159_22 inv)
private def b1648583_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1648583 21 w5 w27)
private theorem p1648583_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1648583 2097152 :=
  cover inv provides shifted (by decide +kernel) b1648583_21 1648583 2097152 (by decide +kernel)
private theorem p600007_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 600007 1048576 :=
  halves 600007 1048576 (p600007_21 inv) (p1648583_21 inv)
private theorem p75719_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75719 524288 :=
  halves 75719 524288 (p75719_20 inv) (p600007_20 inv)
private def b337863_21 : Row314RegisteredPathCover.Tree Slot := (leaf 337863 21 w34 w75)
private theorem p337863_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 337863 2097152 :=
  cover inv provides shifted (by decide +kernel) b337863_21 337863 2097152 (by decide +kernel)
private def b1386439_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1386439 24 w5 w166) (leaf 9775047 24 w5 w284)) (leaf 5580743 23 w53 w76))
private theorem p1386439_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1386439 4194304 :=
  cover inv provides shifted (by decide +kernel) b1386439_22 1386439 4194304 (by decide +kernel)
private def b3483591_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3483591 26 w14 w296) (Row314RegisteredPathCover.Tree.branch (leaf 37038023 27 w84 w179) (Row314RegisteredPathCover.Tree.branch (leaf 104146887 28 w5 w322) (leaf 238364615 28 w5 w332)))) (leaf 20260807 25 w111 w240)) (leaf 11872199 24 w53 w76))
private theorem p3483591_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3483591 8388608 :=
  cover inv provides shifted (by decide +kernel) b3483591_23 3483591 8388608 (by decide +kernel)
private def b7677895_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7677895 24 w266 w76) (Row314RegisteredPathCover.Tree.branch (leaf 16066503 25 w53 w76) (leaf 32843719 25 w202 w75)))
private theorem p7677895_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7677895 8388608 :=
  cover inv provides shifted (by decide +kernel) b7677895_23 7677895 8388608 (by decide +kernel)
private theorem p3483591_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3483591 4194304 :=
  halves 3483591 4194304 (p3483591_23 inv) (p7677895_23 inv)
private theorem p1386439_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1386439 2097152 :=
  halves 1386439 2097152 (p1386439_22 inv) (p3483591_22 inv)
private theorem p337863_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 337863 1048576 :=
  halves 337863 1048576 (p337863_21 inv) (p1386439_21 inv)
private def b862151_20 : Row314RegisteredPathCover.Tree Slot := (leaf 862151 20 w5 w27)
private theorem p862151_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 862151 1048576 :=
  cover inv provides shifted (by decide +kernel) b862151_20 862151 1048576 (by decide +kernel)
private theorem p337863_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 337863 524288 :=
  halves 337863 524288 (p337863_20 inv) (p862151_20 inv)
private theorem p75719_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75719 262144 :=
  halves 75719 262144 (p75719_19 inv) (p337863_19 inv)
private def b206791_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 206791 19 w5 w27) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 468935 22 w5 w209) (Row314RegisteredPathCover.Tree.branch (leaf 2566087 23 w5 w104) (leaf 6760391 23 w5 w181))) (Row314RegisteredPathCover.Tree.branch (leaf 1517511 22 w111 w239) (leaf 3614663 22 w111 w19))) (Row314RegisteredPathCover.Tree.branch (leaf 993223 21 w111 w239) (leaf 2041799 21 w111 w19))))
private theorem p206791_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 206791 262144 :=
  cover inv provides shifted (by decide +kernel) b206791_18 206791 262144 (by decide +kernel)
private theorem p75719_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 75719 131072 :=
  halves 75719 131072 (p75719_18 inv) (p206791_18 inv)
private theorem p10183_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10183 65536 :=
  halves 10183 65536 (p10183_17 inv) (p75719_17 inv)
private def b42951_16 : Row314RegisteredPathCover.Tree Slot := (leaf 42951 16 w5 w56)
private theorem p42951_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42951 65536 :=
  cover inv provides shifted (by decide +kernel) b42951_16 42951 65536 (by decide +kernel)
private theorem p10183_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10183 32768 :=
  halves 10183 32768 (p10183_16 inv) (p42951_16 inv)
private def b26567_16 : Row314RegisteredPathCover.Tree Slot := (leaf 26567 16 w14 w19)
private theorem p26567_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26567 65536 :=
  cover inv provides shifted (by decide +kernel) b26567_16 26567 65536 (by decide +kernel)
private def b59335_17 : Row314RegisteredPathCover.Tree Slot := (leaf 59335 17 w5 w27)
private theorem p59335_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59335 131072 :=
  cover inv provides shifted (by decide +kernel) b59335_17 59335 131072 (by decide +kernel)
private def b124871_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 124871 20 w5 w139) (leaf 649159 20 w34 w75)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 387015 21 w34 w75) (leaf 1435591 21 w5 w139)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 911303 22 w5 w250) (leaf 3008455 22 w5 w139)) (leaf 1959879 21 w200 w179))))
private theorem p124871_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 124871 262144 :=
  cover inv provides shifted (by decide +kernel) b124871_18 124871 262144 (by decide +kernel)
private def b255943_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 255943 19 w5 w139) (leaf 518087 19 w34 w75))
private theorem p255943_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 255943 262144 :=
  cover inv provides shifted (by decide +kernel) b255943_18 255943 262144 (by decide +kernel)
private theorem p124871_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 124871 131072 :=
  halves 124871 131072 (p124871_18 inv) (p255943_18 inv)
private theorem p59335_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59335 65536 :=
  halves 59335 65536 (p59335_17 inv) (p124871_17 inv)
private theorem p26567_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26567 32768 :=
  halves 26567 32768 (p26567_16 inv) (p59335_16 inv)
private theorem p10183_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10183 16384 :=
  halves 10183 16384 (p10183_15 inv) (p26567_15 inv)
private theorem p1991_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1991 8192 :=
  halves 1991 8192 (p1991_14 inv) (p10183_14 inv)
private def b6087_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 6087 15 w14 w15) (leaf 22471 15 w14 w112))
private theorem p6087_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6087 16384 :=
  cover inv provides shifted (by decide +kernel) b6087_14 6087 16384 (by decide +kernel)
private def b14279_15 : Row314RegisteredPathCover.Tree Slot := (leaf 14279 15 w5 w107)
private theorem p14279_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14279 32768 :=
  cover inv provides shifted (by decide +kernel) b14279_15 14279 32768 (by decide +kernel)
private def b30663_17 : Row314RegisteredPathCover.Tree Slot := (leaf 30663 17 w5 w38)
private theorem p30663_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30663 131072 :=
  cover inv provides shifted (by decide +kernel) b30663_17 30663 131072 (by decide +kernel)
private def b96199_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 96199 19 w72 w95) (leaf 358343 19 w72 w76))
private theorem p96199_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 96199 262144 :=
  cover inv provides shifted (by decide +kernel) b96199_18 96199 262144 (by decide +kernel)
private def b227271_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 227271 21 w72 w95) (leaf 1275847 21 w72 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 751559 21 w14 w11) (Row314RegisteredPathCover.Tree.branch (leaf 1800135 22 w72 w76) (leaf 3897287 22 w72 w95)))) (Row314RegisteredPathCover.Tree.branch (leaf 489415 20 w72 w76) (leaf 1013703 20 w72 w95)))
private theorem p227271_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 227271 262144 :=
  cover inv provides shifted (by decide +kernel) b227271_18 227271 262144 (by decide +kernel)
private theorem p96199_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 96199 131072 :=
  halves 96199 131072 (p96199_18 inv) (p227271_18 inv)
private theorem p30663_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30663 65536 :=
  halves 30663 65536 (p30663_17 inv) (p96199_17 inv)
private def b63431_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 63431 18 w14 w15) (Row314RegisteredPathCover.Tree.branch (leaf 194503 19 w5 w38) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 456647 21 w62 w76) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1505223 23 w94 w83) (leaf 5699527 23 w84 w123)) (leaf 3602375 22 w84 w15))) (leaf 980935 20 w5 w185))))
private theorem p63431_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63431 131072 :=
  cover inv provides shifted (by decide +kernel) b63431_17 63431 131072 (by decide +kernel)
private def b128967_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 128967 18 w5 w38) (leaf 260039 18 w84 w19))
private theorem p128967_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 128967 131072 :=
  cover inv provides shifted (by decide +kernel) b128967_17 128967 131072 (by decide +kernel)
private theorem p63431_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63431 65536 :=
  halves 63431 65536 (p63431_17 inv) (p128967_17 inv)
private theorem p30663_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30663 32768 :=
  halves 30663 32768 (p30663_16 inv) (p63431_16 inv)
private theorem p14279_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14279 16384 :=
  halves 14279 16384 (p14279_15 inv) (p30663_15 inv)
private theorem p6087_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6087 8192 :=
  halves 6087 8192 (p6087_14 inv) (p14279_14 inv)
private theorem p1991_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1991 4096 :=
  halves 1991 4096 (p1991_13 inv) (p6087_13 inv)
private def b4039_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4039 14 w14 w19) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12231 16 w5 w56) (Row314RegisteredPathCover.Tree.branch (leaf 44999 17 w152 w54) (leaf 110535 17 w34 w75))) (leaf 28615 15 w111 w112))) (Row314RegisteredPathCover.Tree.branch (leaf 8135 14 w5 w56) (leaf 16327 14 w34 w75)))
private theorem p4039_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4039 4096 :=
  cover inv provides shifted (by decide +kernel) b4039_12 4039 4096 (by decide +kernel)
private theorem p1991_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1991 2048 :=
  halves 1991 2048 (p1991_12 inv) (p4039_12 inv)
private theorem p967_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 967 1024 :=
  halves 967 1024 (p967_11 inv) (p1991_11 inv)
private theorem p455_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455 512 :=
  halves 455 512 (p455_10 inv) (p967_10 inv)
private theorem p199_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 199 256 :=
  halves 199 256 (p199_9 inv) (p455_9 inv)
private theorem p71_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71 128 :=
  halves 71 128 (p71_8 inv) (p199_8 inv)
private theorem p7_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 64 :=
  halves 7 64 (p7_7 inv) (p71_7 inv)
private def b39_6 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 39 9 w5 w27) (leaf 295 9 w5 w38)) (Row314RegisteredPathCover.Tree.branch (leaf 167 9 w14 w15) (leaf 423 9 w14 w40))) (leaf 103 7 w5 w6))
private theorem p39_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 39 64 :=
  cover inv provides shifted (by decide +kernel) b39_6 39 64 (by decide +kernel)
private theorem p7_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 32 :=
  halves 7 32 (p7_6 inv) (p39_6 inv)
private def b23_5 : Row314RegisteredPathCover.Tree Slot := (leaf 23 5 w7 w10)
private theorem p23_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23 32 :=
  cover inv provides shifted (by decide +kernel) b23_5 23 32 (by decide +kernel)
private theorem p7_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 16 :=
  halves 7 16 (p7_5 inv) (p23_5 inv)
private def b15_4 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15 6 w14 w15) (leaf 47 6 w14 w19)) (leaf 31 5 w7 w11))
private theorem p15_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15 16 :=
  cover inv provides shifted (by decide +kernel) b15_4 15 16 (by decide +kernel)
private theorem p7_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 8 :=
  halves 7 8 (p7_4 inv) (p15_4 inv)
private theorem p3_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 4 :=
  halves 3 4 (p3_3 inv) (p7_3 inv)
private theorem p1_1 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1 2 :=
  halves 1 2 (p1_2 inv) (p3_2 inv)
private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 1 :=
  halves 0 1 (p0_1 inv) (p1_1 inv)
private theorem iter {P : ℕ → Prop} (inv : Inv P) (n h : ℕ) : P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))
private theorem scalar {P : ℕ → Prop} (inv : Inv P) (n j k : ℕ)
    (l : Row314AffineWordReplay.run j n 0=some (1,0))
    (r : Row314AffineWordReplay.run k (9*n-1) 0=some (1,0)) : Q P n := by
  have hl : shortcutStep^[j] n = 1 := by simpa using Row314AffineWordReplay.sound j n 0 1 0 l 0
  have hr : shortcutStep^[k] (9*n-1) = 1 := by simpa using Row314AffineWordReplay.sound k (9*n-1) 0 1 0 r 0
  have left := iter inv n j
  have right := iter inv (9*n-1) k
  rw [hl] at left
  rw [hr] at right
  exact left.trans right.symm
private theorem first0 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 0) :=
  scalar inv _ 348 334 (by decide +kernel) (by decide +kernel)
private theorem first1 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 1) :=
  scalar inv _ 364 326 (by decide +kernel) (by decide +kernel)
private theorem first2 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 2) :=
  scalar inv _ 368 368 (by decide +kernel) (by decide +kernel)
private theorem first3 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 3) :=
  scalar inv _ 289 267 (by decide +kernel) (by decide +kernel)
theorem at_price (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (room : Room P buyer j) : Q P (value buyer j) := by
  by_cases small : j < 4
  · have vals : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases vals with hx | hx | hx | hx
    · subst j; exact first0 inv
    · subst j; exact first1 inv
    · subst j; exact first2 inv
    · subst j; exact first3 inv
  · obtain ⟨t,rfl⟩ : ∃ t, j=4+t := ⟨j-4,by omega⟩
    have eq : value buyer (4+t) = value shifted t := by unfold value buyer shifted; omega
    rcases room with ⟨price,below⟩
    rw [eq] at price below ⊢
    have full := p0_0 inv t
    simp only [Nat.one_mul,Nat.zero_add] at full
    exact full ⟨price,below⟩
#print axioms at_price
end CollatzConjecture.Row314B02H11Incidence4
