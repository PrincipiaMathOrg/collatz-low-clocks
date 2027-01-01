import Collatz.Community.Ledger.Row314RegisteredPathCover
import Collatz.Community.Ledger.Row314B02Height11Called
import Collatz.Community.Ledger.Row314B02Height11FiveOffers
import Collatz.Community.Ledger.Row314B02Height11Repriced
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor1
import Collatz.Community.Ledger.Row314Common34F12
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F17
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F20
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F28
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F33
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Common34F37
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F4
import Collatz.Community.Ledger.Row314Common34F42
import Collatz.Community.Ledger.Row314Common34F43
import Collatz.Community.Ledger.Row314Common34F45
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet008
import Collatz.Community.Ledger.Row314Exact30ComplementWallet026
import Collatz.Community.Ledger.Row314Exact30ComplementWallet029
import Collatz.Community.Ledger.Row314Exact30ComplementWallet043
import Collatz.Community.Ledger.Row314Exact30ComplementWallet091
import Collatz.Community.Ledger.Row314Exact30ComplementWallet118
import Collatz.Community.Ledger.Row314Exact30ComplementWallet126
import Collatz.Community.Ledger.Row314Exact30ComplementWallet140
import Collatz.Community.Ledger.Row314Exact30ComplementWallet217
import Collatz.Community.Ledger.Row314Exact30PositiveWallet000
import Collatz.Community.Ledger.Row314Exact62Wallet09
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Exact62Wallet17
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor024
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314B02H11Incidence0
open Row314B02OddPaths
open Row314RegisteredPathCover (Loan Leaf Required terminal ends cover)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 4096
private inductive Slot where
  | w0 | w3 | w4 | w6 | w9 | w14 | w18 | w20 | w21 | w22 | w25 | w27 | w32 | w34 | w35 | w37 | w48 | w51 | w54 | w57 | w60 | w61 | w71 | w73 | w82 | w83 | w86 | w87 | w91 | w92 | w93 | w94 | w98 | w108 | w110 | w111 | w113 | w120 | w129 | w143 | w150 | w152 | w170 | w174 | w186 | w195 | w199 | w206 | w214 | w219 | w222 | w225 | w227 | w242 | w244 | w246 | w252 | w296 | w298 | w302 | w321 | w336 | w337 | w352 | w354 | w371 | w398 | w427 | w458 | w463 | w473 | w497 | w499 | w500 | w502 | w555 | w567 | w582 | w585 | w628 | w641 | w682 | w713 | w775 | w787 | w867 | w918 | w997 | w1024 | w1053 | w1116 | w1213 | w1217 | w1283 | w1292 | w1344 | w1349 | w1452 | w1490 | w1571 | w1665 | w1713 | w1776 | w1873 | w1982 | w2020 | w2133 | w2141 | w2271 | w2297 | w2379 | w2656 | w2671 | w2721 | w2886 | w2921 | w2943 | w2961 | w3016 | w3054 | w3187 | w3266 | w3411 | w3426 | w3599 | w3766 | w3794 | w3885 | w3897 | w3899 | w3924 | w3995 | w4191 | w4295 | w4372 | w4543 | w4547 | w5243 | w5672 | w6192 | w6605 | w6813 | w6964 | w7036 | w7168 | w7635 | w7686 | w7898 | w9178 | w9613 | w11083 | w11174 | w11175 | w11176 | w11177 | w11178 | w11179 | w11180 | w11181 | w11182 | w11183 | w11184 | w11185
private def book : Slot → Line
  | .w0 => (269733682,301989888)
  | .w3 => (6246272818,14495514624)
  | .w4 => (122253161266,154618822656)
  | .w6 => (498520882,38654705664)
  | .w9 => (372019762,1207959552)
  | .w14 => (1627863346,2415919104)
  | .w18 => (2600556850,38654705664)
  | .w20 => (454445362,603979776)
  | .w21 => (100590856498,309237645312)
  | .w22 => (161613874,301989888)
  | .w25 => (28010759986,38654705664)
  | .w27 => (1414434610,14495514624)
  | .w32 => (37674436402,38654705664)
  | .w34 => (3999368242,4831838208)
  | .w35 => (22383350578,38654705664)
  | .w37 => (16391605042,38654705664)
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
  | .w93 => (6756124978,8153726976)
  | .w94 => (76687321906,77309411328)
  | .w98 => (2949771826,4831838208)
  | .w108 => (18347083570,38654705664)
  | .w110 => (11984080690,28991029248)
  | .w111 => (143387140402,154618822656)
  | .w113 => (1111505176882,1236950581248)
  | .w120 => (11934093106,38654705664)
  | .w129 => (19517672242,77309411328)
  | .w143 => (700019168050,3710851743744)
  | .w150 => (214237057330,309237645312)
  | .w152 => (179519390002,463856467968)
  | .w170 => (9824523058,28991029248)
  | .w174 => (152455474,339738624)
  | .w186 => (797778226,3057647616)
  | .w195 => (27844853554,38654705664)
  | .w199 => (143977254706,173946175488)
  | .w206 => (5640606514,7247757312)
  | .w214 => (2320404274,28991029248)
  | .w219 => (5042746162,19327352832)
  | .w222 => (414337330,8153726976)
  | .w225 => (28965468466,77309411328)
  | .w227 => (6259232818,38654705664)
  | .w242 => (69384183346,154618822656)
  | .w244 => (2666778418,4831838208)
  | .w246 => (16048424242,19327352832)
  | .w252 => (47992418866,57982058496)
  | .w296 => (249260338,19327352832)
  | .w298 => (14026825522,154618822656)
  | .w302 => (13894730290,38654705664)
  | .w321 => (294156082,603979776)
  | .w336 => (9242551090,19327352832)
  | .w337 => (729231922,2415919104)
  | .w352 => (4818878002,14495514624)
  | .w354 => (895361842,1207959552)
  | .w371 => (4845318706,8153726976)
  | .w398 => (654015538,2415919104)
  | .w427 => (631542322,1207959552)
  | .w458 => (37025155378,77309411328)
  | .w463 => (47681708338,48922361856)
  | .w473 => (66895971634,77309411328)
  | .w497 => (31129325362,19327352832)
  | .w499 => (5704726834,9663676416)
  | .w500 => (35092661554,38654705664)
  | .w502 => (64611458866,77309411328)
  | .w555 => (401573170,1207959552)
  | .w567 => (138768334642,309237645312)
  | .w582 => (107067702322,154618822656)
  | .w585 => (437068594,1019215872)
  | .w628 => (297017026354,618475290624)
  | .w641 => (3662226226,19327352832)
  | .w682 => (93473074,38654705664)
  | .w713 => (3224687410,7247757312)
  | .w775 => (276931334962,463856467968)
  | .w787 => (119679593266,309237645312)
  | .w867 => (637502770,9663676416)
  | .w918 => (241141042,19327352832)
  | .w997 => (3029483314,38654705664)
  | .w1024 => (9757149490,38654705664)
  | .w1053 => (103730697010,115964116992)
  | .w1116 => (6391318834,154618822656)
  | .w1213 => (278866070578,309237645312)
  | .w1217 => (16716800818,38654705664)
  | .w1283 => (6222652210,38654705664)
  | .w1292 => (6233596210,27518828544)
  | .w1344 => (2521372978,9663676416)
  | .w1349 => (110486753074,173946175488)
  | .w1452 => (35451117874,48922361856)
  | .w1490 => (63453975346,77309411328)
  | .w1571 => (835683634,4831838208)
  | .w1665 => (832594387762,1236950581248)
  | .w1713 => (7563227698,24461180928)
  | .w1776 => (378947890,1019215872)
  | .w1873 => (210370876210,463856467968)
  | .w1982 => (55578919474,154618822656)
  | .w2020 => (217548082,4831838208)
  | .w2133 => (2701884466,9663676416)
  | .w2141 => (5899321760050,9895604649984)
  | .w2271 => (34830791218,73383542784)
  | .w2297 => (14915418418,154618822656)
  | .w2379 => (8379048754,9663676416)
  | .w2656 => (226085446450,309237645312)
  | .w2671 => (782067667762,2087354105856)
  | .w2721 => (43461082162,77309411328)
  | .w2886 => (36881111602,86973087744)
  | .w2921 => (89436685618,154618822656)
  | .w2943 => (12485185670962,14843406974976)
  | .w2961 => (22189669426,154618822656)
  | .w3016 => (43265106226,82556485632)
  | .w3054 => (1876280905522,3710851743744)
  | .w3187 => (3185142828850,14843406974976)
  | .w3266 => (348436878130,463856467968)
  | .w3411 => (108450947890,154618822656)
  | .w3426 => (36168500530,38654705664)
  | .w3599 => (951670001458,1236950581248)
  | .w3766 => (205425791794,463856467968)
  | .w3794 => (414310938418,463856467968)
  | .w3885 => (376096149298,1236950581248)
  | .w3897 => (53176676914,73383542784)
  | .w3899 => (32396682034,77309411328)
  | .w3924 => (52536646450,231928233984)
  | .w3995 => (42997609522,260919263232)
  | .w4191 => (977727181618,1855425871872)
  | .w4295 => (20774983474,260919263232)
  | .w4372 => (110770836274,115964116992)
  | .w4543 => (184238198578,1236950581248)
  | .w4547 => (69384167218,154618822656)
  | .w5243 => (30384902962,57982058496)
  | .w5672 => (26441846578,115964116992)
  | .w6192 => (1901545882930,2473901162496)
  | .w6605 => (224929011520306,237494511599616)
  | .w6813 => (53782956082,173946175488)
  | .w6964 => (428159876914,1855425871872)
  | .w7036 => (747792946,309237645312)
  | .w7168 => (107118528562,154618822656)
  | .w7635 => (65860752178,146767085568)
  | .w7686 => (239924378674,309237645312)
  | .w7898 => (794050154290,2473901162496)
  | .w9178 => (70792485589810,237494511599616)
  | .w9613 => (5517154243378,7421703487488)
  | .w11083 => (34692083506,77309411328)
  | .w11174 => (4555300898098,4947802324992)
  | .w11175 => (2572626023218,2783138807808)
  | .w11176 => (260689217842,695784701952)
  | .w11177 => (1564135305778,4174708211712)
  | .w11178 => (782067649330,2087354105856)
  | .w11179 => (11409110737714,19791209299968)
  | .w11180 => (1766883501874,2348273369088)
  | .w11181 => (378145260082,521838526464)
  | .w11182 => (44235629362,618475290624)
  | .w11183 => (31239974962,65229815808)
  | .w11184 => (361259896114,1565515579392)
  | .w11185 => (7352913970,8153726976)
private theorem provides : ∀ s, Stock (book s)
  | .w0 => CollatzConjecture.Row314Shared54Coupons.wallet24
  | .w3 => CollatzConjecture.Row314Shared54Coupons.wallet37
  | .w4 => CollatzConjecture.Row314Shared54Coupons.wallet57
  | .w6 => CollatzConjecture.Row314Shared54Coupons.wallet8
  | .w9 => CollatzConjecture.Row314Shared54Coupons.wallet7
  | .w14 => CollatzConjecture.Row314Shared54Coupons.wallet12
  | .w18 => CollatzConjecture.Row314Shared54Coupons.wallet31
  | .w20 => CollatzConjecture.Row314Shared54Coupons.wallet0
  | .w21 => CollatzConjecture.Row314Shared54Coupons.wallet14
  | .w22 => CollatzConjecture.Row314Shared54Coupons.wallet28
  | .w25 => CollatzConjecture.Row314Shared54Coupons.wallet151
  | .w27 => CollatzConjecture.Row314Shared54Coupons.wallet22
  | .w32 => CollatzConjecture.Row314Shared54Coupons.wallet3
  | .w34 => CollatzConjecture.Row314Shared54Coupons.wallet10
  | .w35 => CollatzConjecture.Row314Shared54Coupons.wallet186
  | .w37 => CollatzConjecture.Row314Shared54Coupons.wallet23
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
  | .w93 => CollatzConjecture.Row314Shared54Coupons.wallet72
  | .w94 => CollatzConjecture.Row314Shared54Coupons.wallet47
  | .w98 => CollatzConjecture.Row314Shared54Coupons.wallet54
  | .w108 => CollatzConjecture.Row314Shared54Coupons.wallet38
  | .w110 => CollatzConjecture.Row314Shared54Coupons.wallet144
  | .w111 => CollatzConjecture.Row314Shared54Coupons.wallet75
  | .w113 => CollatzConjecture.Row314Shared54Coupons.wallet104
  | .w120 => CollatzConjecture.Row314Shared54Coupons.wallet158
  | .w129 => CollatzConjecture.Row314Shared54Coupons.wallet25
  | .w143 => CollatzConjecture.Row314Shared54Coupons.wallet94
  | .w150 => CollatzConjecture.Row314Shared54Coupons.wallet190
  | .w152 => CollatzConjecture.Row314Shared54Coupons.wallet16
  | .w170 => CollatzConjecture.Row314Shared54Coupons.wallet324
  | .w174 => CollatzConjecture.Row314Shared54Coupons.wallet401
  | .w186 => CollatzConjecture.Row314Shared54Coupons.wallet119
  | .w195 => CollatzConjecture.Row314Shared54Coupons.wallet178
  | .w199 => CollatzConjecture.Row314Shared54Coupons.wallet395
  | .w206 => CollatzConjecture.Row314Shared54Coupons.wallet524
  | .w214 => CollatzConjecture.Row314Shared54Coupons.wallet143
  | .w219 => CollatzConjecture.Row314Shared54Coupons.wallet74
  | .w222 => CollatzConjecture.Row314Shared54Coupons.wallet71
  | .w225 => CollatzConjecture.Row314Shared54Coupons.wallet21
  | .w227 => CollatzConjecture.Row314Shared54Coupons.wallet67
  | .w242 => CollatzConjecture.Row314Shared54Coupons.wallet170
  | .w244 => CollatzConjecture.Row314Shared54Coupons.wallet225
  | .w246 => CollatzConjecture.Row314Shared54Coupons.wallet260
  | .w252 => CollatzConjecture.Row314Shared54Coupons.wallet513
  | .w296 => CollatzConjecture.Row314Common34Coupons.wallet390
  | .w298 => CollatzConjecture.Row314Shared54Coupons.wallet82
  | .w302 => CollatzConjecture.Row314Shared54Coupons.wallet40
  | .w321 => CollatzConjecture.Row314Shared54Coupons.wallet216
  | .w336 => CollatzConjecture.Row314Shared54Coupons.wallet91
  | .w337 => CollatzConjecture.Row314Shared54Coupons.wallet109
  | .w352 => CollatzConjecture.Row314Shared54Coupons.wallet106
  | .w354 => CollatzConjecture.Row314Shared54Coupons.wallet254
  | .w371 => CollatzConjecture.Row314Shared54Coupons.wallet221
  | .w398 => CollatzConjecture.Row314Shared54Coupons.wallet242
  | .w427 => CollatzConjecture.Row314Shared54Coupons.wallet66
  | .w458 => CollatzConjecture.Row314Shared54Coupons.wallet542
  | .w463 => CollatzConjecture.Row314Shared54Coupons.wallet222
  | .w473 => CollatzConjecture.Row314Shared54Coupons.wallet527
  | .w497 => CollatzConjecture.Row314Shared54Coupons.wallet176
  | .w499 => CollatzConjecture.Row314Shared54Coupons.wallet331
  | .w500 => CollatzConjecture.Row314Common34Coupons.wallet174
  | .w502 => CollatzConjecture.Row314Shared54Coupons.wallet101
  | .w555 => CollatzConjecture.Row314Shared54Coupons.wallet111
  | .w567 => CollatzConjecture.Row314Shared54Coupons.wallet107
  | .w582 => CollatzConjecture.Row314Shared54Coupons.wallet536
  | .w585 => CollatzConjecture.Row314Shared54Coupons.wallet410
  | .w628 => CollatzConjecture.Row314Common34Coupons.wallet1142
  | .w641 => CollatzConjecture.Row314Shared54Coupons.wallet55
  | .w682 => CollatzConjecture.Row314Shared54Coupons.wallet293
  | .w713 => CollatzConjecture.Row314Shared54Coupons.wallet334
  | .w775 => CollatzConjecture.Row314Shared54Coupons.wallet154
  | .w787 => CollatzConjecture.Row314Common34Coupons.wallet669
  | .w867 => CollatzConjecture.Row314Shared54Coupons.wallet594
  | .w918 => CollatzConjecture.Row314Shared54Coupons.wallet251
  | .w997 => CollatzConjecture.Row314Shared54Coupons.wallet164
  | .w1024 => CollatzConjecture.Row314Shared54Coupons.wallet333
  | .w1053 => CollatzConjecture.Row314Shared54Coupons.wallet284
  | .w1116 => CollatzConjecture.Row314Shared54Coupons.wallet392
  | .w1213 => CollatzConjecture.Row314Shared54Coupons.wallet191
  | .w1217 => CollatzConjecture.Row314Common34Coupons.wallet111
  | .w1283 => CollatzConjecture.Row314Shared54Coupons.wallet434
  | .w1292 => CollatzConjecture.Row314Shared54Coupons.wallet393
  | .w1344 => CollatzConjecture.Row314Shared54Coupons.wallet152
  | .w1349 => CollatzConjecture.Row314Common34Coupons.wallet927
  | .w1452 => CollatzConjecture.Row314Shared54Coupons.wallet471
  | .w1490 => CollatzConjecture.Row314Common34Coupons.wallet481
  | .w1571 => CollatzConjecture.Row314Common34Coupons.wallet938
  | .w1665 => CollatzConjecture.Row314Shared54Coupons.wallet592
  | .w1713 => CollatzConjecture.Row314Shared54Coupons.wallet220
  | .w1776 => CollatzConjecture.Row314Common34Coupons.wallet546
  | .w1873 => CollatzConjecture.Row314Common34Coupons.wallet526
  | .w1982 => CollatzConjecture.Row314Shared54Coupons.wallet645
  | .w2020 => CollatzConjecture.Row314Shared54Coupons.wallet590
  | .w2133 => CollatzConjecture.Row314Shared54Coupons.wallet121
  | .w2141 => CollatzConjecture.Row314Common34Coupons.wallet1247
  | .w2271 => CollatzConjecture.Row314Common34Coupons.wallet1398
  | .w2297 => CollatzConjecture.Row314Shared54Coupons.wallet314
  | .w2379 => CollatzConjecture.Row314Common34Coupons.wallet576
  | .w2656 => CollatzConjecture.Row314Common34Coupons.wallet395
  | .w2671 => CollatzConjecture.Row314Common34Coupons.wallet759
  | .w2721 => CollatzConjecture.Row314Shared54Coupons.wallet62
  | .w2886 => CollatzConjecture.Row314Common34Coupons.wallet447
  | .w2921 => CollatzConjecture.Row314Common34Coupons.wallet706
  | .w2943 => CollatzConjecture.Row314Shared54Coupons.wallet396
  | .w2961 => CollatzConjecture.Row314Exact30ComplementWallets.ray207
  | .w3016 => CollatzConjecture.Row314Common34Coupons.wallet580
  | .w3054 => CollatzConjecture.Row314Common34Coupons.wallet931
  | .w3187 => CollatzConjecture.Row314Common34Coupons.wallet914
  | .w3266 => CollatzConjecture.Row314Common34Coupons.wallet133
  | .w3411 => CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet47
  | .w3426 => CollatzConjecture.Row314Common34Coupons.wallet716
  | .w3599 => CollatzConjecture.Row314Common34Coupons.wallet1140
  | .w3766 => CollatzConjecture.Row314Exact62Coupons.wallet306
  | .w3794 => CollatzConjecture.Row314Common34Coupons.wallet1192
  | .w3885 => CollatzConjecture.Row314Exact30ComplementWallets.ray203
  | .w3897 => CollatzConjecture.Row314Common34Coupons.wallet569
  | .w3899 => CollatzConjecture.Row314Shared54Coupons.wallet547
  | .w3924 => CollatzConjecture.Row314Common34Coupons.wallet1191
  | .w3995 => CollatzConjecture.Row314Common34Coupons.wallet1363
  | .w4191 => CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet20
  | .w4295 => CollatzConjecture.Row314Exact62Coupons.wallet224
  | .w4372 => CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet213
  | .w4543 => CollatzConjecture.Row314Exact30ComplementWallets.ray2184
  | .w4547 => CollatzConjecture.Row314Exact30PositiveWallets.ray3
  | .w5243 => CollatzConjecture.Row314Common34Coupons.wallet1226
  | .w5672 => CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet187
  | .w6192 => CollatzConjecture.Row314Common34Coupons.wallet1061
  | .w6605 => CollatzConjecture.Row314Exact30ComplementWallets.ray3036
  | .w6813 => CollatzConjecture.Row314Common34Coupons.wallet1441
  | .w6964 => CollatzConjecture.Row314Common13OriginalPriceFloor1.wallet267
  | .w7036 => CollatzConjecture.Row314Common34Coupons.wallet1356
  | .w7168 => CollatzConjecture.Row314Exact62Coupons.wallet425
  | .w7635 => CollatzConjecture.Row314Exact30ComplementWallets.ray625
  | .w7686 => CollatzConjecture.Row314Exact30ComplementWallets.ray704
  | .w7898 => CollatzConjecture.Row314Exact30ComplementWallets.ray1045
  | .w9178 => CollatzConjecture.Row314Exact30ComplementWallets.ray2838
  | .w9613 => CollatzConjecture.Row314Exact30ComplementWallets.ray3378
  | .w11083 => CollatzConjecture.Row314Exact30ComplementWallets.ray5214
  | .w11174 => CollatzConjecture.Row314B02Height11FiveOffers.wallet0
  | .w11175 => CollatzConjecture.Row314B02Height11FiveOffers.wallet2
  | .w11176 => CollatzConjecture.Row314B02Height11Repriced.wallet2
  | .w11177 => CollatzConjecture.Row314B02Height11Repriced.wallet3
  | .w11178 => CollatzConjecture.Row314B02Height11Repriced.wallet4
  | .w11179 => CollatzConjecture.Row314B02Height11Repriced.wallet5
  | .w11180 => CollatzConjecture.Row314B02Height11Repriced.wallet6
  | .w11181 => CollatzConjecture.Row314B02Height11Repriced.wallet7
  | .w11182 => CollatzConjecture.Row314B02Height11Called.wallet1
  | .w11183 => CollatzConjecture.Row314B02Height11Repriced.wallet9
  | .w11184 => CollatzConjecture.Row314B02Height11Repriced.wallet10
  | .w11185 => CollatzConjecture.Row314B02Height11Repriced.wallet11
def buyer : Line := (10155723135045778,61628086298345472)
private def shifted : Line := (996205103908573330,61628086298345472)
private abbrev Pattern := ℕ → ℕ → ℕ → Loan Slot
private def t0 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+873596933650237912)/1,54043195528445952*d/1),h+81,false⟩
private def t1 (r d h : ℕ) : Loan Slot := ⟨.w9,((11399736556781568*r+184274353191847058)/1,11399736556781568*d/1),h+74,false⟩
private def t2 (r d h : ℕ) : Loan Slot := ⟨.w1490,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+79,true⟩
private def t3 (r d h : ℕ) : Loan Slot := ⟨.w463,((844424930131968*r+13649952088284966)/1,844424930131968*d/1),h+74,false⟩
private def t4 (r d h : ℕ) : Loan Slot := ⟨.w2721,((356241767399424*r+5758573537245220)/1,356241767399424*d/1),h+75,true⟩
private def t5 (r d h : ℕ) : Loan Slot := ⟨.w302,((158329674399744*r+2559366016553431)/1,158329674399744*d/1),h+76,false⟩
private def t6 (r d h : ℕ) : Loan Slot := ⟨.w9,((6597069766656*r+106640250689726)/1,6597069766656*d/1),h+68,false⟩
private def t7 (r d h : ℕ) : Loan Slot := ⟨.w1713,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+70,true⟩
private def t8 (r d h : ℕ) : Loan Slot := ⟨.w82,((19237055439568896*r+310962971011241914)/1,19237055439568896*d/1),h+70,false⟩
private def t9 (r d h : ℕ) : Loan Slot := ⟨.w427,((1424967069597696*r+23034294148980882)/1,1424967069597696*d/1),h+71,true⟩
private def t10 (r d h : ℕ) : Loan Slot := ⟨.w3016,((2229025112064*r+36031723955026)/1,2229025112064*d/1),h+44,true⟩
private def t11 (r d h : ℕ) : Loan Slot := ⟨.w73,((2229025112064*r+36031723955026)/1,2229025112064*d/1),h+56,true⟩
private def t12 (r d h : ℕ) : Loan Slot := ⟨.w321,((102597629011034112*r+1658469178726623538)/1,102597629011034112*d/1),h+73,true⟩
private def t13 (r d h : ℕ) : Loan Slot := ⟨.w321,((19237055439568896*r+310962971011241913)/1,19237055439568896*d/1),h+69,false⟩
private def t14 (r d h : ℕ) : Loan Slot := ⟨.w14,((21641687369515008*r+349833342387647152)/1,21641687369515008*d/1),h+68,true⟩
private def t15 (r d h : ℕ) : Loan Slot := ⟨.w91,((30399297484750848*r+491398275178258826)/1,30399297484750848*d/1),h+76,true⟩
private def t16 (r d h : ℕ) : Loan Slot := ⟨.w0,((534362651099136*r+8637860305867830)/1,534362651099136*d/1),h+66,true⟩
private def t17 (r d h : ℕ) : Loan Slot := ⟨.w713,((9007199254740992*r+145599488941706319)/1,9007199254740992*d/1),h+81,true⟩
private def t18 (r d h : ℕ) : Loan Slot := ⟨.w86,((6412351813189632*r+103654323670413971)/1,6412351813189632*d/1),h+70,true⟩
private def t19 (r d h : ℕ) : Loan Slot := ⟨.w9,((213986410758144*r+3459045499682546)/1,213986410758144*d/1),h+54,false⟩
private def t20 (r d h : ℕ) : Loan Slot := ⟨.w2141,((274877906944*r+4443343778738)/1,274877906944*d/1),h+78,false⟩
private def t21 (r d h : ℕ) : Loan Slot := ⟨.w48,((10133099161583616*r+163799425059419608)/1,10133099161583616*d/1),h+77,false⟩
private def t22 (r d h : ℕ) : Loan Slot := ⟨.w0,((136796838681378816*r+2211292238302164718)/1,136796838681378816*d/1),h+74,true⟩
private def t23 (r d h : ℕ) : Loan Slot := ⟨.w86,((1202315964973056*r+19435185688202619)/1,1202315964973056*d/1),h+66,false⟩
private def t24 (r d h : ℕ) : Loan Slot := ⟨.w61,((316659348799488*r+5118732033106862)/1,316659348799488*d/1),h+74,true⟩
private def t25 (r d h : ℕ) : Loan Slot := ⟨.w93,((1125899906842624*r+18199936117713289)/1,1125899906842624*d/1),h+75,false⟩
private def t26 (r d h : ℕ) : Loan Slot := ⟨.w73,((2229025112064*r+36031723955026)/1,2229025112064*d/1),h+56,false⟩
private def t27 (r d h : ℕ) : Loan Slot := ⟨.w3016,((2229025112064*r+36031723955026)/1,2229025112064*d/1),h+44,false⟩
private def t28 (r d h : ℕ) : Loan Slot := ⟨.w321,((1424967069597696*r+23034294148980882)/1,1424967069597696*d/1),h+70,true⟩
private def t29 (r d h : ℕ) : Loan Slot := ⟨.w14,((14427791579676672*r+233222228258431434)/1,14427791579676672*d/1),h+69,false⟩
private def t30 (r d h : ℕ) : Loan Slot := ⟨.w252,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+73,true⟩
private def t31 (r d h : ℕ) : Loan Slot := ⟨.w0,((20266198323167232*r+327598850118839222)/1,20266198323167232*d/1),h+76,false⟩
private def t32 (r d h : ℕ) : Loan Slot := ⟨.w71,((39582418599936*r+639841504138357)/1,39582418599936*d/1),h+74,true⟩
private def t33 (r d h : ℕ) : Loan Slot := ⟨.w9,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+72,false⟩
private def t34 (r d h : ℕ) : Loan Slot := ⟨.w427,((27021597764222976*r+436798466825118956)/1,27021597764222976*d/1),h+80,false⟩
private def t35 (r d h : ℕ) : Loan Slot := ⟨.w20,((51298814505517056*r+829234589363311767)/1,51298814505517056*d/1),h+72,false⟩
private def t36 (r d h : ℕ) : Loan Slot := ⟨.w9,((9007199254740992*r+145599488941706318)/1,9007199254740992*d/1),h+80,false⟩
private def t37 (r d h : ℕ) : Loan Slot := ⟨.w252,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+77,false⟩
private def t38 (r d h : ℕ) : Loan Slot := ⟨.w34,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+75,true⟩
private def t39 (r d h : ℕ) : Loan Slot := ⟨.w0,((534362651099136*r+8637860305867830)/1,534362651099136*d/1),h+66,false⟩
private def t40 (r d h : ℕ) : Loan Slot := ⟨.w0,((136796838681378816*r+2211292238302164718)/1,136796838681378816*d/1),h+74,false⟩
private def t41 (r d h : ℕ) : Loan Slot := ⟨.w83,((7599824371187712*r+122849568794564706)/1,7599824371187712*d/1),h+74,false⟩
private def t42 (r d h : ℕ) : Loan Slot := ⟨.w0,((81064793292668928*r+1310395400475356870)/1,81064793292668928*d/1),h+78,true⟩
private def t43 (r d h : ℕ) : Loan Slot := ⟨.w48,((10133099161583616*r+163799425059419608)/1,10133099161583616*d/1),h+77,true⟩
private def t44 (r d h : ℕ) : Loan Slot := ⟨.w91,((19237055439568896*r+310962971011241913)/1,19237055439568896*d/1),h+69,false⟩
private def t45 (r d h : ℕ) : Loan Slot := ⟨.w87,((40532396646334464*r+655197700237678434)/1,40532396646334464*d/1),h+79,false⟩
private def t46 (r d h : ℕ) : Loan Slot := ⟨.w9,((4809263859892224*r+77740742752810478)/1,4809263859892224*d/1),h+68,false⟩
private def t47 (r d h : ℕ) : Loan Slot := ⟨.w32,((1424967069597696*r+23034294148980881)/1,1424967069597696*d/1),h+76,false⟩
private def t48 (r d h : ℕ) : Loan Slot := ⟨.w225,((29686813949952*r+479881128103768)/1,29686813949952*d/1),h+73,false⟩
private def t49 (r d h : ℕ) : Loan Slot := ⟨.w91,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+69,false⟩
private def t50 (r d h : ℕ) : Loan Slot := ⟨.w1024,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+75,true⟩
private def t51 (r d h : ℕ) : Loan Slot := ⟨.w186,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+65,true⟩
private def t52 (r d h : ℕ) : Loan Slot := ⟨.w14,((3377699720527872*r+54599808353139869)/1,3377699720527872*d/1),h+78,true⟩
private def t53 (r d h : ℕ) : Loan Slot := ⟨.w321,((1424967069597696*r+23034294148980882)/1,1424967069597696*d/1),h+70,false⟩
private def t54 (r d h : ℕ) : Loan Slot := ⟨.w14,((7213895789838336*r+116611114129215717)/1,7213895789838336*d/1),h+68,false⟩
private def t55 (r d h : ℕ) : Loan Slot := ⟨.w91,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+69,true⟩
private def t56 (r d h : ℕ) : Loan Slot := ⟨.w3016,((118747255799808*r+1919524512415073)/1,118747255799808*d/1),h+64,true⟩
private def t57 (r d h : ℕ) : Loan Slot := ⟨.w9,((11399736556781568*r+184274353191847058)/1,11399736556781568*d/1),h+74,true⟩
private def t58 (r d h : ℕ) : Loan Slot := ⟨.w57,((2533274790395904*r+40949856264854901)/1,2533274790395904*d/1),h+74,false⟩
private def t59 (r d h : ℕ) : Loan Slot := ⟨.w83,((70368744177664*r+1137496007357080)/1,70368744177664*d/1),h+72,true⟩
private def t60 (r d h : ℕ) : Loan Slot := ⟨.w244,((2251799813685248*r+36399872235426572)/1,2251799813685248*d/1),h+80,true⟩
private def t61 (r d h : ℕ) : Loan Slot := ⟨.w61,((316659348799488*r+5118732033106861)/1,316659348799488*d/1),h+74,true⟩
private def t62 (r d h : ℕ) : Loan Slot := ⟨.w51,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+77,false⟩
private def t63 (r d h : ℕ) : Loan Slot := ⟨.w22,((54043195528445952*r+873596933650237722)/1,54043195528445952*d/1),h+79,false⟩
private def t64 (r d h : ℕ) : Loan Slot := ⟨.w427,((27021597764222976*r+436798466825118956)/1,27021597764222976*d/1),h+80,true⟩
private def t65 (r d h : ℕ) : Loan Slot := ⟨.w1490,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+79,false⟩
private def t66 (r d h : ℕ) : Loan Slot := ⟨.w34,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+75,false⟩
private def t67 (r d h : ℕ) : Loan Slot := ⟨.w252,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+77,true⟩
private def t68 (r d h : ℕ) : Loan Slot := ⟨.w20,((4809263859892224*r+77740742752810477)/1,4809263859892224*d/1),h+67,false⟩
private def t69 (r d h : ℕ) : Loan Slot := ⟨.w14,((12824703626379264*r+207308647340827940)/1,12824703626379264*d/1),h+72,true⟩
private def t70 (r d h : ℕ) : Loan Slot := ⟨.w5243,((1855425871872*r+29992570506485)/1,1855425871872*d/1),h+67,false⟩
private def t71 (r d h : ℕ) : Loan Slot := ⟨.w3016,((1855425871872*r+29992570506485)/1,1855425871872*d/1),h+58,true⟩
private def t72 (r d h : ℕ) : Loan Slot := ⟨.w73,((1855425871872*r+29992570506485)/1,1855425871872*d/1),h+70,true⟩
private def t73 (r d h : ℕ) : Loan Slot := ⟨.w37,((4174708211712*r+67483283639592)/1,4174708211712*d/1),h+66,false⟩
private def t74 (r d h : ℕ) : Loan Slot := ⟨.w463,((712483534798848*r+11517147074490440)/1,712483534798848*d/1),h+69,true⟩
private def t75 (r d h : ℕ) : Loan Slot := ⟨.w32,((712483534798848*r+11517147074490440)/1,712483534798848*d/1),h+75,true⟩
private def t76 (r d h : ℕ) : Loan Slot := ⟨.w54,((422212465065984*r+6824976044142483)/1,422212465065984*d/1),h+74,false⟩
private def t77 (r d h : ℕ) : Loan Slot := ⟨.w567,((14089640214528*r+227756082283624)/1,14089640214528*d/1),h+66,false⟩
private def t78 (r d h : ℕ) : Loan Slot := ⟨.w4547,((14089640214528*r+227756082283624)/1,14089640214528*d/1),h+65,true⟩
private def t79 (r d h : ℕ) : Loan Slot := ⟨.w7635,((14089640214528*r+227756082283624)/1,14089640214528*d/1),h+57,true⟩
private def t80 (r d h : ℕ) : Loan Slot := ⟨.w82,((1266637395197952*r+20474928132427451)/1,1266637395197952*d/1),h+74,false⟩
private def t81 (r d h : ℕ) : Loan Slot := ⟨.w61,((1603087953297408*r+25913580917603492)/1,1603087953297408*d/1),h+70,false⟩
private def t82 (r d h : ℕ) : Loan Slot := ⟨.w174,((7213895789838336*r+116611114129215717)/1,7213895789838336*d/1),h+62,false⟩
private def t83 (r d h : ℕ) : Loan Slot := ⟨.w1873,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+78,false⟩
private def t84 (r d h : ℕ) : Loan Slot := ⟨.w321,((2849934139195392*r+46068588297961764)/1,2849934139195392*d/1),h+71,true⟩
private def t85 (r d h : ℕ) : Loan Slot := ⟨.w9,((15199648742375424*r+245699137589129413)/1,15199648742375424*d/1),h+76,false⟩
private def t86 (r d h : ℕ) : Loan Slot := ⟨.w713,((1125899906842624*r+18199936117713289)/1,1125899906842624*d/1),h+78,true⟩
private def t87 (r d h : ℕ) : Loan Slot := ⟨.w555,((3377699720527872*r+54599808353139868)/1,3377699720527872*d/1),h+77,true⟩
private def t88 (r d h : ℕ) : Loan Slot := ⟨.w2141,((274877906944*r+4443343778738)/1,274877906944*d/1),h+78,true⟩
private def t89 (r d h : ℕ) : Loan Slot := ⟨.w9,((213986410758144*r+3459045499682546)/1,213986410758144*d/1),h+54,true⟩
private def t90 (r d h : ℕ) : Loan Slot := ⟨.w252,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+73,false⟩
private def t91 (r d h : ℕ) : Loan Slot := ⟨.w0,((182395784908505088*r+2948389651069552966)/1,182395784908505088*d/1),h+76,true⟩
private def t92 (r d h : ℕ) : Loan Slot := ⟨.w87,((281474976710656*r+4549984029428322)/1,281474976710656*d/1),h+75,true⟩
private def t93 (r d h : ℕ) : Loan Slot := ⟨.w3187,((2087354105856*r+33741641819796)/1,2087354105856*d/1),h+72,false⟩
private def t94 (r d h : ℕ) : Loan Slot := ⟨.w86,((40532396646334464*r+655197700237678434)/1,40532396646334464*d/1),h+79,false⟩
private def t95 (r d h : ℕ) : Loan Slot := ⟨.w86,((6412351813189632*r+103654323670413971)/1,6412351813189632*d/1),h+70,false⟩
private def t96 (r d h : ℕ) : Loan Slot := ⟨.w713,((9007199254740992*r+145599488941706319)/1,9007199254740992*d/1),h+81,false⟩
private def t97 (r d h : ℕ) : Loan Slot := ⟨.w48,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+73,false⟩
private def t98 (r d h : ℕ) : Loan Slot := ⟨.w3016,((118747255799808*r+1919524512415073)/1,118747255799808*d/1),h+64,false⟩
private def t99 (r d h : ℕ) : Loan Slot := ⟨.w108,((1424967069597696*r+23034294148980882)/1,1424967069597696*d/1),h+76,false⟩
private def t100 (r d h : ℕ) : Loan Slot := ⟨.w3995,((17592186044416*r+284374001839270)/1,17592186044416*d/1),h+74,true⟩
private def t101 (r d h : ℕ) : Loan Slot := ⟨.w0,((73040694872113152*r+1180687530558309138)/1,73040694872113152*d/1),h+62,true⟩
private def t102 (r d h : ℕ) : Loan Slot := ⟨.w48,((28855583159353344*r+466444456516862869)/1,28855583159353344*d/1),h+69,true⟩
private def t103 (r d h : ℕ) : Loan Slot := ⟨.w427,((3377699720527872*r+54599808353139869)/1,3377699720527872*d/1),h+77,false⟩
private def t104 (r d h : ℕ) : Loan Slot := ⟨.w73,((118747255799808*r+1919524512415073)/1,118747255799808*d/1),h+76,false⟩
private def t105 (r d h : ℕ) : Loan Slot := ⟨.w206,((9007199254740992*r+145599488941706318)/1,9007199254740992*d/1),h+81,false⟩
private def t106 (r d h : ℕ) : Loan Slot := ⟨.w186,((13510798882111488*r+218399233412559478)/1,13510798882111488*d/1),h+74,true⟩
private def t107 (r d h : ℕ) : Loan Slot := ⟨.w22,((13510798882111488*r+218399233412559476)/1,13510798882111488*d/1),h+77,true⟩
private def t108 (r d h : ℕ) : Loan Slot := ⟨.w9,((6412351813189632*r+103654323670413970)/1,6412351813189632*d/1),h+70,true⟩
private def t109 (r d h : ℕ) : Loan Slot := ⟨.w73,((1855425871872*r+29992570506485)/1,1855425871872*d/1),h+70,false⟩
private def t110 (r d h : ℕ) : Loan Slot := ⟨.w111,((105553116266496*r+1706244011035620)/1,105553116266496*d/1),h+79,true⟩
private def t111 (r d h : ℕ) : Loan Slot := ⟨.w91,((20266198323167232*r+327598850118839217)/1,20266198323167232*d/1),h+77,false⟩
private def t112 (r d h : ℕ) : Loan Slot := ⟨.w9,((40532396646334464*r+655197700237678428)/1,40532396646334464*d/1),h+79,true⟩
private def t113 (r d h : ℕ) : Loan Slot := ⟨.w111,((105553116266496*r+1706244011035620)/1,105553116266496*d/1),h+79,false⟩
private def t114 (r d h : ℕ) : Loan Slot := ⟨.w91,((30399297484750848*r+491398275178258826)/1,30399297484750848*d/1),h+76,false⟩
private def t115 (r d h : ℕ) : Loan Slot := ⟨.w14,((21641687369515008*r+349833342387647152)/1,21641687369515008*d/1),h+68,false⟩
private def t116 (r d h : ℕ) : Loan Slot := ⟨.w321,((102597629011034112*r+1658469178726623538)/1,102597629011034112*d/1),h+73,false⟩
private def t117 (r d h : ℕ) : Loan Slot := ⟨.w71,((1688849860263936*r+27299904176569934)/1,1688849860263936*d/1),h+81,false⟩
private def t118 (r d h : ℕ) : Loan Slot := ⟨.w71,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+74,true⟩
private def t119 (r d h : ℕ) : Loan Slot := ⟨.w14,((3377699720527872*r+54599808353139869)/1,3377699720527872*d/1),h+78,false⟩
private def t120 (r d h : ℕ) : Loan Slot := ⟨.w321,((81064793292668928*r+1310395400475356867)/1,81064793292668928*d/1),h+79,true⟩
private def t121 (r d h : ℕ) : Loan Slot := ⟨.w3426,((562949953421312*r+9099968058856644)/1,562949953421312*d/1),h+81,false⟩
private def t122 (r d h : ℕ) : Loan Slot := ⟨.w11174,((309237645312*r+4998761751080)/1,309237645312*d/1),h+74,true⟩
private def t123 (r d h : ℕ) : Loan Slot := ⟨.w2020,((6755399441055744*r+109199616706279739)/1,6755399441055744*d/1),h+80,true⟩
private def t124 (r d h : ℕ) : Loan Slot := ⟨.w0,((15199648742375424*r+245699137589129406)/1,15199648742375424*d/1),h+74,true⟩
private def t125 (r d h : ℕ) : Loan Slot := ⟨.w22,((422212465065984*r+6824976044142483)/1,422212465065984*d/1),h+72,false⟩
private def t126 (r d h : ℕ) : Loan Slot := ⟨.w34,((39582418599936*r+639841504138357)/1,39582418599936*d/1),h+71,false⟩
private def t127 (r d h : ℕ) : Loan Slot := ⟨.w252,((39582418599936*r+639841504138357)/1,39582418599936*d/1),h+73,true⟩
private def t128 (r d h : ℕ) : Loan Slot := ⟨.w9,((27021597764222976*r+436798466825118956)/1,27021597764222976*d/1),h+80,false⟩
private def t129 (r d h : ℕ) : Loan Slot := ⟨.w20,((72057594037927936*r+1164795911533650549)/1,72057594037927936*d/1),h+82,false⟩
private def t130 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+873596933650237913)/1,54043195528445952*d/1),h+81,false⟩
private def t131 (r d h : ℕ) : Loan Slot := ⟨.w37,((4174708211712*r+67483283639592)/1,4174708211712*d/1),h+66,true⟩
private def t132 (r d h : ℕ) : Loan Slot := ⟨.w27,((178120883699712*r+2879286768622610)/1,178120883699712*d/1),h+70,false⟩
private def t133 (r d h : ℕ) : Loan Slot := ⟨.w787,((29686813949952*r+479881128103768)/1,29686813949952*d/1),h+75,true⟩
private def t134 (r d h : ℕ) : Loan Slot := ⟨.w152,((29686813949952*r+479881128103768)/1,29686813949952*d/1),h+74,true⟩
private def t135 (r d h : ℕ) : Loan Slot := ⟨.w57,((3799912185593856*r+61424784397282353)/1,3799912185593856*d/1),h+73,true⟩
private def t136 (r d h : ℕ) : Loan Slot := ⟨.w57,((60798594969501696*r+982796550356517650)/1,60798594969501696*d/1),h+77,false⟩
private def t137 (r d h : ℕ) : Loan Slot := ⟨.w9,((15199648742375424*r+245699137589129413)/1,15199648742375424*d/1),h+76,true⟩
private def t138 (r d h : ℕ) : Loan Slot := ⟨.w9178,((137438953472*r+2221671889369)/1,137438953472*d/1),h+80,false⟩
private def t139 (r d h : ℕ) : Loan Slot := ⟨.w48,((1688849860263936*r+27299904176569934)/1,1688849860263936*d/1),h+76,false⟩
private def t140 (r d h : ℕ) : Loan Slot := ⟨.w582,((422212465065984*r+6824976044142483)/1,422212465065984*d/1),h+81,false⟩
private def t141 (r d h : ℕ) : Loan Slot := ⟨.w174,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+68,true⟩
private def t142 (r d h : ℕ) : Loan Slot := ⟨.w9,((7312316880125952*r+118202070434464498)/1,7312316880125952*d/1),h+48,false⟩
private def t143 (r d h : ℕ) : Loan Slot := ⟨.w35,((2641807540224*r+42704265428179)/1,2641807540224*d/1),h+59,true⟩
private def t144 (r d h : ℕ) : Loan Slot := ⟨.w48,((13510798882111488*r+218399233412559478)/1,13510798882111488*d/1),h+79,false⟩
private def t145 (r d h : ℕ) : Loan Slot := ⟨.w60,((81064793292668928*r+1310395400475356871)/1,81064793292668928*d/1),h+79,false⟩
private def t146 (r d h : ℕ) : Loan Slot := ⟨.w35,((118747255799808*r+1919524512415073)/1,118747255799808*d/1),h+74,false⟩
private def t147 (r d h : ℕ) : Loan Slot := ⟨.w628,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+80,true⟩
private def t148 (r d h : ℕ) : Loan Slot := ⟨.w206,((316659348799488*r+5118732033106862)/1,316659348799488*d/1),h+73,true⟩
private def t149 (r d h : ℕ) : Loan Slot := ⟨.w35,((44530220924928*r+719821692155652)/1,44530220924928*d/1),h+71,false⟩
private def t150 (r d h : ℕ) : Loan Slot := ⟨.w34,((2251799813685248*r+36399872235426579)/1,2251799813685248*d/1),h+80,false⟩
private def t151 (r d h : ℕ) : Loan Slot := ⟨.w48,((3206175906594816*r+51827161835206985)/1,3206175906594816*d/1),h+69,true⟩
private def t152 (r d h : ℕ) : Loan Slot := ⟨.w82,((27021597764222976*r+436798466825118956)/1,27021597764222976*d/1),h+80,true⟩
private def t153 (r d h : ℕ) : Loan Slot := ⟨.w174,((40532396646334464*r+655197700237678435)/1,40532396646334464*d/1),h+74,false⟩
private def t154 (r d h : ℕ) : Loan Slot := ⟨.w9613,((25769803776*r+416563479256)/1,25769803776*d/1),h+71,false⟩
private def t155 (r d h : ℕ) : Loan Slot := ⟨.w60,((1424967069597696*r+23034294148980882)/1,1424967069597696*d/1),h+70,true⟩
private def t156 (r d h : ℕ) : Loan Slot := ⟨.w11175,((19791209299968*r+319920752069178)/1,19791209299968*d/1),h+76,true⟩
private def t157 (r d h : ℕ) : Loan Slot := ⟨.w458,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+73,true⟩
private def t158 (r d h : ℕ) : Loan Slot := ⟨.w87,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+67,true⟩
private def t159 (r d h : ℕ) : Loan Slot := ⟨.w57,((17099604835172352*r+276411529787770590)/1,17099604835172352*d/1),h+72,false⟩
private def t160 (r d h : ℕ) : Loan Slot := ⟨.w54,((17099604835172352*r+276411529787770590)/1,17099604835172352*d/1),h+73,true⟩
private def t161 (r d h : ℕ) : Loan Slot := ⟨.w22,((13695130288521216*r+221378911979682964)/1,13695130288521216*d/1),h+58,true⟩
private def t162 (r d h : ℕ) : Loan Slot := ⟨.w398,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+71,false⟩
private def t163 (r d h : ℕ) : Loan Slot := ⟨.w22,((30399297484750848*r+491398275178258827)/1,30399297484750848*d/1),h+75,false⟩
private def t164 (r d h : ℕ) : Loan Slot := ⟨.w1349,((356241767399424*r+5758573537245220)/1,356241767399424*d/1),h+73,true⟩
private def t165 (r d h : ℕ) : Loan Slot := ⟨.w82,((13510798882111488*r+218399233412559479)/1,13510798882111488*d/1),h+79,true⟩
private def t166 (r d h : ℕ) : Loan Slot := ⟨.w34,((7599824371187712*r+122849568794564706)/1,7599824371187712*d/1),h+77,false⟩
private def t167 (r d h : ℕ) : Loan Slot := ⟨.w35,((44530220924928*r+719821692155652)/1,44530220924928*d/1),h+71,true⟩
private def t168 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+873596933650237914)/1,54043195528445952*d/1),h+81,false⟩
private def t169 (r d h : ℕ) : Loan Slot := ⟨.w9,((11555266180939776*r+186788456982857501)/1,11555266180939776*d/1),h+55,true⟩
private def t170 (r d h : ℕ) : Loan Slot := ⟨.w60,((203119913336832*r+3283390845401792)/1,203119913336832*d/1),h+45,false⟩
private def t171 (r d h : ℕ) : Loan Slot := ⟨.w14,((12824703626379264*r+207308647340827940)/1,12824703626379264*d/1),h+72,false⟩
private def t172 (r d h : ℕ) : Loan Slot := ⟨.w20,((4809263859892224*r+77740742752810477)/1,4809263859892224*d/1),h+67,true⟩
private def t173 (r d h : ℕ) : Loan Slot := ⟨.w775,((70368744177664*r+1137496007357080)/1,70368744177664*d/1),h+80,false⟩
private def t174 (r d h : ℕ) : Loan Slot := ⟨.w20,((7925422620672*r+128112796284538)/1,7925422620672*d/1),h+53,false⟩
private def t175 (r d h : ℕ) : Loan Slot := ⟨.w497,((2251799813685248*r+36399872235426578)/1,2251799813685248*d/1),h+82,false⟩
private def t176 (r d h : ℕ) : Loan Slot := ⟨.w61,((316659348799488*r+5118732033106862)/1,316659348799488*d/1),h+74,false⟩
private def t177 (r d h : ℕ) : Loan Slot := ⟨.w22,((14427791579676672*r+233222228258431435)/1,14427791579676672*d/1),h+66,false⟩
private def t178 (r d h : ℕ) : Loan Slot := ⟨.w150,((84537841287168*r+1366536493701746)/1,84537841287168*d/1),h+67,true⟩
private def t179 (r d h : ℕ) : Loan Slot := ⟨.w152,((29686813949952*r+479881128103768)/1,29686813949952*d/1),h+74,false⟩
private def t180 (r d h : ℕ) : Loan Slot := ⟨.w787,((29686813949952*r+479881128103768)/1,29686813949952*d/1),h+75,false⟩
private def t181 (r d h : ℕ) : Loan Slot := ⟨.w110,((801543976648704*r+12956790458801746)/1,801543976648704*d/1),h+70,false⟩
private def t182 (r d h : ℕ) : Loan Slot := ⟨.w82,((30399297484750848*r+491398275178258826)/1,30399297484750848*d/1),h+77,false⟩
private def t183 (r d h : ℕ) : Loan Slot := ⟨.w11083,((14089640214528*r+227756082283624)/1,14089640214528*d/1),h+64,false⟩
private def t184 (r d h : ℕ) : Loan Slot := ⟨.w83,((40532396646334464*r+655197700237678434)/1,40532396646334464*d/1),h+78,false⟩
private def t185 (r d h : ℕ) : Loan Slot := ⟨.w302,((158329674399744*r+2559366016553431)/1,158329674399744*d/1),h+76,true⟩
private def t186 (r d h : ℕ) : Loan Slot := ⟨.w321,((2849934139195392*r+46068588297961764)/1,2849934139195392*d/1),h+71,false⟩
private def t187 (r d h : ℕ) : Loan Slot := ⟨.w0,((162129586585337856*r+2620790800950713741)/1,162129586585337856*d/1),h+79,true⟩
private def t188 (r d h : ℕ) : Loan Slot := ⟨.w54,((8549802417586176*r+138205764893885297)/1,8549802417586176*d/1),h+72,false⟩
private def t189 (r d h : ℕ) : Loan Slot := ⟨.w98,((427972821516288*r+6918090999365092)/1,427972821516288*d/1),h+57,false⟩
private def t190 (r d h : ℕ) : Loan Slot := ⟨.w51,((2783138807808*r+44988855759728)/1,2783138807808*d/1),h+68,true⟩
private def t191 (r d h : ℕ) : Loan Slot := ⟨.w83,((13510798882111488*r+218399233412559415)/1,13510798882111488*d/1),h+78,true⟩
private def t192 (r d h : ℕ) : Loan Slot := ⟨.w82,((13510798882111488*r+218399233412559479)/1,13510798882111488*d/1),h+79,false⟩
private def t193 (r d h : ℕ) : Loan Slot := ⟨.w91,((1125899906842624*r+18199936117713290)/1,1125899906842624*d/1),h+76,true⟩
private def t194 (r d h : ℕ) : Loan Slot := ⟨.w1452,((422212465065984*r+6824976044142483)/1,422212465065984*d/1),h+73,true⟩
private def t195 (r d h : ℕ) : Loan Slot := ⟨.w9,((38474110879137792*r+621925942022483826)/1,38474110879137792*d/1),h+71,false⟩
private def t196 (r d h : ℕ) : Loan Slot := ⟨.w2656,((133590662774784*r+2159465076466957)/1,133590662774784*d/1),h+74,false⟩
private def t197 (r d h : ℕ) : Loan Slot := ⟨.w585,((4174708211712*r+67483283639592)/1,4174708211712*d/1),h+56,true⟩
private def t198 (r d h : ℕ) : Loan Slot := ⟨.w174,((54043195528445952*r+873596933650237909)/1,54043195528445952*d/1),h+76,false⟩
private def t199 (r d h : ℕ) : Loan Slot := ⟨.w87,((281474976710656*r+4549984029428322)/1,281474976710656*d/1),h+75,false⟩
private def t200 (r d h : ℕ) : Loan Slot := ⟨.w1217,((844424930131968*r+13649952088284967)/1,844424930131968*d/1),h+80,true⟩
private def t201 (r d h : ℕ) : Loan Slot := ⟨.w108,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+72,false⟩
private def t202 (r d h : ℕ) : Loan Slot := ⟨.w91,((11399736556781568*r+184274353191847060)/1,11399736556781568*d/1),h+73,true⟩
private def t203 (r d h : ℕ) : Loan Slot := ⟨.w867,((6412351813189632*r+103654323670413971)/1,6412351813189632*d/1),h+73,false⟩
private def t204 (r d h : ℕ) : Loan Slot := ⟨.w174,((7599824371187712*r+122849568794564706)/1,7599824371187712*d/1),h+70,false⟩
private def t205 (r d h : ℕ) : Loan Slot := ⟨.w61,((4503599627370496*r+72799744470853159)/1,4503599627370496*d/1),h+81,true⟩
private def t206 (r d h : ℕ) : Loan Slot := ⟨.w227,((89060441849856*r+1439643384311305)/1,89060441849856*d/1),h+72,false⟩
private def t207 (r d h : ℕ) : Loan Slot := ⟨.w37,((844424930131968*r+13649952088284967)/1,844424930131968*d/1),h+80,false⟩
private def t208 (r d h : ℕ) : Loan Slot := ⟨.w86,((17099604835172352*r+276411529787770589)/1,17099604835172352*d/1),h+73,false⟩
private def t209 (r d h : ℕ) : Loan Slot := ⟨.w9,((1688849860263936*r+27299904176569934)/1,1688849860263936*d/1),h+76,false⟩
private def t210 (r d h : ℕ) : Loan Slot := ⟨.w22,((68398419340689408*r+1105646119151082339)/1,68398419340689408*d/1),h+73,false⟩
private def t211 (r d h : ℕ) : Loan Slot := ⟨.w91,((6755399441055744*r+109199616706279737)/1,6755399441055744*d/1),h+77,true⟩
private def t212 (r d h : ℕ) : Loan Slot := ⟨.w6192,((2199023255552*r+35546750229908)/1,2199023255552*d/1),h+79,true⟩
private def t213 (r d h : ℕ) : Loan Slot := ⟨.w9,((19237055439568896*r+310962971011241914)/1,19237055439568896*d/1),h+70,false⟩
private def t214 (r d h : ℕ) : Loan Slot := ⟨.w22,((13695130288521216*r+221378911979682963)/1,13695130288521216*d/1),h+58,true⟩
private def t215 (r d h : ℕ) : Loan Slot := ⟨.w83,((13510798882111488*r+218399233412559457)/1,13510798882111488*d/1),h+78,false⟩
private def t216 (r d h : ℕ) : Loan Slot := ⟨.w2721,((356241767399424*r+5758573537245220)/1,356241767399424*d/1),h+75,false⟩
private def t217 (r d h : ℕ) : Loan Slot := ⟨.w87,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+67,false⟩
private def t218 (r d h : ℕ) : Loan Slot := ⟨.w458,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+73,false⟩
private def t219 (r d h : ℕ) : Loan Slot := ⟨.w0,((57711166318706688*r+932888913033725739)/1,57711166318706688*d/1),h+68,true⟩
private def t220 (r d h : ℕ) : Loan Slot := ⟨.w500,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+74,false⟩
private def t221 (r d h : ℕ) : Loan Slot := ⟨.w371,((7213895789838336*r+116611114129215717)/1,7213895789838336*d/1),h+65,false⟩
private def t222 (r d h : ℕ) : Loan Slot := ⟨.w83,((1202315964973056*r+19435185688202619)/1,1202315964973056*d/1),h+65,false⟩
private def t223 (r d h : ℕ) : Loan Slot := ⟨.w174,((281474976710656*r+4549984029428322)/1,281474976710656*d/1),h+70,false⟩
private def t224 (r d h : ℕ) : Loan Slot := ⟨.w1452,((133590662774784*r+2159465076466957)/1,133590662774784*d/1),h+65,true⟩
private def t225 (r d h : ℕ) : Loan Slot := ⟨.w0,((158329674399744*r+2559366016553430)/1,158329674399744*d/1),h+69,true⟩
private def t226 (r d h : ℕ) : Loan Slot := ⟨.w86,((27021597764222976*r+436798466825118872)/1,27021597764222976*d/1),h+80,false⟩
private def t227 (r d h : ℕ) : Loan Slot := ⟨.w1053,((195689447424*r+3163278920605)/1,195689447424*d/1),h+60,true⟩
private def t228 (r d h : ℕ) : Loan Slot := ⟨.w91,((712483534798848*r+11517147074490439)/1,712483534798848*d/1),h+69,false⟩
private def t229 (r d h : ℕ) : Loan Slot := ⟨.w129,((712483534798848*r+11517147074490439)/1,712483534798848*d/1),h+76,true⟩
private def t230 (r d h : ℕ) : Loan Slot := ⟨.w61,((2028908190892032*r+32796875848841920)/1,2028908190892032*d/1),h+64,false⟩
private def t231 (r d h : ℕ) : Loan Slot := ⟨.w0,((81064793292668928*r+1310395400475356870)/1,81064793292668928*d/1),h+78,false⟩
private def t232 (r d h : ℕ) : Loan Slot := ⟨.w321,((19237055439568896*r+310962971011241913)/1,19237055439568896*d/1),h+69,true⟩
private def t233 (r d h : ℕ) : Loan Slot := ⟨.w82,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+70,false⟩
private def t234 (r d h : ℕ) : Loan Slot := ⟨.w14,((338151365148672*r+5466145974806986)/1,338151365148672*d/1),h+62,true⟩
private def t235 (r d h : ℕ) : Loan Slot := ⟨.w60,((50779978334208*r+820847711350448)/1,50779978334208*d/1),h+43,false⟩
private def t236 (r d h : ℕ) : Loan Slot := ⟨.w682,((50779978334208*r+820847711350448)/1,50779978334208*d/1),h+49,false⟩
private def t237 (r d h : ℕ) : Loan Slot := ⟨.w3924,((90275517038592*r+1459284820178574)/1,90275517038592*d/1),h+54,false⟩
private def t238 (r d h : ℕ) : Loan Slot := ⟨.w7036,((50779978334208*r+820847711350448)/1,50779978334208*d/1),h+52,false⟩
private def t239 (r d h : ℕ) : Loan Slot := ⟨.w6,((1371059415023616*r+22162888206462096)/1,1371059415023616*d/1),h+49,false⟩
private def t240 (r d h : ℕ) : Loan Slot := ⟨.w296,((1371059415023616*r+22162888206462096)/1,1371059415023616*d/1),h+48,false⟩
private def t241 (r d h : ℕ) : Loan Slot := ⟨.w0,((2251799813685248*r+36399872235426573)/1,2251799813685248*d/1),h+76,true⟩
private def t242 (r d h : ℕ) : Loan Slot := ⟨.w2921,((782757789696*r+12653115682423)/1,782757789696*d/1),h+64,true⟩
private def t243 (r d h : ℕ) : Loan Slot := ⟨.w628,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+80,false⟩
private def t244 (r d h : ℕ) : Loan Slot := ⟨.w174,((6755399441055744*r+109199616706279741)/1,6755399441055744*d/1),h+73,false⟩
private def t245 (r d h : ℕ) : Loan Slot := ⟨.w7686,((59373627899904*r+959762256207536)/1,59373627899904*d/1),h+76,false⟩
private def t246 (r d h : ℕ) : Loan Slot := ⟨.w222,((5066549580791808*r+81899712529709803)/1,5066549580791808*d/1),h+74,false⟩
private def t247 (r d h : ℕ) : Loan Slot := ⟨.w9,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+72,true⟩
private def t248 (r d h : ℕ) : Loan Slot := ⟨.w83,((801543976648704*r+12956790458801746)/1,801543976648704*d/1),h+66,false⟩
private def t249 (r d h : ℕ) : Loan Slot := ⟨.w57,((5066549580791808*r+81899712529709805)/1,5066549580791808*d/1),h+75,true⟩
private def t250 (r d h : ℕ) : Loan Slot := ⟨.w22,((7213895789838336*r+116611114129215715)/1,7213895789838336*d/1),h+65,false⟩
private def t251 (r d h : ℕ) : Loan Slot := ⟨.w398,((4503599627370496*r+72799744470853158)/1,4503599627370496*d/1),h+80,true⟩
private def t252 (r d h : ℕ) : Loan Slot := ⟨.w143,((14843406974976*r+239940564051884)/1,14843406974976*d/1),h+76,true⟩
private def t253 (r d h : ℕ) : Loan Slot := ⟨.w48,((1266637395197952*r+20474928132427450)/1,1266637395197952*d/1),h+74,false⟩
private def t254 (r d h : ℕ) : Loan Slot := ⟨.w20,((91197892454252544*r+1474194825534776486)/1,91197892454252544*d/1),h+76,false⟩
private def t255 (r d h : ℕ) : Loan Slot := ⟨.w2379,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+76,false⟩
private def t256 (r d h : ℕ) : Loan Slot := ⟨.w3794,((412316860416*r+6665015668107)/1,412316860416*d/1),h+71,false⟩
private def t257 (r d h : ℕ) : Loan Slot := ⟨.w9,((29686813949952*r+479881128103768)/1,29686813949952*d/1),h+67,false⟩
private def t258 (r d h : ℕ) : Loan Slot := ⟨.w4191,((4398046511104*r+71093500459817)/1,4398046511104*d/1),h+78,true⟩
private def t259 (r d h : ℕ) : Loan Slot := ⟨.w9,((27021597764222976*r+436798466825118957)/1,27021597764222976*d/1),h+80,false⟩
private def t260 (r d h : ℕ) : Loan Slot := ⟨.w48,((30399297484750848*r+491398275178258825)/1,30399297484750848*d/1),h+77,false⟩
private def t261 (r d h : ℕ) : Loan Slot := ⟨.w34,((844424930131968*r+13649952088284966)/1,844424930131968*d/1),h+77,false⟩
private def t262 (r d h : ℕ) : Loan Slot := ⟨.w252,((844424930131968*r+13649952088284966)/1,844424930131968*d/1),h+79,true⟩
private def t263 (r d h : ℕ) : Loan Slot := ⟨.w0,((15199648742375424*r+245699137589129402)/1,15199648742375424*d/1),h+74,false⟩
private def t264 (r d h : ℕ) : Loan Slot := ⟨.w86,((3799912185593856*r+61424784397282353)/1,3799912185593856*d/1),h+74,false⟩
private def t265 (r d h : ℕ) : Loan Slot := ⟨.w9,((45598946227126272*r+737097412767388239)/1,45598946227126272*d/1),h+76,false⟩
private def t266 (r d h : ℕ) : Loan Slot := ⟨.w91,((140737488355328*r+2274992014714161)/1,140737488355328*d/1),h+73,false⟩
private def t267 (r d h : ℕ) : Loan Slot := ⟨.w918,((1068725302198272*r+17275720611735662)/1,1068725302198272*d/1),h+73,false⟩
private def t268 (r d h : ℕ) : Loan Slot := ⟨.w14,((10133099161583616*r+163799425059419608)/1,10133099161583616*d/1),h+78,false⟩
private def t269 (r d h : ℕ) : Loan Slot := ⟨.w4295,((237494511599616*r+3839049024830147)/1,237494511599616*d/1),h+73,true⟩
private def t270 (r d h : ℕ) : Loan Slot := ⟨.w1283,((1565515579392*r+25306231364847)/1,1565515579392*d/1),h+63,false⟩
private def t271 (r d h : ℕ) : Loan Slot := ⟨.w0,((136796838681378816*r+2211292238302164669)/1,136796838681378816*d/1),h+74,true⟩
private def t272 (r d h : ℕ) : Loan Slot := ⟨.w336,((281474976710656*r+4549984029428322)/1,281474976710656*d/1),h+79,false⟩
private def t273 (r d h : ℕ) : Loan Slot := ⟨.w87,((34199209670344704*r+552823059575541207)/1,34199209670344704*d/1),h+74,false⟩
private def t274 (r d h : ℕ) : Loan Slot := ⟨.w83,((7599824371187712*r+122849568794564706)/1,7599824371187712*d/1),h+74,true⟩
private def t275 (r d h : ℕ) : Loan Slot := ⟨.w2297,((8916100448256*r+144126895820106)/1,8916100448256*d/1),h+58,false⟩
private def t276 (r d h : ℕ) : Loan Slot := ⟨.w48,((20266198323167232*r+327598850118839208)/1,20266198323167232*d/1),h+78,false⟩
private def t277 (r d h : ℕ) : Loan Slot := ⟨.w60,((34199209670344704*r+552823059575541180)/1,34199209670344704*d/1),h+73,false⟩
private def t278 (r d h : ℕ) : Loan Slot := ⟨.w48,((3206175906594816*r+51827161835206985)/1,3206175906594816*d/1),h+69,false⟩
private def t279 (r d h : ℕ) : Loan Slot := ⟨.w61,((4503599627370496*r+72799744470853159)/1,4503599627370496*d/1),h+81,false⟩
private def t280 (r d h : ℕ) : Loan Slot := ⟨.w22,((13695130288521216*r+221378911979682964)/1,13695130288521216*d/1),h+58,false⟩
private def t281 (r d h : ℕ) : Loan Slot := ⟨.w54,((17099604835172352*r+276411529787770590)/1,17099604835172352*d/1),h+73,false⟩
private def t282 (r d h : ℕ) : Loan Slot := ⟨.w57,((17099604835172352*r+276411529787770590)/1,17099604835172352*d/1),h+72,true⟩
private def t283 (r d h : ℕ) : Loan Slot := ⟨.w57,((27021597764222976*r+436798466825118957)/1,27021597764222976*d/1),h+79,false⟩
private def t284 (r d h : ℕ) : Loan Slot := ⟨.w92,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+74,false⟩
private def t285 (r d h : ℕ) : Loan Slot := ⟨.w3,((801543976648704*r+12956790458801746)/1,801543976648704*d/1),h+69,false⟩
private def t286 (r d h : ℕ) : Loan Slot := ⟨.w371,((4503599627370496*r+72799744470853159)/1,4503599627370496*d/1),h+77,true⟩
private def t287 (r d h : ℕ) : Loan Slot := ⟨.w585,((633318697598976*r+10237464066213725)/1,633318697598976*d/1),h+68,true⟩
private def t288 (r d h : ℕ) : Loan Slot := ⟨.w11175,((19791209299968*r+319920752069178)/1,19791209299968*d/1),h+76,false⟩
private def t289 (r d h : ℕ) : Loan Slot := ⟨.w1292,((7044820107264*r+113878041141812)/1,7044820107264*d/1),h+52,true⟩
private def t290 (r d h : ℕ) : Loan Slot := ⟨.w9,((6755399441055744*r+109199616706279738)/1,6755399441055744*d/1),h+78,false⟩
private def t291 (r d h : ℕ) : Loan Slot := ⟨.w87,((54043195528445952*r+873596933650237906)/1,54043195528445952*d/1),h+81,false⟩
private def t292 (r d h : ℕ) : Loan Slot := ⟨.w0,((4274901208793088*r+69102882446942646)/1,4274901208793088*d/1),h+69,true⟩
private def t293 (r d h : ℕ) : Loan Slot := ⟨.w0,((64925062108545024*r+1049500027162941458)/1,64925062108545024*d/1),h+65,true⟩
private def t294 (r d h : ℕ) : Loan Slot := ⟨.w57,((12173449145352192*r+196781255093051523)/1,12173449145352192*d/1),h+62,false⟩
private def t295 (r d h : ℕ) : Loan Slot := ⟨.w57,((1202315964973056*r+19435185688202619)/1,1202315964973056*d/1),h+65,false⟩
private def t296 (r d h : ℕ) : Loan Slot := ⟨.w1776,((18014398509481984*r+291198977883412637)/1,18014398509481984*d/1),h+76,false⟩
private def t297 (r d h : ℕ) : Loan Slot := ⟨.w27,((400771988324352*r+6478395229400873)/1,400771988324352*d/1),h+68,false⟩
private def t298 (r d h : ℕ) : Loan Slot := ⟨.w2943,((618475290624*r+9997523502161)/1,618475290624*d/1),h+75,false⟩
private def t299 (r d h : ℕ) : Loan Slot := ⟨.w3766,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+78,true⟩
private def t300 (r d h : ℕ) : Loan Slot := ⟨.w11176,((3962711310336*r+64056398142269)/1,3962711310336*d/1),h+59,false⟩
private def t301 (r d h : ℕ) : Loan Slot := ⟨.w11177,((3962711310336*r+64056398142269)/1,3962711310336*d/1),h+60,false⟩
private def t302 (r d h : ℕ) : Loan Slot := ⟨.w11178,((3962711310336*r+64056398142269)/1,3962711310336*d/1),h+59,false⟩
private def t303 (r d h : ℕ) : Loan Slot := ⟨.w2671,((3962711310336*r+64056398142269)/1,3962711310336*d/1),h+59,false⟩
private def t304 (r d h : ℕ) : Loan Slot := ⟨.w108,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+74,true⟩
private def t305 (r d h : ℕ) : Loan Slot := ⟨.w1452,((316659348799488*r+5118732033106862)/1,316659348799488*d/1),h+71,true⟩
private def t306 (r d h : ℕ) : Loan Slot := ⟨.w3897,((316659348799488*r+5118732033106862)/1,316659348799488*d/1),h+70,true⟩
private def t307 (r d h : ℕ) : Loan Slot := ⟨.w25,((316659348799488*r+5118732033106862)/1,316659348799488*d/1),h+77,true⟩
private def t308 (r d h : ℕ) : Loan Slot := ⟨.w150,((84537841287168*r+1366536493701746)/1,84537841287168*d/1),h+67,false⟩
private def t309 (r d h : ℕ) : Loan Slot := ⟨.w7168,((84537841287168*r+1366536493701746)/1,84537841287168*d/1),h+66,false⟩
private def t310 (r d h : ℕ) : Loan Slot := ⟨.w214,((8796093022208*r+142187000919635)/1,8796093022208*d/1),h+73,false⟩
private def t311 (r d h : ℕ) : Loan Slot := ⟨.w86,((7599824371187712*r+122849568794564703)/1,7599824371187712*d/1),h+75,false⟩
private def t312 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+873596933650237852)/1,54043195528445952*d/1),h+81,false⟩
private def t313 (r d h : ℕ) : Loan Slot := ⟨.w473,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+79,false⟩
private def t314 (r d h : ℕ) : Loan Slot := ⟨.w22,((182395784908505088*r+2948389651069552922)/1,182395784908505088*d/1),h+76,true⟩
private def t315 (r d h : ℕ) : Loan Slot := ⟨.w186,((450868486864896*r+7288194633075982)/1,450868486864896*d/1),h+58,false⟩
private def t316 (r d h : ℕ) : Loan Slot := ⟨.w1713,((2404631929946112*r+38870371376405239)/1,2404631929946112*d/1),h+65,false⟩
private def t317 (r d h : ℕ) : Loan Slot := ⟨.w9,((13510798882111488*r+218399233412559442)/1,13510798882111488*d/1),h+79,false⟩
private def t318 (r d h : ℕ) : Loan Slot := ⟨.w9,((54043195528445952*r+873596933650237893)/1,54043195528445952*d/1),h+81,true⟩
private def t319 (r d h : ℕ) : Loan Slot := ⟨.w87,((15199648742375424*r+245699137589129407)/1,15199648742375424*d/1),h+76,false⟩
private def t320 (r d h : ℕ) : Loan Slot := ⟨.w206,((5699868278390784*r+92137176595923527)/1,5699868278390784*d/1),h+74,true⟩
private def t321 (r d h : ℕ) : Loan Slot := ⟨.w37,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+76,false⟩
private def t322 (r d h : ℕ) : Loan Slot := ⟨.w2886,((52776558133248*r+853122005517810)/1,52776558133248*d/1),h+74,false⟩
private def t323 (r d h : ℕ) : Loan Slot := ⟨.w82,((9007199254740992*r+145599488941706318)/1,9007199254740992*d/1),h+80,true⟩
private def t324 (r d h : ℕ) : Loan Slot := ⟨.w354,((20542695432781824*r+332068367969524446)/1,20542695432781824*d/1),h+59,false⟩
private def t325 (r d h : ℕ) : Loan Slot := ⟨.w427,((1424967069597696*r+23034294148980882)/1,1424967069597696*d/1),h+71,false⟩
private def t326 (r d h : ℕ) : Loan Slot := ⟨.w82,((19237055439568896*r+310962971011241914)/1,19237055439568896*d/1),h+70,true⟩
private def t327 (r d h : ℕ) : Loan Slot := ⟨.w555,((135413275557888*r+2188927230267861)/1,135413275557888*d/1),h+47,true⟩
private def t328 (r d h : ℕ) : Loan Slot := ⟨.w206,((2137450604396544*r+34551441223471323)/1,2137450604396544*d/1),h+71,true⟩
private def t329 (r d h : ℕ) : Loan Slot := ⟨.w222,((1266637395197952*r+20474928132427451)/1,1266637395197952*d/1),h+72,false⟩
private def t330 (r d h : ℕ) : Loan Slot := ⟨.w22,((6755399441055744*r+109199616706279738)/1,6755399441055744*d/1),h+76,false⟩
private def t331 (r d h : ℕ) : Loan Slot := ⟨.w9,((2849934139195392*r+46068588297961767)/1,2849934139195392*d/1),h+72,false⟩
private def t332 (r d h : ℕ) : Loan Slot := ⟨.w37,((1141260857376768*r+18448242664973580)/1,1141260857376768*d/1),h+63,false⟩
private def t333 (r d h : ℕ) : Loan Slot := ⟨.w60,((81064793292668928*r+1310395400475356872)/1,81064793292668928*d/1),h+79,false⟩
private def t334 (r d h : ℕ) : Loan Slot := ⟨.w60,((43283374739030016*r+699666684775294305)/1,43283374739030016*d/1),h+67,false⟩
private def t335 (r d h : ℕ) : Loan Slot := ⟨.w11179,((1649267441664*r+26660062672431)/1,1649267441664*d/1),h+80,false⟩
private def t336 (r d h : ℕ) : Loan Slot := ⟨.w48,((54043195528445952*r+873596933650237897)/1,54043195528445952*d/1),h+81,true⟩
private def t337 (r d h : ℕ) : Loan Slot := ⟨.w2133,((5066549580791808*r+81899712529709804)/1,5066549580791808*d/1),h+79,false⟩
private def t338 (r d h : ℕ) : Loan Slot := ⟨.w34,((7599824371187712*r+122849568794564701)/1,7599824371187712*d/1),h+77,false⟩
private def t339 (r d h : ℕ) : Loan Slot := ⟨.w94,((474989023199232*r+7678098049660293)/1,474989023199232*d/1),h+77,false⟩
private def t340 (r d h : ℕ) : Loan Slot := ⟨.w14,((19237055439568896*r+310962971011241906)/1,19237055439568896*d/1),h+71,true⟩
private def t341 (r d h : ℕ) : Loan Slot := ⟨.w3,((844424930131968*r+13649952088284967)/1,844424930131968*d/1),h+77,false⟩
private def t342 (r d h : ℕ) : Loan Slot := ⟨.w0,((12173449145352192*r+196781255093051523)/1,12173449145352192*d/1),h+61,true⟩
private def t343 (r d h : ℕ) : Loan Slot := ⟨.w302,((118747255799808*r+1919524512415073)/1,118747255799808*d/1),h+74,true⟩
private def t344 (r d h : ℕ) : Loan Slot := ⟨.w120,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+77,true⟩
private def t345 (r d h : ℕ) : Loan Slot := ⟨.w3,((2137450604396544*r+34551441223471324)/1,2137450604396544*d/1),h+72,true⟩
private def t346 (r d h : ℕ) : Loan Slot := ⟨.w20,((108086391056891904*r+1747193867300475824)/1,108086391056891904*d/1),h+81,false⟩
private def t347 (r d h : ℕ) : Loan Slot := ⟨.w174,((60798594969501696*r+982796550356517653)/1,60798594969501696*d/1),h+73,false⟩
private def t348 (r d h : ℕ) : Loan Slot := ⟨.w9,((18014398509481984*r+291198977883412639)/1,18014398509481984*d/1),h+81,false⟩
private def t349 (r d h : ℕ) : Loan Slot := ⟨.w91,((11399736556781568*r+184274353191847060)/1,11399736556781568*d/1),h+73,false⟩
private def t350 (r d h : ℕ) : Loan Slot := ⟨.w20,((12824703626379264*r+207308647340827942)/1,12824703626379264*d/1),h+70,false⟩
private def t351 (r d h : ℕ) : Loan Slot := ⟨.w48,((30399297484750848*r+491398275178258826)/1,30399297484750848*d/1),h+77,false⟩
private def t352 (r d h : ℕ) : Loan Slot := ⟨.w57,((60798594969501696*r+982796550356517654)/1,60798594969501696*d/1),h+77,false⟩
private def t353 (r d h : ℕ) : Loan Slot := ⟨.w206,((8549802417586176*r+138205764893885294)/1,8549802417586176*d/1),h+73,true⟩
private def t354 (r d h : ℕ) : Loan Slot := ⟨.w6813,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+76,true⟩
private def t355 (r d h : ℕ) : Loan Slot := ⟨.w9,((18014398509481984*r+291198977883412638)/1,18014398509481984*d/1),h+81,false⟩
private def t356 (r d h : ℕ) : Loan Slot := ⟨.w186,((20266198323167232*r+327598850118839224)/1,20266198323167232*d/1),h+73,true⟩
private def t357 (r d h : ℕ) : Loan Slot := ⟨.w337,((2251799813685248*r+36399872235426579)/1,2251799813685248*d/1),h+79,false⟩
private def t358 (r d h : ℕ) : Loan Slot := ⟨.w427,((5066549580791808*r+81899712529709804)/1,5066549580791808*d/1),h+76,false⟩
private def t359 (r d h : ℕ) : Loan Slot := ⟨.w9,((27021597764222976*r+436798466825118958)/1,27021597764222976*d/1),h+80,false⟩
private def t360 (r d h : ℕ) : Loan Slot := ⟨.w11180,((7925422620672*r+128112796284538)/1,7925422620672*d/1),h+57,false⟩
private def t361 (r d h : ℕ) : Loan Slot := ⟨.w87,((9007199254740992*r+145599488941706319)/1,9007199254740992*d/1),h+80,false⟩
private def t362 (r d h : ℕ) : Loan Slot := ⟨.w174,((182395784908505088*r+2948389651069552969)/1,182395784908505088*d/1),h+73,false⟩
private def t363 (r d h : ℕ) : Loan Slot := ⟨.w427,((17332899271409664*r+280182685474286250)/1,17332899271409664*d/1),h+54,false⟩
private def t364 (r d h : ℕ) : Loan Slot := ⟨.w60,((32462531054272512*r+524750013581470728)/1,32462531054272512*d/1),h+65,false⟩
private def t365 (r d h : ℕ) : Loan Slot := ⟨.w22,((7599824371187712*r+122849568794564687)/1,7599824371187712*d/1),h+73,true⟩
private def t366 (r d h : ℕ) : Loan Slot := ⟨.w86,((34199209670344704*r+552823059575541179)/1,34199209670344704*d/1),h+74,false⟩
private def t367 (r d h : ℕ) : Loan Slot := ⟨.w641,((474989023199232*r+7678098049660294)/1,474989023199232*d/1),h+75,false⟩
private def t368 (r d h : ℕ) : Loan Slot := ⟨.w61,((2251799813685248*r+36399872235426579)/1,2251799813685248*d/1),h+80,false⟩
private def t369 (r d h : ℕ) : Loan Slot := ⟨.w3897,((422212465065984*r+6824976044142483)/1,422212465065984*d/1),h+72,false⟩
private def t370 (r d h : ℕ) : Loan Slot := ⟨.w1452,((133590662774784*r+2159465076466957)/1,133590662774784*d/1),h+65,false⟩
private def t371 (r d h : ℕ) : Loan Slot := ⟨.w500,((105553116266496*r+1706244011035620)/1,105553116266496*d/1),h+77,false⟩
private def t372 (r d h : ℕ) : Loan Slot := ⟨.w91,((81064793292668928*r+1310395400475356874)/1,81064793292668928*d/1),h+79,false⟩
private def t373 (r d h : ℕ) : Loan Slot := ⟨.w22,((18014398509481984*r+291198977883412643)/1,18014398509481984*d/1),h+79,true⟩
private def t374 (r d h : ℕ) : Loan Slot := ⟨.w9,((1125899906842624*r+18199936117713290)/1,1125899906842624*d/1),h+77,false⟩
private def t375 (r d h : ℕ) : Loan Slot := ⟨.w27,((140737488355328*r+2274992014714161)/1,140737488355328*d/1),h+76,false⟩
private def t376 (r d h : ℕ) : Loan Slot := ⟨.w9,((1014454095446016*r+16398437924420959)/1,1014454095446016*d/1),h+61,true⟩
private def t377 (r d h : ℕ) : Loan Slot := ⟨.w1344,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+73,true⟩
private def t378 (r d h : ℕ) : Loan Slot := ⟨.w22,((44530220924928*r+719821692155652)/1,44530220924928*d/1),h+64,true⟩
private def t379 (r d h : ℕ) : Loan Slot := ⟨.w86,((5066549580791808*r+81899712529709799)/1,5066549580791808*d/1),h+76,false⟩
private def t380 (r d h : ℕ) : Loan Slot := ⟨.w195,((79164837199872*r+1279683008276715)/1,79164837199872*d/1),h+75,false⟩
private def t381 (r d h : ℕ) : Loan Slot := ⟨.w82,((190210142896128*r+3074707110828930)/1,190210142896128*d/1),h+57,false⟩
private def t382 (r d h : ℕ) : Loan Slot := ⟨.w14,((4274901208793088*r+69102882446942647)/1,4274901208793088*d/1),h+72,false⟩
private def t383 (r d h : ℕ) : Loan Slot := ⟨.w60,((5699868278390784*r+92137176595923528)/1,5699868278390784*d/1),h+72,false⟩
private def t384 (r d h : ℕ) : Loan Slot := ⟨.w0,((28855583159353344*r+466444456516862870)/1,28855583159353344*d/1),h+67,true⟩
private def t385 (r d h : ℕ) : Loan Slot := ⟨.w9,((5410421842378752*r+87458335596911788)/1,5410421842378752*d/1),h+65,false⟩
private def t386 (r d h : ℕ) : Loan Slot := ⟨.w57,((587068342272*r+9489836761817)/1,587068342272*d/1),h+54,false⟩
private def t387 (r d h : ℕ) : Loan Slot := ⟨.w219,((422212465065984*r+6824976044142482)/1,422212465065984*d/1),h+78,true⟩
private def t388 (r d h : ℕ) : Loan Slot := ⟨.w113,((15251194969974*r+246532371559308)/1,15251194969974*d/1),h+38,false⟩
private def t389 (r d h : ℕ) : Loan Slot := ⟨.w48,((51298814505517056*r+829234589363311767)/1,51298814505517056*d/1),h+73,false⟩
private def t390 (r d h : ℕ) : Loan Slot := ⟨.w582,((79164837199872*r+1279683008276715)/1,79164837199872*d/1),h+77,false⟩
private def t391 (r d h : ℕ) : Loan Slot := ⟨.w98,((200385994162176*r+3239197614700436)/1,200385994162176*d/1),h+67,false⟩
private def t392 (r d h : ℕ) : Loan Slot := ⟨.w20,((20266198323167232*r+327598850118839216)/1,20266198323167232*d/1),h+77,false⟩
private def t393 (r d h : ℕ) : Loan Slot := ⟨.w0,((30399297484750848*r+491398275178258823)/1,30399297484750848*d/1),h+75,true⟩
private def t394 (r d h : ℕ) : Loan Slot := ⟨.w3,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+69,true⟩
private def t395 (r d h : ℕ) : Loan Slot := ⟨.w585,((54043195528445952*r+873596933650237906)/1,54043195528445952*d/1),h+76,false⟩
private def t396 (r d h : ℕ) : Loan Slot := ⟨.w60,((17099604835172352*r+276411529787770590)/1,17099604835172352*d/1),h+72,false⟩
private def t397 (r d h : ℕ) : Loan Slot := ⟨.w25,((7625597484987*r+123266185779653)/2,7625597484987*d/2),h+31,false⟩
private def t398 (r d h : ℕ) : Loan Slot := ⟨.w11181,((7625597484987*r+123266185779653)/2,7625597484987*d/2),h+30,true⟩
private def t399 (r d h : ℕ) : Loan Slot := ⟨.w3897,((7625597484987*r+123266185779653)/2,7625597484987*d/2),h+24,false⟩
private def t400 (r d h : ℕ) : Loan Slot := ⟨.w1452,((7625597484987*r+123266185779653)/2,7625597484987*d/2),h+25,false⟩
private def t401 (r d h : ℕ) : Loan Slot := ⟨.w14,((2251799813685248*r+36399872235426579)/1,2251799813685248*d/1),h+79,false⟩
private def t402 (r d h : ℕ) : Loan Slot := ⟨.w246,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+73,false⟩
private def t403 (r d h : ℕ) : Loan Slot := ⟨.w3054,((15850845241344*r+256225592569077)/1,15850845241344*d/1),h+65,false⟩
private def t404 (r d h : ℕ) : Loan Slot := ⟨.w61,((901736973729792*r+14576389266151964)/1,901736973729792*d/1),h+66,true⟩
private def t405 (r d h : ℕ) : Loan Slot := ⟨.w87,((10133099161583616*r+163799425059419608)/1,10133099161583616*d/1),h+77,true⟩
private def t406 (r d h : ℕ) : Loan Slot := ⟨.w1344,((1014454095446016*r+16398437924420960)/1,1014454095446016*d/1),h+64,true⟩
private def t407 (r d h : ℕ) : Loan Slot := ⟨.w219,((1014454095446016*r+16398437924420960)/1,1014454095446016*d/1),h+65,true⟩
private def t408 (r d h : ℕ) : Loan Slot := ⟨.w11182,((695784701952*r+11247213939932)/1,695784701952*d/1),h+69,false⟩
private def t409 (r d h : ℕ) : Loan Slot := ⟨.w9,((6755399441055744*r+109199616706279739)/1,6755399441055744*d/1),h+78,false⟩
private def t410 (r d h : ℕ) : Loan Slot := ⟨.w9,((949978046398464*r+15356196099320588)/1,949978046398464*d/1),h+72,false⟩
private def t411 (r d h : ℕ) : Loan Slot := ⟨.w82,((20266198323167232*r+327598850118839212)/1,20266198323167232*d/1),h+78,true⟩
private def t412 (r d h : ℕ) : Loan Slot := ⟨.w6605,((206158430208*r+3332507834053)/1,206158430208*d/1),h+79,false⟩
private def t413 (r d h : ℕ) : Loan Slot := ⟨.w3266,((7925422620672*r+128112796284538)/1,7925422620672*d/1),h+61,false⟩
private def t414 (r d h : ℕ) : Loan Slot := ⟨.w502,((39582418599936*r+639841504138357)/1,39582418599936*d/1),h+75,false⟩
private def t415 (r d h : ℕ) : Loan Slot := ⟨.w20,((1266637395197952*r+20474928132427450)/1,1266637395197952*d/1),h+73,false⟩
private def t416 (r d h : ℕ) : Loan Slot := ⟨.w3,((1521681143169024*r+24597656886631440)/1,1521681143169024*d/1),h+62,false⟩
private def t417 (r d h : ℕ) : Loan Slot := ⟨.w3,((3377699720527872*r+54599808353139869)/1,3377699720527872*d/1),h+79,false⟩
private def t418 (r d h : ℕ) : Loan Slot := ⟨.w108,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+75,false⟩
private def t419 (r d h : ℕ) : Loan Slot := ⟨.w2271,((712483534798848*r+11517147074490441)/1,712483534798848*d/1),h+68,false⟩
private def t420 (r d h : ℕ) : Loan Slot := ⟨.w321,((1352605460594688*r+21864583899227947)/1,1352605460594688*d/1),h+62,false⟩
private def t421 (r d h : ℕ) : Loan Slot := ⟨.w170,((169075682574336*r+2733072987403493)/1,169075682574336*d/1),h+63,false⟩
private def t422 (r d h : ℕ) : Loan Slot := ⟨.w87,((3799912185593856*r+61424784397282352)/1,3799912185593856*d/1),h+74,false⟩
private def t423 (r d h : ℕ) : Loan Slot := ⟨.w83,((68398419340689408*r+1105646119151082358)/1,68398419340689408*d/1),h+74,false⟩
private def t424 (r d h : ℕ) : Loan Slot := ⟨.w337,((855945643032576*r+13836181998730185)/1,855945643032576*d/1),h+57,false⟩
private def t425 (r d h : ℕ) : Loan Slot := ⟨.w0,((11399736556781568*r+184274353191847054)/1,11399736556781568*d/1),h+72,true⟩
private def t426 (r d h : ℕ) : Loan Slot := ⟨.w713,((1803473947459584*r+29152778532303929)/1,1803473947459584*d/1),h+66,false⟩
private def t427 (r d h : ℕ) : Loan Slot := ⟨.w1982,((158329674399744*r+2559366016553431)/1,158329674399744*d/1),h+78,false⟩
private def t428 (r d h : ℕ) : Loan Slot := ⟨.w4543,((11132555231232*r+179955423038913)/1,11132555231232*d/1),h+74,false⟩
private def t429 (r d h : ℕ) : Loan Slot := ⟨.w34,((8115632763568128*r+131187503395367682)/1,8115632763568128*d/1),h+66,false⟩
private def t430 (r d h : ℕ) : Loan Slot := ⟨.w787,((9895604649984*r+159960376034589)/1,9895604649984*d/1),h+75,true⟩
private def t431 (r d h : ℕ) : Loan Slot := ⟨.w152,((9895604649984*r+159960376034589)/1,9895604649984*d/1),h+74,true⟩
private def t432 (r d h : ℕ) : Loan Slot := ⟨.w21,((59373627899904*r+959762256207536)/1,59373627899904*d/1),h+76,false⟩
private def t433 (r d h : ℕ) : Loan Slot := ⟨.w34,((7213895789838336*r+116611114129215717)/1,7213895789838336*d/1),h+69,false⟩
private def t434 (r d h : ℕ) : Loan Slot := ⟨.w0,((20542695432781824*r+332068367969524445)/1,20542695432781824*d/1),h+57,true⟩
private def t435 (r d h : ℕ) : Loan Slot := ⟨.w1713,((2533274790395904*r+40949856264854902)/1,2533274790395904*d/1),h+73,true⟩
private def t436 (r d h : ℕ) : Loan Slot := ⟨.w60,((5410421842378752*r+87458335596911788)/1,5410421842378752*d/1),h+64,false⟩
private def t437 (r d h : ℕ) : Loan Slot := ⟨.w93,((5066549580791808*r+81899712529709804)/1,5066549580791808*d/1),h+74,false⟩
private def t438 (r d h : ℕ) : Loan Slot := ⟨.w91,((6755399441055744*r+109199616706279737)/1,6755399441055744*d/1),h+77,false⟩
private def t439 (r d h : ℕ) : Loan Slot := ⟨.w5672,((90275517038592*r+1459284820178574)/1,90275517038592*d/1),h+53,true⟩
private def t440 (r d h : ℕ) : Loan Slot := ⟨.w48,((633318697598976*r+10237464066213723)/1,633318697598976*d/1),h+73,false⟩
private def t441 (r d h : ℕ) : Loan Slot := ⟨.w585,((7599824371187712*r+122849568794564707)/1,7599824371187712*d/1),h+70,false⟩
private def t442 (r d h : ℕ) : Loan Slot := ⟨.w54,((2251799813685248*r+36399872235426579)/1,2251799813685248*d/1),h+78,false⟩
private def t443 (r d h : ℕ) : Loan Slot := ⟨.w22,((200385994162176*r+3239197614700436)/1,200385994162176*d/1),h+63,true⟩
private def t444 (r d h : ℕ) : Loan Slot := ⟨.w57,((11399736556781568*r+184274353191847060)/1,11399736556781568*d/1),h+73,false⟩
private def t445 (r d h : ℕ) : Loan Slot := ⟨.w1713,((178120883699712*r+2879286768622610)/1,178120883699712*d/1),h+66,false⟩
private def t446 (r d h : ℕ) : Loan Slot := ⟨.w54,((17099604835172352*r+276411529787770589)/1,17099604835172352*d/1),h+73,false⟩
private def t447 (r d h : ℕ) : Loan Slot := ⟨.w82,((20266198323167232*r+327598850118839216)/1,20266198323167232*d/1),h+78,false⟩
private def t448 (r d h : ℕ) : Loan Slot := ⟨.w199,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+77,false⟩
private def t449 (r d h : ℕ) : Loan Slot := ⟨.w22,((216172782113783808*r+3494387734600951650)/1,216172782113783808*d/1),h+81,true⟩
private def t450 (r d h : ℕ) : Loan Slot := ⟨.w87,((18014398509481984*r+291198977883412637)/1,18014398509481984*d/1),h+81,true⟩
private def t451 (r d h : ℕ) : Loan Slot := ⟨.w54,((36028797018963968*r+582397955766825274)/1,36028797018963968*d/1),h+82,false⟩
private def t452 (r d h : ℕ) : Loan Slot := ⟨.w170,((450868486864896*r+7288194633075982)/1,450868486864896*d/1),h+66,false⟩
private def t453 (r d h : ℕ) : Loan Slot := ⟨.w91,((6412351813189632*r+103654323670413971)/1,6412351813189632*d/1),h+69,false⟩
private def t454 (r d h : ℕ) : Loan Slot := ⟨.w86,((5135673858195456*r+83017091992381111)/1,5135673858195456*d/1),h+57,false⟩
private def t455 (r d h : ℕ) : Loan Slot := ⟨.w321,((3206175906594816*r+51827161835206985)/1,3206175906594816*d/1),h+68,false⟩
private def t456 (r d h : ℕ) : Loan Slot := ⟨.w186,((801543976648704*r+12956790458801746)/1,801543976648704*d/1),h+62,true⟩
private def t457 (r d h : ℕ) : Loan Slot := ⟨.w86,((54043195528445952*r+873596933650237918)/1,54043195528445952*d/1),h+81,false⟩
private def t458 (r d h : ℕ) : Loan Slot := ⟨.w22,((10133099161583616*r+163799425059419611)/1,10133099161583616*d/1),h+75,true⟩
private def t459 (r d h : ℕ) : Loan Slot := ⟨.w22,((1266637395197952*r+20474928132427451)/1,1266637395197952*d/1),h+72,true⟩
private def t460 (r d h : ℕ) : Loan Slot := ⟨.w22,((81064793292668928*r+1310395400475356898)/1,81064793292668928*d/1),h+78,false⟩
private def t461 (r d h : ℕ) : Loan Slot := ⟨.w713,((4809263859892224*r+77740742752810478)/1,4809263859892224*d/1),h+69,true⟩
private def t462 (r d h : ℕ) : Loan Slot := ⟨.w499,((2282521714753536*r+36896485329947160)/1,2282521714753536*d/1),h+62,true⟩
private def t463 (r d h : ℕ) : Loan Slot := ⟨.w60,((8549802417586176*r+138205764893885298)/1,8549802417586176*d/1),h+71,false⟩
private def t464 (r d h : ℕ) : Loan Slot := ⟨.w86,((25649407252758528*r+414617294681655886)/1,25649407252758528*d/1),h+72,false⟩
private def t465 (r d h : ℕ) : Loan Slot := ⟨.w71,((39582418599936*r+639841504138357)/1,39582418599936*d/1),h+74,false⟩
private def t466 (r d h : ℕ) : Loan Slot := ⟨.w0,((216172782113783808*r+3494387734600951702)/1,216172782113783808*d/1),h+81,true⟩
private def t467 (r d h : ℕ) : Loan Slot := ⟨.w37,((1068725302198272*r+17275720611735661)/1,1068725302198272*d/1),h+74,true⟩
private def t468 (r d h : ℕ) : Loan Slot := ⟨.w9,((5066549580791808*r+81899712529709802)/1,5066549580791808*d/1),h+76,true⟩
private def t469 (r d h : ℕ) : Loan Slot := ⟨.w354,((14427791579676672*r+233222228258431434)/1,14427791579676672*d/1),h+68,false⟩
private def t470 (r d h : ℕ) : Loan Slot := ⟨.w0,((641959232274432*r+10377136499047638)/1,641959232274432*d/1),h+52,true⟩
private def t471 (r d h : ℕ) : Loan Slot := ⟨.w0,((136796838681378816*r+2211292238302164698)/1,136796838681378816*d/1),h+74,true⟩
private def t472 (r d h : ℕ) : Loan Slot := ⟨.w9,((38474110879137792*r+621925942022483820)/1,38474110879137792*d/1),h+71,false⟩
private def t473 (r d h : ℕ) : Loan Slot := ⟨.w398,((1014454095446016*r+16398437924420960)/1,1014454095446016*d/1),h+62,true⟩
private def t474 (r d h : ℕ) : Loan Slot := ⟨.w9,((2137450604396544*r+34551441223471324)/1,2137450604396544*d/1),h+70,true⟩
private def t475 (r d h : ℕ) : Loan Slot := ⟨.w9,((100192997081088*r+1619598807350218)/1,100192997081088*d/1),h+64,false⟩
private def t476 (r d h : ℕ) : Loan Slot := ⟨.w92,((5699868278390784*r+92137176595923526)/1,5699868278390784*d/1),h+75,false⟩
private def t477 (r d h : ℕ) : Loan Slot := ⟨.w9,((5699868278390784*r+92137176595923526)/1,5699868278390784*d/1),h+73,false⟩
private def t478 (r d h : ℕ) : Loan Slot := ⟨.w87,((1899956092796928*r+30712392198641175)/1,1899956092796928*d/1),h+73,false⟩
private def t479 (r d h : ℕ) : Loan Slot := ⟨.w11183,((267181325549568*r+4318930152933915)/1,267181325549568*d/1),h+68,false⟩
private def t480 (r d h : ℕ) : Loan Slot := ⟨.w170,((1803473947459584*r+29152778532303929)/1,1803473947459584*d/1),h+68,true⟩
private def t481 (r d h : ℕ) : Loan Slot := ⟨.w585,((1266637395197952*r+20474928132427451)/1,1266637395197952*d/1),h+69,false⟩
private def t482 (r d h : ℕ) : Loan Slot := ⟨.w0,((17099604835172352*r+276411529787770586)/1,17099604835172352*d/1),h+71,true⟩
private def t483 (r d h : ℕ) : Loan Slot := ⟨.w6964,((26388279066624*r+426561002758905)/1,26388279066624*d/1),h+79,true⟩
private def t484 (r d h : ℕ) : Loan Slot := ⟨.w682,((203119913336832*r+3283390845401792)/1,203119913336832*d/1),h+51,false⟩
private def t485 (r d h : ℕ) : Loan Slot := ⟨.w997,((1266637395197952*r+20474928132427451)/1,1266637395197952*d/1),h+79,false⟩
private def t486 (r d h : ℕ) : Loan Slot := ⟨.w298,((89060441849856*r+1439643384311305)/1,89060441849856*d/1),h+74,false⟩
private def t487 (r d h : ℕ) : Loan Slot := ⟨.w87,((40532396646334464*r+655197700237678429)/1,40532396646334464*d/1),h+79,false⟩
private def t488 (r d h : ℕ) : Loan Slot := ⟨.w18,((1266637395197952*r+20474928132427451)/1,1266637395197952*d/1),h+79,true⟩
private def t489 (r d h : ℕ) : Loan Slot := ⟨.w34,((8549802417586176*r+138205764893885295)/1,8549802417586176*d/1),h+74,false⟩
private def t490 (r d h : ℕ) : Loan Slot := ⟨.w4,((211106232532992*r+3412488022071241)/1,211106232532992*d/1),h+80,false⟩
private def t491 (r d h : ℕ) : Loan Slot := ⟨.w82,((285315214344192*r+4612060666243395)/1,285315214344192*d/1),h+56,false⟩
private def t492 (r d h : ℕ) : Loan Slot := ⟨.w206,((1688849860263936*r+27299904176569934)/1,1688849860263936*d/1),h+77,false⟩
private def t493 (r d h : ℕ) : Loan Slot := ⟨.w60,((457019805007872*r+7387629402154032)/1,457019805007872*d/1),h+43,false⟩
private def t494 (r d h : ℕ) : Loan Slot := ⟨.w34,((2137450604396544*r+34551441223471322)/1,2137450604396544*d/1),h+72,true⟩
private def t495 (r d h : ℕ) : Loan Slot := ⟨.w9,((8549802417586176*r+138205764893885291)/1,8549802417586176*d/1),h+72,false⟩
private def t496 (r d h : ℕ) : Loan Slot := ⟨.w0,((182395784908505088*r+2948389651069552966)/1,182395784908505088*d/1),h+76,false⟩
private def t497 (r d h : ℕ) : Loan Slot := ⟨.w321,((3377699720527872*r+54599808353139869)/1,3377699720527872*d/1),h+76,false⟩
private def t498 (r d h : ℕ) : Loan Slot := ⟨.w321,((4503599627370496*r+72799744470853159)/1,4503599627370496*d/1),h+78,false⟩
private def t499 (r d h : ℕ) : Loan Slot := ⟨.w321,((25649407252758528*r+414617294681655884)/1,25649407252758528*d/1),h+71,false⟩
private def t500 (r d h : ℕ) : Loan Slot := ⟨.w11179,((1649267441664*r+26660062672431)/1,1649267441664*d/1),h+80,true⟩
private def t501 (r d h : ℕ) : Loan Slot := ⟨.w22,((109561042308169728*r+1771031295837463715)/1,109561042308169728*d/1),h+61,true⟩
private def t502 (r d h : ℕ) : Loan Slot := ⟨.w60,((54043195528445952*r+873596933650237917)/1,54043195528445952*d/1),h+80,false⟩
private def t503 (r d h : ℕ) : Loan Slot := ⟨.w1665,((21134460321792*r+341634123425436)/1,21134460321792*d/1),h+67,false⟩
private def t504 (r d h : ℕ) : Loan Slot := ⟨.w186,((5066549580791808*r+81899712529709804)/1,5066549580791808*d/1),h+71,true⟩
private def t505 (r d h : ℕ) : Loan Slot := ⟨.w48,((34199209670344704*r+552823059575541179)/1,34199209670344704*d/1),h+74,false⟩
private def t506 (r d h : ℕ) : Loan Slot := ⟨.w1116,((126806761930752*r+2049804740552620)/1,126806761930752*d/1),h+65,false⟩
private def t507 (r d h : ℕ) : Loan Slot := ⟨.w713,((150289495621632*r+2429398211025327)/1,150289495621632*d/1),h+64,true⟩
private def t508 (r d h : ℕ) : Loan Slot := ⟨.w337,((3799912185593856*r+61424784397282353)/1,3799912185593856*d/1),h+75,false⟩
private def t509 (r d h : ℕ) : Loan Slot := ⟨.w9,((18260173718028288*r+295171882639577285)/1,18260173718028288*d/1),h+62,false⟩
private def t510 (r d h : ℕ) : Loan Slot := ⟨.w1344,((5066549580791808*r+81899712529709804)/1,5066549580791808*d/1),h+79,true⟩
private def t511 (r d h : ℕ) : Loan Slot := ⟨.w9,((22799473113563136*r+368548706383694120)/1,22799473113563136*d/1),h+75,true⟩
private def t512 (r d h : ℕ) : Loan Slot := ⟨.w87,((5066549580791808*r+81899712529709804)/1,5066549580791808*d/1),h+76,false⟩
private def t513 (r d h : ℕ) : Loan Slot := ⟨.w91,((81064793292668928*r+1310395400475356869)/1,81064793292668928*d/1),h+79,false⟩
private def t514 (r d h : ℕ) : Loan Slot := ⟨.w20,((9618527719784448*r+155481485505620956)/1,9618527719784448*d/1),h+68,false⟩
private def t515 (r d h : ℕ) : Loan Slot := ⟨.w11184,((26388279066624*r+426561002758905)/1,26388279066624*d/1),h+74,false⟩
private def t516 (r d h : ℕ) : Loan Slot := ⟨.w60,((57711166318706688*r+932888913033725740)/1,57711166318706688*d/1),h+69,false⟩
private def t517 (r d h : ℕ) : Loan Slot := ⟨.w83,((45598946227126272*r+737097412767388240)/1,45598946227126272*d/1),h+75,false⟩
private def t518 (r d h : ℕ) : Loan Slot := ⟨.w1571,((5699868278390784*r+92137176595923530)/1,5699868278390784*d/1),h+75,false⟩
private def t519 (r d h : ℕ) : Loan Slot := ⟨.w60,((11399736556781568*r+184274353191847060)/1,11399736556781568*d/1),h+73,false⟩
private def t520 (r d h : ℕ) : Loan Slot := ⟨.w48,((27021597764222976*r+436798466825118956)/1,27021597764222976*d/1),h+80,false⟩
private def t521 (r d h : ℕ) : Loan Slot := ⟨.w2961,((400771988324352*r+6478395229400873)/1,400771988324352*d/1),h+73,false⟩
private def t522 (r d h : ℕ) : Loan Slot := ⟨.w83,((109561042308169728*r+1771031295837463695)/1,109561042308169728*d/1),h+62,false⟩
private def t523 (r d h : ℕ) : Loan Slot := ⟨.w20,((82170781731127296*r+1328273471878097786)/1,82170781731127296*d/1),h+60,false⟩
private def t524 (r d h : ℕ) : Loan Slot := ⟨.w87,((3799912185593856*r+61424784397282352)/1,3799912185593856*d/1),h+74,true⟩
private def t525 (r d h : ℕ) : Loan Slot := ⟨.w1213,((105553116266496*r+1706244011035620)/1,105553116266496*d/1),h+80,false⟩
private def t526 (r d h : ℕ) : Loan Slot := ⟨.w11185,((105553116266496*r+1706244011035620)/1,105553116266496*d/1),h+70,true⟩
private def t527 (r d h : ℕ) : Loan Slot := ⟨.w3885,((35184372088832*r+568748003678540)/1,35184372088832*d/1),h+82,false⟩
private def t528 (r d h : ℕ) : Loan Slot := ⟨.w585,((14427791579676672*r+233222228258431433)/1,14427791579676672*d/1),h+63,false⟩
private def t529 (r d h : ℕ) : Loan Slot := ⟨.w83,((12824703626379264*r+207308647340827942)/1,12824703626379264*d/1),h+70,false⟩
private def t530 (r d h : ℕ) : Loan Slot := ⟨.w14,((18014398509481984*r+291198977883412638)/1,18014398509481984*d/1),h+82,true⟩
private def t531 (r d h : ℕ) : Loan Slot := ⟨.w427,((11399736556781568*r+184274353191847059)/1,11399736556781568*d/1),h+74,false⟩
private def t532 (r d h : ℕ) : Loan Slot := ⟨.w22,((46221064723759104*r+747153827931430003)/1,46221064723759104*d/1),h+55,true⟩
private def t533 (r d h : ℕ) : Loan Slot := ⟨.w555,((48693796581408768*r+787125020372206092)/1,48693796581408768*d/1),h+65,true⟩
private def t534 (r d h : ℕ) : Loan Slot := ⟨.w3599,((2199023255552*r+35546750229908)/1,2199023255552*d/1),h+78,false⟩
private def t535 (r d h : ℕ) : Loan Slot := ⟨.w0,((173133498956120064*r+2798666739101177229)/1,173133498956120064*d/1),h+68,true⟩
private def t536 (r d h : ℕ) : Loan Slot := ⟨.w14,((3206175906594816*r+51827161835206984)/1,3206175906594816*d/1),h+70,false⟩
private def t537 (r d h : ℕ) : Loan Slot := ⟨.w7898,((3131031158784*r+50612462729694)/1,3131031158784*d/1),h+70,true⟩
private def t538 (r d h : ℕ) : Loan Slot := ⟨.w20,((48693796581408768*r+787125020372206094)/1,48693796581408768*d/1),h+64,false⟩
private def t539 (r d h : ℕ) : Loan Slot := ⟨.w35,((53496602689536*r+864761374920636)/1,53496602689536*d/1),h+57,false⟩
private def t540 (r d h : ℕ) : Loan Slot := ⟨.w3411,((422212465065984*r+6824976044142483)/1,422212465065984*d/1),h+81,false⟩
private def t541 (r d h : ℕ) : Loan Slot := ⟨.w352,((135413275557888*r+2188927230267861)/1,135413275557888*d/1),h+49,true⟩
private def t542 (r d h : ℕ) : Loan Slot := ⟨.w1713,((1014454095446016*r+16398437924420960)/1,1014454095446016*d/1),h+59,false⟩
private def t543 (r d h : ℕ) : Loan Slot := ⟨.w54,((84537841287168*r+1366536493701746)/1,84537841287168*d/1),h+59,false⟩
private def t544 (r d h : ℕ) : Loan Slot := ⟨.w585,((40532396646334464*r+655197700237678429)/1,40532396646334464*d/1),h+74,true⟩
private def t545 (r d h : ℕ) : Loan Slot := ⟨.w86,((12173449145352192*r+196781255093051523)/1,12173449145352192*d/1),h+63,false⟩
private def t546 (r d h : ℕ) : Loan Slot := ⟨.w174,((15199648742375424*r+245699137589129413)/1,15199648742375424*d/1),h+71,false⟩
private def t547 (r d h : ℕ) : Loan Slot := ⟨.w34,((10133099161583616*r+163799425059419608)/1,10133099161583616*d/1),h+79,false⟩
private def t548 (r d h : ℕ) : Loan Slot := ⟨.w4372,((562949953421312*r+9099968058856644)/1,562949953421312*d/1),h+81,false⟩
private def t549 (r d h : ℕ) : Loan Slot := ⟨.w61,((901736973729792*r+14576389266151964)/1,901736973729792*d/1),h+66,false⟩
private def t550 (r d h : ℕ) : Loan Slot := ⟨.w0,((10820843684757504*r+174916671193823573)/1,10820843684757504*d/1),h+64,true⟩
private def t551 (r d h : ℕ) : Loan Slot := ⟨.w48,((2251799813685248*r+36399872235426579)/1,2251799813685248*d/1),h+78,false⟩
private def t552 (r d h : ℕ) : Loan Slot := ⟨.w3899,((844424930131968*r+13649952088284967)/1,844424930131968*d/1),h+81,false⟩
private def t553 (r d h : ℕ) : Loan Slot := ⟨.w321,((4274901208793088*r+69102882446942647)/1,4274901208793088*d/1),h+70,true⟩
private def t554 (r d h : ℕ) : Loan Slot := ⟨.w242,((14089640214528*r+227756082283624)/1,14089640214528*d/1),h+65,false⟩
private def w0 : List Pattern := [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
private def w1 : List Pattern := []
private def w2 : List Pattern := [t10,t11]
private def w3 : List Pattern := [t0,t12,t13,t14,t15,t10,t11]
private def w4 : List Pattern := [t0,t16,t17,t18,t19,t20,t21,t22,t10,t11]
private def w5 : List Pattern := [t23,t24]
private def w6 : List Pattern := [t25]
private def w7 : List Pattern := [t26,t27]
private def w8 : List Pattern := [t26,t27,t28]
private def w9 : List Pattern := [t29,t30]
private def w10 : List Pattern := [t31,t32,t33,t34,t35]
private def w11 : List Pattern := [t0]
private def w12 : List Pattern := [t3]
private def w13 : List Pattern := [t36,t37,t38,t39]
private def w14 : List Pattern := [t33,t34,t19]
private def w15 : List Pattern := [t26,t27,t40,t41,t42]
private def w16 : List Pattern := [t26,t27,t40,t43]
private def w17 : List Pattern := [t44]
private def w18 : List Pattern := [t45,t46]
private def w19 : List Pattern := [t47,t48,t49,t50]
private def w20 : List Pattern := [t51,t52,t53,t54,t55,t56,t57]
private def w21 : List Pattern := [t58,t59,t5,t60,t61,t62,t63]
private def w22 : List Pattern := [t64]
private def w23 : List Pattern := [t65,t57,t16,t66,t67]
private def w24 : List Pattern := [t68,t69,t70]
private def w25 : List Pattern := [t26,t27,t40,t41,t71,t72,t73,t74,t75]
private def w26 : List Pattern := [t0,t29,t30]
private def w27 : List Pattern := [t51,t52,t53,t54,t55,t56,t57,t76]
private def w28 : List Pattern := [t3,t16,t66,t67]
private def w29 : List Pattern := [t47,t48,t77,t78,t79]
private def w30 : List Pattern := [t0,t80]
private def w31 : List Pattern := [t0,t81]
private def w32 : List Pattern := [t3,t16,t70,t82]
private def w33 : List Pattern := [t83,t84,t5,t6,t85]
private def w34 : List Pattern := [t26,t27,t40,t41]
private def w35 : List Pattern := [t86,t87]
private def w36 : List Pattern := [t26,t27,t40,t43,t88,t89,t35,t90]
private def w37 : List Pattern := [t91,t92,t39,t93]
private def w38 : List Pattern := [t94]
private def w39 : List Pattern := [t3,t16,t70]
private def w40 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t97]
private def w41 : List Pattern := [t91,t92,t97,t98,t49,t50]
private def w42 : List Pattern := [t65,t57,t36]
private def w43 : List Pattern := [t99]
private def w44 : List Pattern := [t3,t16,t100,t33]
private def w45 : List Pattern := [t65,t57,t16,t17,t18]
private def w46 : List Pattern := [t101]
private def w47 : List Pattern := [t51,t52,t53,t54,t55,t56,t57,t16,t70,t102,t103]
private def w48 : List Pattern := [t65,t57,t19]
private def w49 : List Pattern := [t3,t104,t98,t49,t50]
private def w50 : List Pattern := [t105]
private def w51 : List Pattern := [t45]
private def w52 : List Pattern := [t26,t27,t40,t43,t106]
private def w53 : List Pattern := [t3,t16,t100,t33,t34,t19]
private def w54 : List Pattern := [t80]
private def w55 : List Pattern := [t3,t47,t48,t107,t108]
private def w56 : List Pattern := [t91,t92,t66,t67]
private def w57 : List Pattern := [t65,t57,t64]
private def w58 : List Pattern := [t83,t84,t5,t109]
private def w59 : List Pattern := [t26,t27,t40,t41,t110,t7]
private def w60 : List Pattern := [t111]
private def w61 : List Pattern := [t83,t112,t5,t6,t113]
private def w62 : List Pattern := [t26,t27,t114,t115,t13,t116]
private def w63 : List Pattern := [t65,t57,t16,t117]
private def w64 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t65,t98,t49,t50]
private def w65 : List Pattern := [t26,t27,t114,t115,t13,t116,t118,t99]
private def w66 : List Pattern := [t97]
private def w67 : List Pattern := [t36,t37,t38,t39,t76]
private def w68 : List Pattern := [t23]
private def w69 : List Pattern := [t83,t84,t5,t6,t113,t119]
private def w70 : List Pattern := [t120]
private def w71 : List Pattern := [t91,t92,t121]
private def w72 : List Pattern := [t122]
private def w73 : List Pattern := [t51,t52,t53,t54,t55,t56,t57,t16,t70,t102,t123]
private def w74 : List Pattern := [t124,t125,t126,t127]
private def w75 : List Pattern := [t26,t27,t40,t41,t110]
private def w76 : List Pattern := [t45,t128]
private def w77 : List Pattern := [t51,t52,t53,t54,t55,t56,t57,t16,t70]
private def w78 : List Pattern := [t129]
private def w79 : List Pattern := [t91,t92,t58,t59]
private def w80 : List Pattern := [t91,t92,t97,t98,t49,t50,t54]
private def w81 : List Pattern := [t26,t27,t40,t43,t114]
private def w82 : List Pattern := [t91,t92,t117]
private def w83 : List Pattern := [t91,t92,t124]
private def w84 : List Pattern := [t26,t27,t130]
private def w85 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t131,t132]
private def w86 : List Pattern := [t65,t57,t16,t17,t18,t133,t134,t135]
private def w87 : List Pattern := [t0,t29]
private def w88 : List Pattern := [t136]
private def w89 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t124]
private def w90 : List Pattern := [t19,t20,t137,t138,t139]
private def w91 : List Pattern := [t45,t140]
private def w92 : List Pattern := [t83,t84,t5,t141,t142,t143]
private def w93 : List Pattern := [t91,t92,t39]
private def w94 : List Pattern := [t3,t16,t144]
private def w95 : List Pattern := [t65,t57,t16,t17,t18,t133,t134,t51]
private def w96 : List Pattern := [t83,t84,t5,t6,t85,t145]
private def w97 : List Pattern := [t3,t16,t146,t147]
private def w98 : List Pattern := [t0,t23]
private def w99 : List Pattern := [t26,t27,t40,t43,t28,t148]
private def w100 : List Pattern := [t26,t27,t40,t43,t28,t149,t119]
private def w101 : List Pattern := [t150]
private def w102 : List Pattern := [t3,t16,t17,t18,t151]
private def w103 : List Pattern := [t26,t27,t40]
private def w104 : List Pattern := [t152]
private def w105 : List Pattern := [t68,t69,t66,t67]
private def w106 : List Pattern := [t91,t92,t97]
private def w107 : List Pattern := [t26,t27,t40,t41,t119]
private def w108 : List Pattern := [t3,t104,t98,t153]
private def w109 : List Pattern := [t91,t92,t3,t154,t155]
private def w110 : List Pattern := [t36,t37,t38,t39,t1,t98,t49,t50,t54]
private def w111 : List Pattern := [t91,t156,t157,t158,t159,t160,t161,t162,t163,t164]
private def w112 : List Pattern := [t91,t156,t157,t158,t165,t166,t167]
private def w113 : List Pattern := [t26,t27,t40,t41,t148]
private def w114 : List Pattern := [t68,t69,t17,t18,t151]
private def w115 : List Pattern := [t91,t92,t144]
private def w116 : List Pattern := [t19,t20,t137,t168]
private def w117 : List Pattern := [t91,t156,t169]
private def w118 : List Pattern := [t26,t27,t40,t41,t113]
private def w119 : List Pattern := [t3,t16,t146]
private def w120 : List Pattern := [t170]
private def w121 : List Pattern := [t36,t37,t38,t171,t172,t3,t173]
private def w122 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t65,t98,t174]
private def w123 : List Pattern := [t26,t27,t40,t43,t53,t148]
private def w124 : List Pattern := [t3,t16,t100,t33,t34,t175]
private def w125 : List Pattern := [t36,t37,t38,t171,t172,t97]
private def w126 : List Pattern := [t26,t27,t71]
private def w127 : List Pattern := [t25,t176]
private def w128 : List Pattern := [t3,t16,t144,t177,t178,t179,t180]
private def w129 : List Pattern := [t36,t37,t38,t39,t1,t98,t49,t50]
private def w130 : List Pattern := [t26,t27,t40,t41,t110,t181]
private def w131 : List Pattern := [t65,t57,t182]
private def w132 : List Pattern := [t36,t37,t38,t39,t1,t98,t77,t183]
private def w133 : List Pattern := [t184]
private def w134 : List Pattern := [t91,t92,t39,t71,t72,t185,t186]
private def w135 : List Pattern := [t68,t69,t121]
private def w136 : List Pattern := [t26,t27,t40,t41,t187]
private def w137 : List Pattern := [t175]
private def w138 : List Pattern := [t91,t156,t157,t158,t159,t160,t161]
private def w139 : List Pattern := [t3,t16,t146,t188]
private def w140 : List Pattern := [t91,t156,t157,t158,t165,t179,t180]
private def w141 : List Pattern := [t189]
private def w142 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t131,t190,t191]
private def w143 : List Pattern := [t192]
private def w144 : List Pattern := [t3,t16,t146,t193]
private def w145 : List Pattern := [t179,t180,t194]
private def w146 : List Pattern := [t0,t103]
private def w147 : List Pattern := [t83,t112,t5,t6,t113,t195]
private def w148 : List Pattern := [t3,t16,t196]
private def w149 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t39,t197,t198]
private def w150 : List Pattern := [t58,t59,t186]
private def w151 : List Pattern := [t65,t57,t16,t17,t18,t133,t134,t166,t167]
private def w152 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t199]
private def w153 : List Pattern := [t3,t16,t144,t110,t200]
private def w154 : List Pattern := [t91,t92,t97,t98,t174]
private def w155 : List Pattern := [t91,t92,t201,t202]
private def w156 : List Pattern := [t0,t203]
private def w157 : List Pattern := [t3,t16,t204]
private def w158 : List Pattern := [t26,t27,t40,t43,t88,t89,t151,t205,t206]
private def w159 : List Pattern := [t26,t27,t40,t41,t42,t139]
private def w160 : List Pattern := [t91,t92,t17,t18,t151,t205]
private def w161 : List Pattern := [t207]
private def w162 : List Pattern := [t91,t156,t157,t158,t165,t51]
private def w163 : List Pattern := [t208]
private def w164 : List Pattern := [t36,t37,t38,t171,t172,t209,t210,t211,t212]
private def w165 : List Pattern := [t26,t27,t40,t41,t110,t162,t213]
private def w166 : List Pattern := [t19,t20,t71]
private def w167 : List Pattern := [t91,t92,t97,t98,t77,t183]
private def w168 : List Pattern := [t36,t37,t38,t39,t1,t98,t49]
private def w169 : List Pattern := [t189,t214]
private def w170 : List Pattern := [t26,t27,t40,t43,t71,t72,t73,t215]
private def w171 : List Pattern := [t26,t27,t114,t115]
private def w172 : List Pattern := [t91,t92,t97,t98,t49]
private def w173 : List Pattern := [t91,t92,t39,t71,t72,t185,t216]
private def w174 : List Pattern := [t192,t217,t218]
private def w175 : List Pattern := [t219]
private def w176 : List Pattern := [t36,t37,t38,t70]
private def w177 : List Pattern := [t26,t27,t40,t41,t110,t220]
private def w178 : List Pattern := [t26,t27,t221]
private def w179 : List Pattern := [t26,t27,t114]
private def w180 : List Pattern := [t91,t92,t201]
private def w181 : List Pattern := [t166]
private def w182 : List Pattern := [t36,t37,t38,t121,t222]
private def w183 : List Pattern := [t91,t92,t223,t224]
private def w184 : List Pattern := [t26,t27,t40,t41,t113,t7]
private def w185 : List Pattern := [t83,t112,t5,t225,t226,t227,t228,t229]
private def w186 : List Pattern := [t91,t92,t70]
private def w187 : List Pattern := [t0,t123]
private def w188 : List Pattern := [t91,t156,t157,t158,t165,t230]
private def w189 : List Pattern := [t91,t92,t223]
private def w190 : List Pattern := [t26,t27,t40,t41,t231]
private def w191 : List Pattern := [t26,t27,t114,t115,t232,t116,t118]
private def w192 : List Pattern := [t3,t233,t234]
private def w193 : List Pattern := [t26,t27,t53,t42]
private def w194 : List Pattern := [t26,t27,t40,t41,t119,t235,t236,t237,t238]
private def w195 : List Pattern := [t45,t128,t239,t240]
private def w196 : List Pattern := [t91,t92,t39,t71,t72,t241,t242]
private def w197 : List Pattern := [t3,t16,t146,t243,t244]
private def w198 : List Pattern := [t0,t189]
private def w199 : List Pattern := [t3,t29]
private def w200 : List Pattern := [t65,t57,t39,t17,t18,t133,t134,t245]
private def w201 : List Pattern := [t26,t27,t40,t41,t113,t162,t213]
private def w202 : List Pattern := [t91,t92,t209,t210,t211,t246]
private def w203 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t248,t249]
private def w204 : List Pattern := [t91,t92,t209,t210,t250]
private def w205 : List Pattern := [t83,t112,t5,t6,t113,t19]
private def w206 : List Pattern := [t251,t252,t253]
private def w207 : List Pattern := [t91,t92,t97,t98,t254,t255]
private def w208 : List Pattern := [t3,t16,t100,t33,t34,t36]
private def w209 : List Pattern := [t91,t92,t97,t173]
private def w210 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t256,t257,t258]
private def w211 : List Pattern := [t26,t27,t40,t41,t53,t93]
private def w212 : List Pattern := [t26,t27,t40,t41,t119,t259]
private def w213 : List Pattern := [t36,t37,t38,t70,t260]
private def w214 : List Pattern := [t65,t98,t49]
private def w215 : List Pattern := [t261,t262,t263]
private def w216 : List Pattern := [t26,t27,t93]
private def w217 : List Pattern := [t91,t92,t97,t98,t264]
private def w218 : List Pattern := [t26,t27,t40,t41,t113,t162,t163,t164]
private def w219 : List Pattern := [t26,t27,t40,t43,t265]
private def w220 : List Pattern := [t26,t27,t40,t43,t88,t89,t64,t247,t266,t267]
private def w221 : List Pattern := [t91,t92,t97,t98,t126,t127]
private def w222 : List Pattern := [t268]
private def w223 : List Pattern := [t83,t112,t5,t6,t113,t36]
private def w224 : List Pattern := [t91,t92,t39,t71,t72,t185]
private def w225 : List Pattern := [t65,t57,t16,t17,t18,t133,t134,t245]
private def w226 : List Pattern := [t26,t27,t130,t269]
private def w227 : List Pattern := [t91,t92,t39,t106]
private def w228 : List Pattern := [t65,t98,t126,t127]
private def w229 : List Pattern := [t270]
private def w230 : List Pattern := [t91,t92,t3,t154,t155,t271]
private def w231 : List Pattern := [t91,t92,t17,t18,t151]
private def w232 : List Pattern := [t230]
private def w233 : List Pattern := [t272]
private def w234 : List Pattern := [t91,t156,t157,t158,t165,t245]
private def w235 : List Pattern := [t26,t27,t40,t41,t110,t168]
private def w236 : List Pattern := [t65,t98,t273]
private def w237 : List Pattern := [t29]
private def w238 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t39,t76]
private def w239 : List Pattern := [t83,t84,t5,t6]
private def w240 : List Pattern := [t19,t20,t53,t274]
private def w241 : List Pattern := [t3,t16,t100,t33,t34,t275]
private def w242 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t124,t276]
private def w243 : List Pattern := [t26,t27,t40,t41,t42,t277]
private def w244 : List Pattern := [t91,t92,t17,t18,t278,t279]
private def w245 : List Pattern := [t192,t280,t281,t282]
private def w246 : List Pattern := [t91,t92,t39,t71,t72,t283]
private def w247 : List Pattern := [t83,t112,t5,t6,t113,t182]
private def w248 : List Pattern := [t91,t92,t39,t71,t72,t284]
private def w249 : List Pattern := [t3,t16,t144,t110,t285]
private def w250 : List Pattern := [t270,t286]
private def w251 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t131,t190]
private def w252 : List Pattern := [t91,t92,t97,t287]
private def w253 : List Pattern := [t192,t217,t218,t288]
private def w254 : List Pattern := [t3,t16,t146,t289]
private def w255 : List Pattern := [t91,t92,t290,t291,t292]
private def w256 : List Pattern := [t26,t27,t40,t41,t293]
private def w257 : List Pattern := [t26,t27,t40,t41,t119,t294]
private def w258 : List Pattern := [t91,t92,t17,t18,t151,t205,t206,t295]
private def w259 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t70]
private def w260 : List Pattern := [t296]
private def w261 : List Pattern := [t251,t252,t297]
private def w262 : List Pattern := [t36,t37,t38,t171,t172,t3,t173,t298,t299,t300,t301,t302,t303,t304]
private def w263 : List Pattern := [t65,t98,t49,t50]
private def w264 : List Pattern := [t58,t59,t305,t306,t307]
private def w265 : List Pattern := [t26,t27,t40,t43,t88,t89,t151,t205,t206,t295]
private def w266 : List Pattern := [t308,t309]
private def w267 : List Pattern := [t91,t92,t17,t18]
private def w268 : List Pattern := [t3,t16,t146,t147,t310]
private def w269 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t3,t311]
private def w270 : List Pattern := [t3,t80]
private def w271 : List Pattern := [t19,t20,t93]
private def w272 : List Pattern := [t91,t92,t39,t71,t72,t312]
private def w273 : List Pattern := [t26,t27,t40,t43,t88,t89,t151,t205,t313]
private def w274 : List Pattern := [t91,t92,t204]
private def w275 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t97,t314,t315]
private def w276 : List Pattern := [t26,t27,t40,t41,t113,t316]
private def w277 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t256,t257,t258,t317]
private def w278 : List Pattern := [t86,t87,t318,t319,t320]
private def w279 : List Pattern := [t91]
private def w280 : List Pattern := [t26,t27,t40,t41,t110,t285]
private def w281 : List Pattern := [t91,t92,t3,t321,t322]
private def w282 : List Pattern := [t91,t92,t39,t323]
private def w283 : List Pattern := [t91,t324]
private def w284 : List Pattern := [t26,t27,t40,t41,t113,t200]
private def w285 : List Pattern := [t3,t16,t70,t102]
private def w286 : List Pattern := [t325,t326]
private def w287 : List Pattern := [t23,t24,t327]
private def w288 : List Pattern := [t91,t92,t97,t98,t254]
private def w289 : List Pattern := [t26,t27,t40,t41,t110,t328]
private def w290 : List Pattern := [t91,t92,t39,t21]
private def w291 : List Pattern := [t36,t37,t38,t39,t329]
private def w292 : List Pattern := [t26,t27,t40,t41,t110,t162,t163,t164]
private def w293 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t39,t330]
private def w294 : List Pattern := [t26,t27,t40,t41,t42,t145]
private def w295 : List Pattern := [t26,t27,t40,t41,t110,t200]
private def w296 : List Pattern := [t58,t59,t216]
private def w297 : List Pattern := [t3,t16,t144,t119]
private def w298 : List Pattern := [t65,t98,t331]
private def w299 : List Pattern := [t91,t92,t332]
private def w300 : List Pattern := [t26,t27,t40,t41,t119,t333]
private def w301 : List Pattern := [t334]
private def w302 : List Pattern := [t26,t27,t40,t41,t113,t168]
private def w303 : List Pattern := [t91,t92,t209,t210,t211,t335,t336]
private def w304 : List Pattern := [t101,t337]
private def w305 : List Pattern := [t91,t92,t39,t71,t72,t338]
private def w306 : List Pattern := [t58,t59,t5,t339,t340]
private def w307 : List Pattern := [t91,t92,t39,t88]
private def w308 : List Pattern := [t91,t92,t39,t71]
private def w309 : List Pattern := [t91,t92,t3,t47]
private def w310 : List Pattern := [t26,t27,t40,t41,t113,t220]
private def w311 : List Pattern := [t3,t104,t98,t174]
private def w312 : List Pattern := [t3,t16,t144,t110,t341]
private def w313 : List Pattern := [t91,t92,t17,t18,t151,t279,t206,t295]
private def w314 : List Pattern := [t26,t27,t40,t41,t110,t162,t163,t164,t342]
private def w315 : List Pattern := [t91,t92,t39,t71,t72,t73,t343]
private def w316 : List Pattern := [t91,t92,t97,t98,t344]
private def w317 : List Pattern := [t91,t92,t39,t71,t72,t73,t215]
private def w318 : List Pattern := [t91,t92,t39,t71,t72,t60,t61]
private def w319 : List Pattern := [t3,t16,t146,t289,t345]
private def w320 : List Pattern := [t91,t92,t346]
private def w321 : List Pattern := [t91,t92,t97,t98,t49,t50,t347]
private def w322 : List Pattern := [t91,t92,t68]
private def w323 : List Pattern := [t91,t92,t39,t71,t72,t348]
private def w324 : List Pattern := [t26,t27,t40,t41,t113,t341]
private def w325 : List Pattern := [t3,t16,t121]
private def w326 : List Pattern := [t91,t92,t201,t349]
private def w327 : List Pattern := [t26,t27,t40,t41,t110,t350]
private def w328 : List Pattern := [t26,t27,t40,t41,t110,t341]
private def w329 : List Pattern := [t91,t92,t97,t98,t351]
private def w330 : List Pattern := [t91,t92,t201,t352]
private def w331 : List Pattern := [t353]
private def w332 : List Pattern := [t26,t27,t40,t41,t113,t354]
private def w333 : List Pattern := [t83,t84,t5,t6,t355]
private def w334 : List Pattern := [t3,t16,t146,t356]
private def w335 : List Pattern := [t3,t16,t117]
private def w336 : List Pattern := [t91,t92,t97,t357]
private def w337 : List Pattern := [t26,t27,t40,t41,t113,t358]
private def w338 : List Pattern := [t91,t92,t97,t98,t359]
private def w339 : List Pattern := [t91,t92,t97,t98,t77,t183,t360]
private def w340 : List Pattern := [t361,t362]
private def w341 : List Pattern := [t120,t363]
private def w342 : List Pattern := [t364]
private def w343 : List Pattern := [t91,t92,t39,t71,t72,t73,t256,t365]
private def w344 : List Pattern := [t26,t27,t40,t41,t53,t366]
private def w345 : List Pattern := [t91,t92,t17,t18,t367]
private def w346 : List Pattern := [t26,t27,t40,t41,t110,t368]
private def w347 : List Pattern := [t179,t180,t369]
private def w348 : List Pattern := [t91,t92,t223,t370]
private def w349 : List Pattern := [t91,t92,t39,t371]
private def w350 : List Pattern := [t372]
private def w351 : List Pattern := [t91,t156,t157,t158,t165,t166]
private def w352 : List Pattern := [t3,t16,t373]
private def w353 : List Pattern := [t3,t16,t146,t147,t244]
private def w354 : List Pattern := [t58,t59,t5,t374]
private def w355 : List Pattern := [t3,t16,t144,t177,t178]
private def w356 : List Pattern := [t83,t84,t5,t141,t142,t143,t131,t375,t376]
private def w357 : List Pattern := [t377]
private def w358 : List Pattern := [t91,t92,t39,t71,t72,t73,t378,t379]
private def w359 : List Pattern := [t3,t16,t146,t147,t380]
private def w360 : List Pattern := [t26,t27,t40,t41,t119,t381]
private def w361 : List Pattern := [t192,t382]
private def w362 : List Pattern := [t91,t92,t209,t210,t250,t383]
private def w363 : List Pattern := [t26,t27,t40,t41,t119,t384]
private def w364 : List Pattern := [t26,t27,t40,t41,t119,t385]
private def w365 : List Pattern := [t91,t92,t97,t98,t386,t387]
private def w366 : List Pattern := [t23,t388,t389]
private def w367 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t65,t98,t390]
private def w368 : List Pattern := [t91,t92,t17,t18,t391]
private def w369 : List Pattern := [t26,t27,t114,t115,t232,t116,t118,t99]
private def w370 : List Pattern := [t392]
private def w371 : List Pattern := [t91,t92,t97,t98,t393]
private def w372 : List Pattern := [t91,t92,t290,t291,t292,t394,t395]
private def w373 : List Pattern := [t26,t27,t40,t41,t396]
private def w374 : List Pattern := [t29,t397,t398,t399,t400]
private def w375 : List Pattern := [t401]
private def w376 : List Pattern := [t65,t57,t80]
private def w377 : List Pattern := [t68,t69,t204]
private def w378 : List Pattern := [t402]
private def w379 : List Pattern := [t26,t27,t40,t41,t231,t139]
private def w380 : List Pattern := [t91,t156,t157,t158,t165,t403,t404]
private def w381 : List Pattern := [t308]
private def w382 : List Pattern := [t405]
private def w383 : List Pattern := [t129,t406,t407]
private def w384 : List Pattern := [t26,t27,t408]
private def w385 : List Pattern := [t26,t27,t28,t409]
private def w386 : List Pattern := [t45,t410]
private def w387 : List Pattern := [t91,t92,t17,t18,t151,t205,t206]
private def w388 : List Pattern := [t91,t92,t209,t210,t211,t411]
private def w389 : List Pattern := [t412,t413,t292,t394,t395]
private def w390 : List Pattern := [t3,t16,t100,t266]
private def w391 : List Pattern := [t91,t92,t209,t210]
private def w392 : List Pattern := [t91,t92,t17,t18,t151,t205,t313]
private def w393 : List Pattern := [t91,t92,t209,t210,t211,t414,t415]
private def w394 : List Pattern := [t182]
private def w395 : List Pattern := [t26,t27,t416]
private def w396 : List Pattern := [t245]
private def w397 : List Pattern := [t91,t92,t97,t98,t390]
private def w398 : List Pattern := [t91,t92,t97,t98,t153]
private def w399 : List Pattern := [t83,t112,t5,t6,t113,t417]
private def w400 : List Pattern := [t3,t16,t418,t419,t420]
private def w401 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t117]
private def w402 : List Pattern := [t65,t57,t114,t115]
private def w403 : List Pattern := [t26,t27,t40,t41,t110,t354]
private def w404 : List Pattern := [t91,t156,t157,t158,t165,t308]
private def w405 : List Pattern := [t91,t92,t3,t297,t421,t422]
private def w406 : List Pattern := [t91,t92,t423]
private def w407 : List Pattern := [t3,t16,t144,t110,t181]
private def w408 : List Pattern := [t91,t92,t17,t18,t151,t279,t206,t295,t424]
private def w409 : List Pattern := [t26,t27,t28,t148]
private def w410 : List Pattern := [t91,t92,t124,t425]
private def w411 : List Pattern := [t36,t37,t38,t39,t1,t98,t153]
private def w412 : List Pattern := [t26,t27,t40,t41,t110,t426]
private def w413 : List Pattern := [t91,t92,t39,t71,t72,t185,t427]
private def w414 : List Pattern := [t45,t46,t128,t239,t240]
private def w415 : List Pattern := [t68,t69,t428]
private def w416 : List Pattern := [t91,t92,t17,t18,t429]
private def w417 : List Pattern := [t65,t57,t114]
private def w418 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t131,t430,t431,t432]
private def w419 : List Pattern := [t91,t92,t117,t433]
private def w420 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t65]
private def w421 : List Pattern := [t91,t92,t121,t434]
private def w422 : List Pattern := [t91,t435]
private def w423 : List Pattern := [t29,t397]
private def w424 : List Pattern := [t26,t27,t40,t43,t88,t89,t35,t436]
private def w425 : List Pattern := [t91,t92,t17,t18,t151,t205,t437]
private def w426 : List Pattern := [t91,t92,t209,t210,t438,t246]
private def w427 : List Pattern := [t26,t27,t40,t41,t110,t341,t439]
private def w428 : List Pattern := [t91,t92,t39,t71,t72,t241,t242,t440]
private def w429 : List Pattern := [t26,t27,t40,t41,t113,t368]
private def w430 : List Pattern := [t23,t176,t327]
private def w431 : List Pattern := [t441]
private def w432 : List Pattern := [t91,t92,t442]
private def w433 : List Pattern := [t91,t92,t209,t210,t250,t443]
private def w434 : List Pattern := [t36,t37,t38,t39,t323]
private def w435 : List Pattern := [t26,t27,t40,t43,t88,t89,t151,t205,t206,t295,t444]
private def w436 : List Pattern := [t26,t27,t40,t41,t113,t341,t439]
private def w437 : List Pattern := [t83,t112,t5,t6,t113,t64,t445,t446]
private def w438 : List Pattern := [t91,t92,t39,t197,t447]
private def w439 : List Pattern := [t91,t92,t66,t67,t448]
private def w440 : List Pattern := [t45,t449]
private def w441 : List Pattern := [t450]
private def w442 : List Pattern := [t26,t27,t40,t41,t110,t316]
private def w443 : List Pattern := [t86,t87,t321,t322]
private def w444 : List Pattern := [t451]
private def w445 : List Pattern := [t452]
private def w446 : List Pattern := [t91,t92,t453]
private def w447 : List Pattern := [t26,t27,t40,t41,t119,t454]
private def w448 : List Pattern := [t23,t176,t455]
private def w449 : List Pattern := [t91,t92,t39,t71,t72,t185,t186,t456]
private def w450 : List Pattern := [t245,t457]
private def w451 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t458]
private def w452 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t459,t460]
private def w453 : List Pattern := [t26,t27,t40,t41,t461]
private def w454 : List Pattern := [t65,t57,t130]
private def w455 : List Pattern := [t129,t462]
private def w456 : List Pattern := [t26,t27,t40,t43,t88,t89,t182]
private def w457 : List Pattern := [t83,t112,t5,t225,t226,t227,t256,t365,t317]
private def w458 : List Pattern := [t26,t27,t28,t42,t145]
private def w459 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t459,t463]
private def w460 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t464]
private def w461 : List Pattern := [t26,t27,t40,t41,t119,t235,t236]
private def w462 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t465,t466]
private def w463 : List Pattern := [t124,t467,t468]
private def w464 : List Pattern := [t469]
private def w465 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t39,t470]
private def w466 : List Pattern := [t58,t59,t305,t306,t307,t471]
private def w467 : List Pattern := [t91,t92,t58,t59,t472]
private def w468 : List Pattern := [t473]
private def w469 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t386]
private def w470 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t458,t474]
private def w471 : List Pattern := [t26,t27,t40,t43,t88,t89,t64,t247,t475]
private def w472 : List Pattern := [t91,t92,t476,t477,t478]
private def w473 : List Pattern := [t91,t92,t39,t197]
private def w474 : List Pattern := [t192,t217,t479]
private def w475 : List Pattern := [t26,t27,t40,t41,t113,t181]
private def w476 : List Pattern := [t91,t92,t39,t470]
private def w477 : List Pattern := [t480]
private def w478 : List Pattern := [t83,t112,t5,t6,t113,t64,t247,t481]
private def w479 : List Pattern := [t91,t92,t39,t71,t72,t185,t482]
private def w480 : List Pattern := [t45,t46,t483]
private def w481 : List Pattern := [t170,t484]
private def w482 : List Pattern := [t91,t92,t39,t71,t72,t339,t340]
private def w483 : List Pattern := [t485]
private def w484 : List Pattern := [t83,t112,t5,t225,t226,t227,t131,t486]
private def w485 : List Pattern := [t26,t27,t40,t41,t231,t277]
private def w486 : List Pattern := [t91,t92,t65,t487]
private def w487 : List Pattern := [t488]
private def w488 : List Pattern := [t83,t112,t5,t6,t113,t175]
private def w489 : List Pattern := [t91,t92,t17,t18,t151,t205,t489]
private def w490 : List Pattern := [t91,t92,t209,t210,t211,t414]
private def w491 : List Pattern := [t91,t92,t209,t210,t438,t414,t490]
private def w492 : List Pattern := [t26,t27,t40,t43,t93]
private def w493 : List Pattern := [t83,t112,t5,t6,t113,t36,t491]
private def w494 : List Pattern := [t91,t92,t492]
private def w495 : List Pattern := [t0,t493]
private def w496 : List Pattern := [t68,t69,t442]
private def w497 : List Pattern := [t91,t92,t124,t494,t495]
private def w498 : List Pattern := [t496,t92,t97,t98,t49,t50,t54]
private def w499 : List Pattern := [t91,t92,t17,t18,t151,t205,t206,t295,t444]
private def w500 : List Pattern := [t26]
private def w501 : List Pattern := [t58,t59,t5,t60,t61,t62,t63,t73,t190]
private def w502 : List Pattern := [t80,t497]
private def w503 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t70,t102]
private def w504 : List Pattern := [t91,t92,t121,t222]
private def w505 : List Pattern := [t498]
private def w506 : List Pattern := [t496,t92,t117]
private def w507 : List Pattern := [t91,t92,t39,t88,t499]
private def w508 : List Pattern := [t26,t27,t40,t43,t88,t89,t95,t96,t209,t500,t438]
private def w509 : List Pattern := [t150,t501]
private def w510 : List Pattern := [t179,t180,t502]
private def w511 : List Pattern := [t26,t27,t40,t41,t503]
private def w512 : List Pattern := [t26,t27,t40,t41,t119,t235,t236,t237]
private def w513 : List Pattern := [t504]
private def w514 : List Pattern := [t91,t92,t209,t210,t438,t411]
private def w515 : List Pattern := [t91,t92,t121,t505]
private def w516 : List Pattern := [t91,t506]
private def w517 : List Pattern := [t23,t388]
private def w518 : List Pattern := [t507]
private def w519 : List Pattern := [t26,t27,t40,t508]
private def w520 : List Pattern := [t26,t27,t40,t41,t509]
private def w521 : List Pattern := [t26,t27,t40,t41,t409]
private def w522 : List Pattern := [t510]
private def w523 : List Pattern := [t26,t27,t40,t41,t110,t511]
private def w524 : List Pattern := [t26,t27,t40,t41,t110,t512]
private def w525 : List Pattern := [t91,t92,t513]
private def w526 : List Pattern := [t26,t27,t40,t41,t231,t145]
private def w527 : List Pattern := [t91,t92,t39,t514]
private def w528 : List Pattern := [t45,t46,t515]
private def w529 : List Pattern := [t91,t92,t516]
private def w530 : List Pattern := [t26,t27,t40,t41,t517]
private def w531 : List Pattern := [t91,t92,t146,t356]
private def w532 : List Pattern := [t26,t27,t40,t41,t113,t518]
private def w533 : List Pattern := [t26,t27,t40,t41,t42,t519]
private def w534 : List Pattern := [t26,t27,t40,t520]
private def w535 : List Pattern := [t91,t92,t65,t521,t522]
private def w536 : List Pattern := [t91,t523]
private def w537 : List Pattern := [t91,t92,t3,t297,t421,t524,t525,t526]
private def w538 : List Pattern := [t91,t92,t39,t527,t528]
private def w539 : List Pattern := [t26,t27,t40,t41,t113,t529]
private def w540 : List Pattern := [t91,t530]
private def w541 : List Pattern := [t531]
private def w542 : List Pattern := [t26,t27,t40,t41,t148,t532]
private def w543 : List Pattern := [t91,t92,t97,t98,t77,t78]
private def w544 : List Pattern := [t451,t533]
private def w545 : List Pattern := [t91,t92,t97,t98,t534]
private def w546 : List Pattern := [t91,t535]
private def w547 : List Pattern := [t26,t27,t40,t41,t275]
private def w548 : List Pattern := [t91,t92,t209,t210,t211,t536,t537]
private def w549 : List Pattern := [t26,t27,t40,t41,t538]
private def w550 : List Pattern := [t26,t27,t40,t41,t110,t539]
private def w551 : List Pattern := [t91,t92,t121,t540]
private def w552 : List Pattern := [t23,t24,t541]
private def w553 : List Pattern := [t26,t27,t40,t41,t119,t381,t542]
private def w554 : List Pattern := [t91,t92,t66,t67,t543]
private def w555 : List Pattern := [t91,t92,t65,t544]
private def w556 : List Pattern := [t91,t92,t3,t297,t421,t422,t525,t526]
private def w557 : List Pattern := [t26,t27,t40,t41,t113,t162,t163]
private def w558 : List Pattern := [t26,t27,t40,t41,t545]
private def w559 : List Pattern := [t26,t27,t40,t41,t110,t162,t163]
private def w560 : List Pattern := [t26,t27,t40,t41,t546]
private def w561 : List Pattern := [t91,t92,t97,t98,t547]
private def w562 : List Pattern := [t26,t27,t40,t41,t113,t548]
private def w563 : List Pattern := [t91,t92,t17,t18,t151,t205,t549]
private def w564 : List Pattern := [t91,t92,t3,t297,t421,t550]
private def w565 : List Pattern := [t551]
private def w566 : List Pattern := [t29,t397,t398]
private def w567 : List Pattern := [t26,t27,t40,t41,t113,t552]
private def w568 : List Pattern := [t26,t27,t40,t41,t42,t553]
private def w569 : List Pattern := [t91,t92,t97,t98,t554]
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
private def b0_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 0 13 w156 w157) (Row314RegisteredPathCover.Tree.branch (leaf 4096 14 w54 w28) (leaf 12288 14 w54 w179))) (Row314RegisteredPathCover.Tree.branch (leaf 2048 13 w1 w128) (leaf 6144 13 w54 w179))) (Row314RegisteredPathCover.Tree.branch (leaf 1024 12 w1 w128) (leaf 3072 12 w54 w150)))
private theorem p0_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 1024 :=
  cover inv provides shifted (by decide +kernel) b0_10 0 1024 (by decide +kernel)
private def b512_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 512 15 w54 w216) (Row314RegisteredPathCover.Tree.branch (leaf 16896 16 w54 w278) (leaf 49664 16 w1 w128))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8704 18 w1 w128) (leaf 139776 18 w54 w278)) (leaf 74240 17 w54 w193)) (leaf 41472 16 w54 w216)) (leaf 25088 15 w54 w126)))
private theorem p512_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 512 8192 :=
  cover inv provides shifted (by decide +kernel) b512_13 512 8192 (by decide +kernel)
private def b4608_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4608 15 w54 w226) (Row314RegisteredPathCover.Tree.branch (leaf 20992 16 w5 w264) (Row314RegisteredPathCover.Tree.branch (leaf 53760 17 w54 w126) (Row314RegisteredPathCover.Tree.branch (leaf 119296 18 w54 w216) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 250368 20 w1 w418) (leaf 774656 20 w1 w85)) (leaf 512512 19 w54 w407))))))
private theorem p4608_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4608 16384 :=
  cover inv provides shifted (by decide +kernel) b4608_14 4608 16384 (by decide +kernel)
private def b12800_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12800 16 w1 w278) (leaf 45568 16 w1 w298)) (leaf 29184 15 w5 w264))
private theorem p12800_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12800 16384 :=
  cover inv provides shifted (by decide +kernel) b12800_14 12800 16384 (by decide +kernel)
private theorem p4608_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4608 8192 :=
  halves 4608 8192 (p4608_14 inv) (p12800_14 inv)
private theorem p512_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 512 4096 :=
  halves 512 4096 (p512_13 inv) (p4608_13 inv)
private def b2560_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2560 12 w1 w144)
private theorem p2560_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2560 4096 :=
  cover inv provides shifted (by decide +kernel) b2560_12 2560 4096 (by decide +kernel)
private theorem p512_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 512 2048 :=
  halves 512 2048 (p512_12 inv) (p2560_12 inv)
private def b1536_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1536 11 w1 w66)
private theorem p1536_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1536 2048 :=
  cover inv provides shifted (by decide +kernel) b1536_11 1536 2048 (by decide +kernel)
private theorem p512_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 512 1024 :=
  halves 512 1024 (p512_11 inv) (p1536_11 inv)
private theorem p0_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 512 :=
  halves 0 512 (p0_10 inv) (p512_10 inv)
private def b256_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 256 12 w1 w97) (leaf 2304 12 w1 w142)) (Row314RegisteredPathCover.Tree.branch (leaf 1280 12 w5 w28) (Row314RegisteredPathCover.Tree.branch (leaf 3328 13 w1 w85) (leaf 7424 13 w1 w97))))
private theorem p256_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256 1024 :=
  cover inv provides shifted (by decide +kernel) b256_10 256 1024 (by decide +kernel)
private def b768_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 768 14 w187 w51) (leaf 8960 14 w54 w171)) (Row314RegisteredPathCover.Tree.branch (leaf 4864 14 w1 w97) (leaf 13056 14 w1 w210)))
private theorem p768_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 768 4096 :=
  cover inv provides shifted (by decide +kernel) b768_12 768 4096 (by decide +kernel)
private def b2816_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2816 14 w31 w157) (Row314RegisteredPathCover.Tree.branch (leaf 11008 15 w1 w236) (leaf 27392 15 w11 w39)))
private theorem p2816_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2816 8192 :=
  cover inv provides shifted (by decide +kernel) b2816_13 2816 8192 (by decide +kernel)
private def b6912_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6912 15 w54 w126) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23296 17 w54 w312) (Row314RegisteredPathCover.Tree.branch (leaf 88832 18 w54 w153) (leaf 219904 18 w54 w228))) (Row314RegisteredPathCover.Tree.branch (leaf 56064 17 w1 w128) (leaf 121600 17 w54 w335)))) (Row314RegisteredPathCover.Tree.branch (leaf 15104 15 w1 w128) (leaf 31488 15 w54 w179)))
private theorem p6912_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6912 8192 :=
  cover inv provides shifted (by decide +kernel) b6912_13 6912 8192 (by decide +kernel)
private theorem p2816_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2816 4096 :=
  halves 2816 4096 (p2816_13 inv) (p6912_13 inv)
private theorem p768_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 768 2048 :=
  halves 768 2048 (p768_12 inv) (p2816_12 inv)
private def b1792_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1792 11 w1 w119)
private theorem p1792_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1792 2048 :=
  cover inv provides shifted (by decide +kernel) b1792_11 1792 2048 (by decide +kernel)
private theorem p768_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 768 1024 :=
  halves 768 1024 (p768_11 inv) (p1792_11 inv)
private theorem p256_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256 512 :=
  halves 256 512 (p256_10 inv) (p768_10 inv)
private theorem p0_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 256 :=
  halves 0 256 (p0_9 inv) (p256_9 inv)
private def b128_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 128 11 w1 w97) (leaf 1152 11 w1 w85)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 640 14 w1 w97) (leaf 8832 14 w1 w85)) (leaf 4736 13 w54 w171)) (Row314RegisteredPathCover.Tree.branch (leaf 2688 13 w1 w97) (leaf 6784 13 w1 w85))) (leaf 1664 11 w54 w28)))
private theorem p128_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 128 512 :=
  cover inv provides shifted (by decide +kernel) b128_9 128 512 (by decide +kernel)
private def b384_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 384 10 w1 w85) (leaf 896 10 w1 w97))
private theorem p384_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 384 512 :=
  cover inv provides shifted (by decide +kernel) b384_9 384 512 (by decide +kernel)
private theorem p128_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 128 256 :=
  halves 128 256 (p128_9 inv) (p384_9 inv)
private theorem p0_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 128 :=
  halves 0 128 (p0_8 inv) (p128_8 inv)
private def b64_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 64 13 w1 w97) (leaf 4160 13 w1 w85)) (leaf 2112 12 w1 w139))
private theorem p64_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64 2048 :=
  cover inv provides shifted (by decide +kernel) b64_11 64 2048 (by decide +kernel)
private def b1088_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1088 16 w1 w102) (leaf 33856 16 w1 w139)) (Row314RegisteredPathCover.Tree.branch (leaf 17472 16 w187 w84) (leaf 50240 16 w163 w51))) (Row314RegisteredPathCover.Tree.branch (leaf 9280 15 w1 w139) (leaf 25664 15 w1 w102))) (Row314RegisteredPathCover.Tree.branch (leaf 5184 14 w1 w139) (leaf 13376 14 w1 w102)))
private theorem p1088_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1088 4096 :=
  cover inv provides shifted (by decide +kernel) b1088_12 1088 4096 (by decide +kernel)
private def b3136_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3136 15 w1 w97) (leaf 19520 15 w1 w251)) (leaf 11328 14 w54 w28)) (leaf 7232 13 w1 w139))
private theorem p3136_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3136 4096 :=
  cover inv provides shifted (by decide +kernel) b3136_12 3136 4096 (by decide +kernel)
private theorem p1088_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1088 2048 :=
  halves 1088 2048 (p1088_12 inv) (p3136_12 inv)
private theorem p64_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64 1024 :=
  halves 64 1024 (p64_11 inv) (p1088_11 inv)
private def b576_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 576 12 w11 w126) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2624 15 w11 w85) (leaf 19008 15 w11 w249)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10816 16 w11 w249) (leaf 43584 16 w11 w296)) (leaf 27200 15 w1 w153))) (Row314RegisteredPathCover.Tree.branch (leaf 6720 14 w1 w153) (leaf 14912 14 w11 w214))))
private theorem p576_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 576 2048 :=
  cover inv provides shifted (by decide +kernel) b576_11 576 2048 (by decide +kernel)
private def b1600_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1600 14 w11 w193) (leaf 9792 14 w11 w206)) (Row314RegisteredPathCover.Tree.branch (leaf 5696 14 w1 w197) (Row314RegisteredPathCover.Tree.branch (leaf 13888 15 w11 w193) (leaf 30272 15 w11 w206)))) (leaf 3648 12 w1 w153))
private theorem p1600_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1600 2048 :=
  cover inv provides shifted (by decide +kernel) b1600_11 1600 2048 (by decide +kernel)
private theorem p576_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 576 1024 :=
  halves 576 1024 (p576_11 inv) (p1600_11 inv)
private theorem p64_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64 512 :=
  halves 64 512 (p64_10 inv) (p576_10 inv)
private def b320_9 : Row314RegisteredPathCover.Tree Slot := (leaf 320 9 w1 w66)
private theorem p320_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 320 512 :=
  cover inv provides shifted (by decide +kernel) b320_9 320 512 (by decide +kernel)
private theorem p64_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64 256 :=
  halves 64 256 (p64_9 inv) (p320_9 inv)
private def b192_11 : Row314RegisteredPathCover.Tree Slot := (leaf 192 11 w1 w102)
private theorem p192_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 192 2048 :=
  cover inv provides shifted (by decide +kernel) b192_11 192 2048 (by decide +kernel)
private def b1216_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1216 17 w1 w277) (leaf 66752 17 w1 w268)) (leaf 33984 16 w70 w28)) (leaf 17600 15 w5 w228))
private theorem p1216_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1216 16384 :=
  cover inv provides shifted (by decide +kernel) b1216_14 1216 16384 (by decide +kernel)
private def b9408_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9408 18 w54 w126) (Row314RegisteredPathCover.Tree.branch (leaf 140480 19 w54 w385) (leaf 402624 19 w1 w400))) (leaf 74944 17 w54 w171)) (leaf 42176 16 w5 w28))
private theorem p9408_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9408 32768 :=
  cover inv provides shifted (by decide +kernel) b9408_15 9408 32768 (by decide +kernel)
private def b25792_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 25792 16 w260 w28) (Row314RegisteredPathCover.Tree.branch (leaf 58560 17 w5 w28) (Row314RegisteredPathCover.Tree.branch (leaf 124096 18 w1 w355) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 255168 21 w1 w400) (leaf 1303744 21 w68 w466)) (Row314RegisteredPathCover.Tree.branch (leaf 779456 21 w54 w458) (leaf 1828032 21 w54 w466))) (leaf 517312 19 w54 w216)))))
private theorem p25792_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25792 32768 :=
  cover inv provides shifted (by decide +kernel) b25792_15 25792 32768 (by decide +kernel)
private theorem p9408_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9408 16384 :=
  halves 9408 16384 (p9408_15 inv) (p25792_15 inv)
private theorem p1216_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1216 8192 :=
  halves 1216 8192 (p1216_14 inv) (p9408_14 inv)
private def b5312_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5312 15 w1 w228) (leaf 21696 15 w1 w254)) (Row314RegisteredPathCover.Tree.branch (leaf 13504 15 w54 w171) (Row314RegisteredPathCover.Tree.branch (leaf 29888 16 w1 w228) (leaf 62656 16 w1 w254))))
private theorem p5312_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5312 8192 :=
  cover inv provides shifted (by decide +kernel) b5312_13 5312 8192 (by decide +kernel)
private theorem p1216_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1216 4096 :=
  halves 1216 4096 (p1216_13 inv) (p5312_13 inv)
private def b3264_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3264 14 w54 w84) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11456 16 w54 w277) (leaf 44224 16 w54 w297)) (leaf 27840 15 w54 w263)))
private theorem p3264_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3264 8192 :=
  cover inv provides shifted (by decide +kernel) b3264_13 3264 8192 (by decide +kernel)
private def b7360_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7360 17 w54 w28) (leaf 72896 17 w54 w84)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 40128 19 w54 w84) (leaf 302272 19 w54 w28)) (Row314RegisteredPathCover.Tree.branch (leaf 171200 19 w72 w386) (leaf 433344 19 w1 w353))) (Row314RegisteredPathCover.Tree.branch (leaf 105664 18 w1 w353) (leaf 236736 18 w54 w28))))
private theorem p7360_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7360 32768 :=
  cover inv provides shifted (by decide +kernel) b7360_15 7360 32768 (by decide +kernel)
private def b23744_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 23744 16 w54 w84) (leaf 56512 16 w54 w28))
private theorem p23744_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23744 32768 :=
  cover inv provides shifted (by decide +kernel) b23744_15 23744 32768 (by decide +kernel)
private theorem p7360_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7360 16384 :=
  halves 7360 16384 (p7360_15 inv) (p23744_15 inv)
private def b15552_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15552 15 w54 w84) (leaf 31936 15 w54 w28))
private theorem p15552_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15552 16384 :=
  cover inv provides shifted (by decide +kernel) b15552_14 15552 16384 (by decide +kernel)
private theorem p7360_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7360 8192 :=
  halves 7360 8192 (p7360_14 inv) (p15552_14 inv)
private theorem p3264_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3264 4096 :=
  halves 3264 4096 (p3264_13 inv) (p7360_13 inv)
private theorem p1216_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1216 2048 :=
  halves 1216 2048 (p1216_12 inv) (p3264_12 inv)
private theorem p192_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 192 1024 :=
  halves 192 1024 (p192_11 inv) (p1216_11 inv)
private def b704_10 : Row314RegisteredPathCover.Tree Slot := (leaf 704 10 w68 w6)
private theorem p704_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 704 1024 :=
  cover inv provides shifted (by decide +kernel) b704_10 704 1024 (by decide +kernel)
private theorem p192_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 192 512 :=
  halves 192 512 (p192_10 inv) (p704_10 inv)
private def b448_10 : Row314RegisteredPathCover.Tree Slot := (leaf 448 10 w1 w7)
private theorem p448_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 448 1024 :=
  cover inv provides shifted (by decide +kernel) b448_10 448 1024 (by decide +kernel)
private def b960_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 960 16 w68 w6) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 33728 19 w1 w352) (leaf 295872 19 w11 w226)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 164800 20 w1 w352) (leaf 689088 20 w11 w226)) (leaf 426944 19 w1 w334))) (Row314RegisteredPathCover.Tree.branch (leaf 99264 18 w1 w352) (leaf 230336 18 w54 w39))))
private theorem p960_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 960 32768 :=
  cover inv provides shifted (by decide +kernel) b960_15 960 32768 (by decide +kernel)
private def b17344_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17344 20 w11 w409) (Row314RegisteredPathCover.Tree.branch (leaf 541632 21 w1 w354) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1590208 23 w1 w501) (leaf 5784512 23 w1 w277)) (leaf 3687360 22 w68 w6)))) (leaf 279488 19 w1 w319))
private theorem p17344_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17344 262144 :=
  cover inv provides shifted (by decide +kernel) b17344_18 17344 262144 (by decide +kernel)
private def b148416_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 148416 19 w68 w6) (Row314RegisteredPathCover.Tree.branch (leaf 410560 20 w54 w306) (leaf 934848 20 w1 w319)))
private theorem p148416_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 148416 262144 :=
  cover inv provides shifted (by decide +kernel) b148416_18 148416 262144 (by decide +kernel)
private theorem p17344_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17344 131072 :=
  halves 17344 131072 (p17344_18 inv) (p148416_18 inv)
private def b82880_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 82880 18 w1 w319) (leaf 213952 18 w68 w6))
private theorem p82880_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82880 131072 :=
  cover inv provides shifted (by decide +kernel) b82880_17 82880 131072 (by decide +kernel)
private theorem p17344_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17344 65536 :=
  halves 17344 65536 (p17344_17 inv) (p82880_17 inv)
private def b50112_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 50112 17 w1 w319) (Row314RegisteredPathCover.Tree.branch (leaf 115648 18 w1 w354) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 246720 20 w1 w85) (leaf 771008 20 w1 w251)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 508864 21 w1 w85) (leaf 1557440 21 w1 w469)) (leaf 1033152 20 w54 w384)))))
private theorem p50112_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 50112 65536 :=
  cover inv provides shifted (by decide +kernel) b50112_16 50112 65536 (by decide +kernel)
private theorem p17344_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17344 32768 :=
  halves 17344 32768 (p17344_16 inv) (p50112_16 inv)
private theorem p960_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 960 16384 :=
  halves 960 16384 (p960_15 inv) (p17344_15 inv)
private def b9152_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9152 17 w1 w306) (leaf 74688 17 w1 w268)) (leaf 41920 16 w1 w254)) (leaf 25536 15 w68 w6))
private theorem p9152_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9152 16384 :=
  cover inv provides shifted (by decide +kernel) b9152_14 9152 16384 (by decide +kernel)
private theorem p960_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 960 8192 :=
  halves 960 8192 (p960_14 inv) (p9152_14 inv)
private def b5056_13 : Row314RegisteredPathCover.Tree Slot := (leaf 5056 13 w1 w128)
private theorem p5056_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5056 8192 :=
  cover inv provides shifted (by decide +kernel) b5056_13 5056 8192 (by decide +kernel)
private theorem p960_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 960 4096 :=
  halves 960 4096 (p960_13 inv) (p5056_13 inv)
private def b3008_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3008 13 w68 w6) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7104 17 w31 w51) (leaf 72640 17 w11 w325)) (leaf 39872 16 w1 w128)) (leaf 23488 15 w54 w18)) (Row314RegisteredPathCover.Tree.branch (leaf 15296 15 w1 w128) (Row314RegisteredPathCover.Tree.branch (leaf 31680 16 w11 w206) (leaf 64448 16 w11 w126)))))
private theorem p3008_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3008 4096 :=
  cover inv provides shifted (by decide +kernel) b3008_12 3008 4096 (by decide +kernel)
private theorem p960_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 960 2048 :=
  halves 960 2048 (p960_12 inv) (p3008_12 inv)
private def b1984_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1984 16 w1 w268) (leaf 34752 16 w1 w277)) (leaf 18368 15 w1 w119)) (Row314RegisteredPathCover.Tree.branch (leaf 10176 15 w1 w144) (leaf 26560 15 w260 w261)))
private theorem p1984_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1984 8192 :=
  cover inv provides shifted (by decide +kernel) b1984_13 1984 8192 (by decide +kernel)
private def b6080_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6080 18 w1 w144) (Row314RegisteredPathCover.Tree.branch (leaf 137152 19 w54 w384) (Row314RegisteredPathCover.Tree.branch (leaf 399296 20 w1 w119) (leaf 923584 20 w1 w443)))) (leaf 71616 17 w31 w28)) (leaf 38848 16 w1 w128))
private theorem p6080_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6080 32768 :=
  cover inv provides shifted (by decide +kernel) b6080_15 6080 32768 (by decide +kernel)
private def b22464_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 22464 16 w54 w28) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 55232 18 w1 w128) (leaf 186304 18 w1 w359)) (leaf 120768 17 w1 w334)))
private theorem p22464_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22464 32768 :=
  cover inv provides shifted (by decide +kernel) b22464_15 22464 32768 (by decide +kernel)
private theorem p6080_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6080 16384 :=
  halves 6080 16384 (p6080_15 inv) (p22464_15 inv)
private def b14272_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14272 15 w54 w18) (leaf 30656 15 w1 w128))
private theorem p14272_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14272 16384 :=
  cover inv provides shifted (by decide +kernel) b14272_14 14272 16384 (by decide +kernel)
private theorem p6080_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6080 8192 :=
  halves 6080 8192 (p6080_14 inv) (p14272_14 inv)
private theorem p1984_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1984 4096 :=
  halves 1984 4096 (p1984_13 inv) (p6080_13 inv)
private def b4032_12 : Row314RegisteredPathCover.Tree Slot := (leaf 4032 12 w68 w6)
private theorem p4032_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4032 4096 :=
  cover inv provides shifted (by decide +kernel) b4032_12 4032 4096 (by decide +kernel)
private theorem p1984_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1984 2048 :=
  halves 1984 2048 (p1984_12 inv) (p4032_12 inv)
private theorem p960_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 960 1024 :=
  halves 960 1024 (p960_11 inv) (p1984_11 inv)
private theorem p448_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 448 512 :=
  halves 448 512 (p448_10 inv) (p960_10 inv)
private theorem p192_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 192 256 :=
  halves 192 256 (p192_9 inv) (p448_9 inv)
private theorem p64_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64 128 :=
  halves 64 128 (p64_8 inv) (p192_8 inv)
private theorem p0_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 64 :=
  halves 0 64 (p0_7 inv) (p64_7 inv)
private def b32_6 : Row314RegisteredPathCover.Tree Slot := (leaf 32 6 w1 w21)
private theorem p32_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32 64 :=
  cover inv provides shifted (by decide +kernel) b32_6 32 64 (by decide +kernel)
private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 32 :=
  halves 0 32 (p0_6 inv) (p32_6 inv)
private def b16_5 : Row314RegisteredPathCover.Tree Slot := (leaf 16 5 w1 w8)
private theorem p16_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16 32 :=
  cover inv provides shifted (by decide +kernel) b16_5 16 32 (by decide +kernel)
private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 16 :=
  halves 0 16 (p0_5 inv) (p16_5 inv)
private def b8_4 : Row314RegisteredPathCover.Tree Slot := (leaf 8 4 w2 w1)
private theorem p8_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8 16 :=
  cover inv provides shifted (by decide +kernel) b8_4 8 16 (by decide +kernel)
private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 8 :=
  halves 0 8 (p0_4 inv) (p8_4 inv)
private def b4_4 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4 5 w1 w7) (Row314RegisteredPathCover.Tree.branch (leaf 20 6 w1 w19) (Row314RegisteredPathCover.Tree.branch (leaf 52 7 w1 w29) (Row314RegisteredPathCover.Tree.branch (leaf 116 8 w1 w45) (leaf 244 8 w11 w52)))))
private theorem p4_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 16 :=
  cover inv provides shifted (by decide +kernel) b4_4 4 16 (by decide +kernel)
private def b12_6 : Row314RegisteredPathCover.Tree Slot := (leaf 12 6 w1 w7)
private theorem p12_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12 64 :=
  cover inv provides shifted (by decide +kernel) b12_6 12 64 (by decide +kernel)
private def b44_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 44 8 w1 w34) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 172 10 w1 w45) (leaf 684 10 w1 w92)) (Row314RegisteredPathCover.Tree.branch (leaf 428 10 w1 w86) (Row314RegisteredPathCover.Tree.branch (leaf 940 11 w1 w45) (leaf 1964 11 w1 w92)))))
private theorem p44_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44 128 :=
  cover inv provides shifted (by decide +kernel) b44_7 44 128 (by decide +kernel)
private def b108_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 108 8 w11 w42) (Row314RegisteredPathCover.Tree.branch (leaf 236 9 w1 w63) (leaf 492 9 w1 w42)))
private theorem p108_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 108 128 :=
  cover inv provides shifted (by decide +kernel) b108_7 108 128 (by decide +kernel)
private theorem p44_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44 64 :=
  halves 44 64 (p44_7 inv) (p108_7 inv)
private theorem p12_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12 32 :=
  halves 12 32 (p12_6 inv) (p44_6 inv)
private def b28_6 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 28 9 w54 w55) (Row314RegisteredPathCover.Tree.branch (leaf 284 10 w43 w84) (leaf 796 10 w1 w7))) (leaf 156 8 w43 w48)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 92 9 w11 w57) (leaf 348 9 w68 w6)) (leaf 220 8 w1 w7)))
private theorem p28_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28 64 :=
  cover inv provides shifted (by decide +kernel) b28_6 28 64 (by decide +kernel)
private def b60_7 : Row314RegisteredPathCover.Tree Slot := (leaf 60 7 w1 w7)
private theorem p60_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60 128 :=
  cover inv provides shifted (by decide +kernel) b60_7 60 128 (by decide +kernel)
private def b124_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 124 9 w43 w58) (leaf 380 9 w1 w69))
private theorem p124_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 124 256 :=
  cover inv provides shifted (by decide +kernel) b124_8 124 256 (by decide +kernel)
private def b252_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 252 11 w1 w69) (Row314RegisteredPathCover.Tree.branch (leaf 1276 12 w11 w131) (leaf 3324 12 w1 w151))) (leaf 764 10 w1 w95))
private theorem p252_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 252 512 :=
  cover inv provides shifted (by decide +kernel) b252_9 252 512 (by decide +kernel)
private def b508_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 508 10 w1 w69) (Row314RegisteredPathCover.Tree.branch (leaf 1020 11 w1 w111) (Row314RegisteredPathCover.Tree.branch (leaf 2044 12 w1 w138) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4092 15 w1 w225) (leaf 20476 15 w1 w215)) (leaf 12284 14 w11 w55)) (Row314RegisteredPathCover.Tree.branch (leaf 8188 14 w1 w200) (leaf 16380 14 w1 w215))))))
private theorem p508_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 508 512 :=
  cover inv provides shifted (by decide +kernel) b508_9 508 512 (by decide +kernel)
private theorem p252_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 252 256 :=
  halves 252 256 (p252_9 inv) (p508_9 inv)
private theorem p124_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 124 128 :=
  halves 124 128 (p124_8 inv) (p252_8 inv)
private theorem p60_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60 64 :=
  halves 60 64 (p60_7 inv) (p124_7 inv)
private theorem p28_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28 32 :=
  halves 28 32 (p28_6 inv) (p60_6 inv)
private theorem p12_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12 16 :=
  halves 12 16 (p12_5 inv) (p28_5 inv)
private theorem p4_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4 8 :=
  halves 4 8 (p4_4 inv) (p12_4 inv)
private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 4 :=
  halves 0 4 (p0_3 inv) (p4_3 inv)
private def b2_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2 9 w43 w53) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 258 12 w31 w51) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2306 14 w1 w53) (leaf 10498 14 w78 w208)) (Row314RegisteredPathCover.Tree.branch (leaf 6402 14 w198 w199) (leaf 14594 14 w43 w44)))) (leaf 1282 11 w1 w33)) (leaf 770 10 w11 w96)))
private theorem p2_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 256 :=
  cover inv provides shifted (by decide +kernel) b2_8 2 256 (by decide +kernel)
private def b130_9 : Row314RegisteredPathCover.Tree Slot := (leaf 130 9 w1 w33)
private theorem p130_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 130 512 :=
  cover inv provides shifted (by decide +kernel) b130_9 130 512 (by decide +kernel)
private def b386_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 386 12 w43 w53) (leaf 2434 12 w1 w124)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1410 13 w1 w124) (leaf 5506 13 w1 w101)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3458 14 w1 w124) (leaf 11650 14 w1 w101)) (leaf 7554 13 w43 w53))))
private theorem p386_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 386 1024 :=
  cover inv provides shifted (by decide +kernel) b386_10 386 1024 (by decide +kernel)
private def b898_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 898 14 w1 w188) (Row314RegisteredPathCover.Tree.branch (leaf 9090 15 w1 w234) (Row314RegisteredPathCover.Tree.branch (leaf 25474 16 w78 w285) (leaf 58242 16 w31 w301)))) (leaf 4994 13 w31 w76)) (leaf 2946 12 w120 w148)) (leaf 1922 11 w43 w53))
private theorem p898_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 898 1024 :=
  cover inv provides shifted (by decide +kernel) b898_10 898 1024 (by decide +kernel)
private theorem p386_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 386 512 :=
  halves 386 512 (p386_10 inv) (p898_10 inv)
private theorem p130_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 130 256 :=
  halves 130 256 (p130_9 inv) (p386_9 inv)
private theorem p2_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 128 :=
  halves 2 128 (p2_8 inv) (p130_8 inv)
private def b66_7 : Row314RegisteredPathCover.Tree Slot := (leaf 66 7 w31 w32)
private theorem p66_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66 128 :=
  cover inv provides shifted (by decide +kernel) b66_7 66 128 (by decide +kernel)
private theorem p2_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 64 :=
  halves 2 64 (p2_7 inv) (p66_7 inv)
private def b34_6 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 34 8 w1 w35) (leaf 162 8 w1 w49)) (leaf 98 7 w1 w33))
private theorem p34_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 34 64 :=
  cover inv provides shifted (by decide +kernel) b34_6 34 64 (by decide +kernel)
private theorem p2_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 32 :=
  halves 2 32 (p2_6 inv) (p34_6 inv)
private def b18_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18 9 w11 w28) (leaf 274 9 w38 w39)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 146 10 w43 w81) (Row314RegisteredPathCover.Tree.branch (leaf 658 11 w1 w108) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1682 13 w38 w39) (leaf 5778 13 w43 w178)) (leaf 3730 12 w1 w96)))) (leaf 402 9 w43 w28)))
private theorem p18_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18 128 :=
  cover inv provides shifted (by decide +kernel) b18_7 18 128 (by decide +kernel)
private def b82_8 : Row314RegisteredPathCover.Tree Slot := (leaf 82 8 w38 w39)
private theorem p82_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82 256 :=
  cover inv provides shifted (by decide +kernel) b82_8 82 256 (by decide +kernel)
private def b210_12 : Row314RegisteredPathCover.Tree Slot := (leaf 210 12 w1 w123)
private theorem p210_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 210 4096 :=
  cover inv provides shifted (by decide +kernel) b210_12 210 4096 (by decide +kernel)
private def b2258_13 : Row314RegisteredPathCover.Tree Slot := (leaf 2258 13 w1 w162)
private theorem p2258_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2258 8192 :=
  cover inv provides shifted (by decide +kernel) b2258_13 2258 8192 (by decide +kernel)
private def b6354_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6354 16 w198 w270) (Row314RegisteredPathCover.Tree.branch (leaf 39122 17 w1 w112) (leaf 104658 17 w1 w92))) (Row314RegisteredPathCover.Tree.branch (leaf 22738 16 w1 w92) (leaf 55506 16 w1 w112)))
private theorem p6354_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6354 16384 :=
  cover inv provides shifted (by decide +kernel) b6354_14 6354 16384 (by decide +kernel)
private def b14546_15 : Row314RegisteredPathCover.Tree Slot := (leaf 14546 15 w1 w239)
private theorem p14546_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14546 32768 :=
  cover inv provides shifted (by decide +kernel) b14546_15 14546 32768 (by decide +kernel)
private def b30930_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30930 18 w222 w91) (leaf 162002 18 w78 w32)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 96466 19 w1 w380) (Row314RegisteredPathCover.Tree.branch (leaf 358610 20 w1 w112) (leaf 882898 20 w1 w356))) (Row314RegisteredPathCover.Tree.branch (leaf 227538 19 w1 w390) (leaf 489682 19 w78 w32))))
private theorem p30930_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30930 65536 :=
  cover inv provides shifted (by decide +kernel) b30930_16 30930 65536 (by decide +kernel)
private def b63698_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 63698 17 w50 w18) (Row314RegisteredPathCover.Tree.branch (leaf 129234 18 w1 w356) (leaf 260306 18 w1 w112)))
private theorem p63698_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63698 65536 :=
  cover inv provides shifted (by decide +kernel) b63698_16 63698 65536 (by decide +kernel)
private theorem p30930_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30930 32768 :=
  halves 30930 32768 (p30930_16 inv) (p63698_16 inv)
private theorem p14546_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14546 16384 :=
  halves 14546 16384 (p14546_15 inv) (p30930_15 inv)
private theorem p6354_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6354 8192 :=
  halves 6354 8192 (p6354_14 inv) (p14546_14 inv)
private theorem p2258_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2258 4096 :=
  halves 2258 4096 (p2258_13 inv) (p6354_13 inv)
private theorem p210_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 210 2048 :=
  halves 210 2048 (p210_12 inv) (p2258_12 inv)
private def b1234_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1234 15 w43 w219) (leaf 17618 15 w1 w241)) (leaf 9426 14 w1 w99))
private theorem p1234_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1234 8192 :=
  cover inv provides shifted (by decide +kernel) b1234_13 1234 8192 (by decide +kernel)
private def b5330_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5330 15 w1 w99) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 21714 17 w1 w311) (Row314RegisteredPathCover.Tree.branch (leaf 87250 18 w1 w351) (Row314RegisteredPathCover.Tree.branch (leaf 218322 19 w1 w389) (leaf 480466 19 w1 w404)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54482 18 w1 w311) (leaf 185554 18 w1 w7)) (leaf 120018 17 w1 w333))))
private theorem p5330_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5330 16384 :=
  cover inv provides shifted (by decide +kernel) b5330_14 5330 16384 (by decide +kernel)
private def b13522_14 : Row314RegisteredPathCover.Tree Slot := (leaf 13522 14 w17 w91)
private theorem p13522_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13522 16384 :=
  cover inv provides shifted (by decide +kernel) b13522_14 13522 16384 (by decide +kernel)
private theorem p5330_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5330 8192 :=
  halves 5330 8192 (p5330_14 inv) (p13522_14 inv)
private theorem p1234_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1234 4096 :=
  halves 1234 4096 (p1234_13 inv) (p5330_13 inv)
private def b3282_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3282 12 w43 w44)
private theorem p3282_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3282 4096 :=
  cover inv provides shifted (by decide +kernel) b3282_12 3282 4096 (by decide +kernel)
private theorem p1234_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1234 2048 :=
  halves 1234 2048 (p1234_12 inv) (p3282_12 inv)
private theorem p210_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 210 1024 :=
  halves 210 1024 (p210_11 inv) (p1234_11 inv)
private def b722_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 722 11 w43 w44) (leaf 1746 11 w1 w99))
private theorem p722_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 722 1024 :=
  cover inv provides shifted (by decide +kernel) b722_10 722 1024 (by decide +kernel)
private theorem p210_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 210 512 :=
  halves 210 512 (p210_10 inv) (p722_10 inv)
private def b466_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 466 10 w31 w44) (leaf 978 10 w1 w99))
private theorem p466_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 466 512 :=
  cover inv provides shifted (by decide +kernel) b466_9 466 512 (by decide +kernel)
private theorem p210_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 210 256 :=
  halves 210 256 (p210_9 inv) (p466_9 inv)
private theorem p82_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82 128 :=
  halves 82 128 (p82_8 inv) (p210_8 inv)
private theorem p18_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18 64 :=
  halves 18 64 (p18_7 inv) (p82_7 inv)
private def b50_6 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 50 7 w11 w28) (Row314RegisteredPathCover.Tree.branch (leaf 114 8 w43 w44) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 242 12 w31 w124) (leaf 2290 12 w1 w140)) (leaf 1266 11 w1 w112)) (leaf 754 10 w1 w94)) (leaf 498 9 w31 w76))))
private theorem p50_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 50 64 :=
  cover inv provides shifted (by decide +kernel) b50_6 50 64 (by decide +kernel)
private theorem p18_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18 32 :=
  halves 18 32 (p18_6 inv) (p50_6 inv)
private theorem p2_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 16 :=
  halves 2 16 (p2_5 inv) (p18_5 inv)
private def b10_5 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 10 6 w1 w16) (leaf 42 6 w1 w23))
private theorem p10_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10 32 :=
  cover inv provides shifted (by decide +kernel) b10_5 10 32 (by decide +kernel)
private def b26_5 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26 7 w1 w16) (leaf 90 7 w1 w23)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 58 9 w1 w23) (leaf 314 9 w1 w16)) (Row314RegisteredPathCover.Tree.branch (leaf 186 9 w60 w18) (leaf 442 9 w11 w48))) (Row314RegisteredPathCover.Tree.branch (leaf 122 8 w1 w23) (leaf 250 8 w1 w16))))
private theorem p26_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26 32 :=
  cover inv provides shifted (by decide +kernel) b26_5 26 32 (by decide +kernel)
private theorem p10_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10 16 :=
  halves 10 16 (p10_5 inv) (p26_5 inv)
private theorem p2_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 8 :=
  halves 2 8 (p2_4 inv) (p10_4 inv)
private def b6_6 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 6 7 w1 w7) (Row314RegisteredPathCover.Tree.branch (leaf 70 8 w1 w34) (Row314RegisteredPathCover.Tree.branch (leaf 198 9 w1 w61) (leaf 454 9 w1 w74))))
private theorem p6_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6 64 :=
  cover inv provides shifted (by decide +kernel) b6_6 6 64 (by decide +kernel)
private def b38_9 : Row314RegisteredPathCover.Tree Slot := (leaf 38 9 w1 w7)
private theorem p38_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38 512 :=
  cover inv provides shifted (by decide +kernel) b38_9 38 512 (by decide +kernel)
private def b294_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 294 11 w31 w24) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1318 14 w31 w192) (leaf 9510 14 w31 w205)) (Row314RegisteredPathCover.Tree.branch (leaf 5414 14 w1 w114) (leaf 13606 14 w31 w211))) (leaf 3366 12 w1 w34)))
private theorem p294_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 294 1024 :=
  cover inv provides shifted (by decide +kernel) b294_10 294 1024 (by decide +kernel)
private def b806_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 806 12 w104 w127) (Row314RegisteredPathCover.Tree.branch (leaf 2854 13 w1 w74) (leaf 6950 13 w1 w61))) (leaf 1830 11 w1 w34))
private theorem p806_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 806 1024 :=
  cover inv provides shifted (by decide +kernel) b806_10 806 1024 (by decide +kernel)
private theorem p294_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 294 512 :=
  halves 294 512 (p294_10 inv) (p806_10 inv)
private theorem p38_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38 256 :=
  halves 38 256 (p38_9 inv) (p294_9 inv)
private def b166_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 166 10 w17 w24) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 678 13 w1 w135) (leaf 4774 13 w1 w7)) (leaf 2726 12 w146 w147)) (Row314RegisteredPathCover.Tree.branch (leaf 1702 12 w1 w135) (leaf 3750 12 w1 w7))))
private theorem p166_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 166 512 :=
  cover inv provides shifted (by decide +kernel) b166_9 166 512 (by decide +kernel)
private def b422_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 422 11 w17 w76) (leaf 1446 11 w17 w24)) (leaf 934 10 w1 w7))
private theorem p422_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 422 512 :=
  cover inv provides shifted (by decide +kernel) b422_9 422 512 (by decide +kernel)
private theorem p166_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 166 256 :=
  halves 166 256 (p166_9 inv) (p422_9 inv)
private theorem p38_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38 128 :=
  halves 38 128 (p38_8 inv) (p166_8 inv)
private def b102_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 102 11 w1 w101) (Row314RegisteredPathCover.Tree.branch (leaf 1126 12 w1 w117) (leaf 3174 12 w1 w105))) (Row314RegisteredPathCover.Tree.branch (leaf 614 11 w1 w105) (leaf 1638 11 w1 w117)))
private theorem p102_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102 512 :=
  cover inv provides shifted (by decide +kernel) b102_9 102 512 (by decide +kernel)
private def b358_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 358 14 w1 w185) (leaf 8550 14 w1 w203)) (leaf 4454 13 w120 w24))
private theorem p358_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 358 4096 :=
  cover inv provides shifted (by decide +kernel) b358_12 358 4096 (by decide +kernel)
private def b2406_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2406 15 w222 w223) (leaf 18790 15 w222 w247)) (leaf 10598 14 w120 w24))
private theorem p2406_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2406 8192 :=
  cover inv provides shifted (by decide +kernel) b2406_13 2406 8192 (by decide +kernel)
private def b6502_17 : Row314RegisteredPathCover.Tree Slot := (leaf 6502 17 w120 w24)
private theorem p6502_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6502 131072 :=
  cover inv provides shifted (by decide +kernel) b6502_17 6502 131072 (by decide +kernel)
private def b72038_19 : Row314RegisteredPathCover.Tree Slot := (leaf 72038 19 w375 w376)
private theorem p72038_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 72038 524288 :=
  cover inv provides shifted (by decide +kernel) b72038_19 72038 524288 (by decide +kernel)
private def b334182_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 334182 21 w1 w452) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1382758 24 w46 w493) (leaf 9771366 24 w46 w223)) (Row314RegisteredPathCover.Tree.branch (leaf 5577062 24 w1 w470) (leaf 13965670 24 w1 w457))) (leaf 3479910 22 w1 w459)))
private theorem p334182_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 334182 1048576 :=
  cover inv provides shifted (by decide +kernel) b334182_20 334182 1048576 (by decide +kernel)
private def b858470_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 858470 21 w1 w459) (Row314RegisteredPathCover.Tree.branch (leaf 1907046 22 w1 w484) (leaf 4004198 22 w1 w470)))
private theorem p858470_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 858470 1048576 :=
  cover inv provides shifted (by decide +kernel) b858470_20 858470 1048576 (by decide +kernel)
private theorem p334182_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 334182 524288 :=
  halves 334182 524288 (p334182_20 inv) (p858470_20 inv)
private theorem p72038_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 72038 262144 :=
  halves 72038 262144 (p72038_19 inv) (p334182_19 inv)
private def b203110_18 : Row314RegisteredPathCover.Tree Slot := (leaf 203110 18 w1 w61)
private theorem p203110_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 203110 262144 :=
  cover inv provides shifted (by decide +kernel) b203110_18 203110 262144 (by decide +kernel)
private theorem p72038_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 72038 131072 :=
  halves 72038 131072 (p72038_18 inv) (p203110_18 inv)
private theorem p6502_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6502 65536 :=
  halves 6502 65536 (p6502_17 inv) (p72038_17 inv)
private def b39270_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 39270 18 w222 w344) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 170342 20 w1 w415) (Row314RegisteredPathCover.Tree.branch (leaf 694630 21 w1 w457) (leaf 1743206 21 w1 w470))) (leaf 432486 19 w222 w402))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 104806 19 w222 w247) (leaf 366950 19 w222 w399)) (leaf 235878 18 w120 w24)))
private theorem p39270_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 39270 65536 :=
  cover inv provides shifted (by decide +kernel) b39270_16 39270 65536 (by decide +kernel)
private theorem p6502_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6502 32768 :=
  halves 6502 32768 (p6502_16 inv) (p39270_16 inv)
private def b22886_15 : Row314RegisteredPathCover.Tree Slot := (leaf 22886 15 w1 w105)
private theorem p22886_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22886 32768 :=
  cover inv provides shifted (by decide +kernel) b22886_15 22886 32768 (by decide +kernel)
private theorem p6502_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6502 16384 :=
  halves 6502 16384 (p6502_15 inv) (p22886_15 inv)
private def b14694_18 : Row314RegisteredPathCover.Tree Slot := (leaf 14694 18 w1 w61)
private theorem p14694_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14694 262144 :=
  cover inv provides shifted (by decide +kernel) b14694_18 14694 262144 (by decide +kernel)
private def b145766_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 145766 23 w495 w496) (Row314RegisteredPathCover.Tree.branch (leaf 4340070 24 w46 w24) (leaf 12728678 24 w1 w114))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2242918 24 w31 w18) (leaf 10631526 24 w495 w496)) (leaf 6437222 23 w260 w127))) (leaf 1194342 21 w1 w462)) (leaf 670054 20 w31 w437))
private theorem p145766_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 145766 524288 :=
  cover inv provides shifted (by decide +kernel) b145766_19 145766 524288 (by decide +kernel)
private def b407910_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 407910 21 w222 w454) (leaf 1456486 21 w468 w18)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 932198 22 w1 w478) (leaf 3029350 22 w1 w74)) (leaf 1980774 21 w31 w417)))
private theorem p407910_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 407910 524288 :=
  cover inv provides shifted (by decide +kernel) b407910_19 407910 524288 (by decide +kernel)
private theorem p145766_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 145766 262144 :=
  halves 145766 262144 (p145766_19 inv) (p407910_19 inv)
private theorem p14694_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14694 131072 :=
  halves 14694 131072 (p14694_18 inv) (p145766_18 inv)
private def b80230_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 80230 19 w46 w377) (Row314RegisteredPathCover.Tree.branch (leaf 342374 20 w222 w402) (leaf 866662 20 w222 w376)))
private theorem p80230_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 80230 262144 :=
  cover inv provides shifted (by decide +kernel) b80230_18 80230 262144 (by decide +kernel)
private def b211302_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 211302 20 w222 w417) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 735590 22 w46 w377) (leaf 2832742 22 w222 w488)) (Row314RegisteredPathCover.Tree.branch (leaf 1784166 22 w481 w24) (leaf 3881318 22 w481 w18)))) (leaf 473446 19 w1 w61))
private theorem p211302_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211302 262144 :=
  cover inv provides shifted (by decide +kernel) b211302_18 211302 262144 (by decide +kernel)
private theorem p80230_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 80230 131072 :=
  halves 80230 131072 (p80230_18 inv) (p211302_18 inv)
private theorem p14694_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14694 65536 :=
  halves 14694 65536 (p14694_17 inv) (p80230_17 inv)
private def b47462_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 47462 18 w222 w344) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 178534 21 w1 w451) (leaf 1227110 21 w1 w463)) (Row314RegisteredPathCover.Tree.branch (leaf 702822 21 w120 w18) (Row314RegisteredPathCover.Tree.branch (leaf 1751398 22 w222 w247) (leaf 3848550 22 w222 w493)))) (Row314RegisteredPathCover.Tree.branch (leaf 440678 20 w46 w147) (leaf 964966 20 w445 w376))))
private theorem p47462_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47462 131072 :=
  cover inv provides shifted (by decide +kernel) b47462_17 47462 131072 (by decide +kernel)
private def b112998_17 : Row314RegisteredPathCover.Tree Slot := (leaf 112998 17 w1 w61)
private theorem p112998_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 112998 131072 :=
  cover inv provides shifted (by decide +kernel) b112998_17 112998 131072 (by decide +kernel)
private theorem p47462_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47462 65536 :=
  halves 47462 65536 (p47462_17 inv) (p112998_17 inv)
private theorem p14694_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14694 32768 :=
  halves 14694 32768 (p14694_16 inv) (p47462_16 inv)
private def b31078_15 : Row314RegisteredPathCover.Tree Slot := (leaf 31078 15 w120 w24)
private theorem p31078_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31078 32768 :=
  cover inv provides shifted (by decide +kernel) b31078_15 31078 32768 (by decide +kernel)
private theorem p14694_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14694 16384 :=
  halves 14694 16384 (p14694_15 inv) (p31078_15 inv)
private theorem p6502_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6502 8192 :=
  halves 6502 8192 (p6502_14 inv) (p14694_14 inv)
private theorem p2406_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2406 4096 :=
  halves 2406 4096 (p2406_13 inv) (p6502_13 inv)
private theorem p358_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 358 2048 :=
  halves 358 2048 (p358_12 inv) (p2406_12 inv)
private def b1382_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1382 11 w1 w114)
private theorem p1382_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1382 2048 :=
  cover inv provides shifted (by decide +kernel) b1382_11 1382 2048 (by decide +kernel)
private theorem p358_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 358 1024 :=
  halves 358 1024 (p358_11 inv) (p1382_11 inv)
private def b870_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 870 11 w31 w105) (leaf 1894 11 w120 w24))
private theorem p870_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 870 1024 :=
  cover inv provides shifted (by decide +kernel) b870_10 870 1024 (by decide +kernel)
private theorem p358_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 358 512 :=
  halves 358 512 (p358_10 inv) (p870_10 inv)
private theorem p102_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102 256 :=
  halves 102 256 (p102_9 inv) (p358_9 inv)
private def b230_8 : Row314RegisteredPathCover.Tree Slot := (leaf 230 8 w1 w7)
private theorem p230_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 230 256 :=
  cover inv provides shifted (by decide +kernel) b230_8 230 256 (by decide +kernel)
private theorem p102_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102 128 :=
  halves 102 128 (p102_8 inv) (p230_8 inv)
private theorem p38_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38 64 :=
  halves 38 64 (p38_7 inv) (p102_7 inv)
private theorem p6_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6 32 :=
  halves 6 32 (p6_6 inv) (p38_6 inv)
private def b22_5 : Row314RegisteredPathCover.Tree Slot := (leaf 22 5 w11 w12)
private theorem p22_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22 32 :=
  cover inv provides shifted (by decide +kernel) b22_5 22 32 (by decide +kernel)
private theorem p6_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6 16 :=
  halves 6 16 (p6_5 inv) (p22_5 inv)
private def b14_4 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14 6 w17 w18) (leaf 46 6 w17 w24)) (leaf 30 5 w11 w14))
private theorem p14_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14 16 :=
  cover inv provides shifted (by decide +kernel) b14_4 14 16 (by decide +kernel)
private theorem p6_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6 8 :=
  halves 6 8 (p6_4 inv) (p14_4 inv)
private theorem p2_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2 4 :=
  halves 2 4 (p2_3 inv) (p6_3 inv)
private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 0 2 :=
  halves 0 2 (p0_2 inv) (p2_2 inv)
private def b1_3 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1 4 w0 w1) (leaf 9 4 w3 w1))
private theorem p1_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1 8 :=
  cover inv provides shifted (by decide +kernel) b1_3 1 8 (by decide +kernel)
private def b5_4 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5 6 w1 w15) (Row314RegisteredPathCover.Tree.branch (leaf 37 7 w1 w25) (leaf 101 7 w1 w34))) (leaf 21 5 w9 w10))
private theorem p5_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5 16 :=
  cover inv provides shifted (by decide +kernel) b5_4 5 16 (by decide +kernel)
private def b13_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13 14 w104 w183) (Row314RegisteredPathCover.Tree.branch (leaf 8205 15 w1 w80) (leaf 24589 15 w1 w18))) (leaf 4109 13 w169 w91)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2061 15 w1 w173) (leaf 18445 15 w1 w41)) (leaf 10253 14 w1 w107)) (leaf 6157 13 w1 w80)))
private theorem p13_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 2048 :=
  cover inv provides shifted (by decide +kernel) b13_11 13 2048 (by decide +kernel)
private def b1037_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1037 11 w1 w71)
private theorem p1037_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1037 2048 :=
  cover inv provides shifted (by decide +kernel) b1037_11 1037 2048 (by decide +kernel)
private theorem p13_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 1024 :=
  halves 13 1024 (p13_11 inv) (p1037_11 inv)
private def b525_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 525 14 w1 w113) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8717 16 w1 w134) (leaf 41485 16 w1 w292)) (Row314RegisteredPathCover.Tree.branch (leaf 25101 16 w1 w246) (Row314RegisteredPathCover.Tree.branch (leaf 57869 17 w1 w292) (leaf 123405 17 w1 w134)))))
private theorem p525_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 525 8192 :=
  cover inv provides shifted (by decide +kernel) b525_13 525 8192 (by decide +kernel)
private def b4621_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4621 15 w1 w227) (leaf 21005 15 w1 w113))
private theorem p4621_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4621 16384 :=
  cover inv provides shifted (by decide +kernel) b4621_14 4621 16384 (by decide +kernel)
private def b12813_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12813 16 w1 w113) (leaf 45581 16 w1 w227)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29197 17 w1 w113) (leaf 94733 17 w1 w227)) (Row314RegisteredPathCover.Tree.branch (leaf 61965 17 w104 w282) (Row314RegisteredPathCover.Tree.branch (leaf 127501 18 w1 w113) (leaf 258573 18 w1 w227)))))
private theorem p12813_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12813 16384 :=
  cover inv provides shifted (by decide +kernel) b12813_14 12813 16384 (by decide +kernel)
private theorem p4621_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4621 8192 :=
  halves 4621 8192 (p4621_14 inv) (p12813_14 inv)
private theorem p525_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 525 4096 :=
  halves 525 4096 (p525_13 inv) (p4621_13 inv)
private def b2573_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2573 12 w1 w71)
private theorem p2573_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2573 4096 :=
  cover inv provides shifted (by decide +kernel) b2573_12 2573 4096 (by decide +kernel)
private theorem p525_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 525 2048 :=
  halves 525 2048 (p525_12 inv) (p2573_12 inv)
private def b1549_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1549 17 w169 w183) (leaf 67085 17 w169 w186)) (leaf 34317 16 w104 w183)) (leaf 17933 15 w1 w243)) (leaf 9741 14 w1 w71))
private theorem p1549_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1549 8192 :=
  cover inv provides shifted (by decide +kernel) b1549_13 1549 8192 (by decide +kernel)
private def b5645_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5645 18 w1 w243) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 136717 20 w370 w183) (Row314RegisteredPathCover.Tree.branch (leaf 661005 21 w169 w59) (leaf 1709581 21 w169 w372))) (Row314RegisteredPathCover.Tree.branch (leaf 398861 20 w169 w7) (leaf 923149 20 w46 w76))))
private theorem p5645_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5645 131072 :=
  cover inv provides shifted (by decide +kernel) b5645_17 5645 131072 (by decide +kernel)
private def b71181_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 71181 20 w169 w255) (leaf 595469 20 w169 w227)) (leaf 333325 19 w1 w243)) (Row314RegisteredPathCover.Tree.branch (leaf 202253 19 w169 w388) (leaf 464397 19 w169 w227)))
private theorem p71181_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71181 131072 :=
  cover inv provides shifted (by decide +kernel) b71181_17 71181 131072 (by decide +kernel)
private theorem p5645_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5645 65536 :=
  halves 5645 65536 (p5645_17 inv) (p71181_17 inv)
private def b38413_16 : Row314RegisteredPathCover.Tree Slot := (leaf 38413 16 w1 w71)
private theorem p38413_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38413 65536 :=
  cover inv provides shifted (by decide +kernel) b38413_16 38413 65536 (by decide +kernel)
private theorem p5645_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5645 32768 :=
  halves 5645 32768 (p5645_16 inv) (p38413_16 inv)
private def b22029_15 : Row314RegisteredPathCover.Tree Slot := (leaf 22029 15 w169 w76)
private theorem p22029_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22029 32768 :=
  cover inv provides shifted (by decide +kernel) b22029_15 22029 32768 (by decide +kernel)
private theorem p5645_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5645 16384 :=
  halves 5645 16384 (p5645_15 inv) (p22029_15 inv)
private def b13837_15 : Row314RegisteredPathCover.Tree Slot := (leaf 13837 15 w1 w71)
private theorem p13837_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13837 32768 :=
  cover inv provides shifted (by decide +kernel) b13837_15 13837 32768 (by decide +kernel)
private def b30221_16 : Row314RegisteredPathCover.Tree Slot := (leaf 30221 16 w169 w76)
private theorem p30221_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30221 65536 :=
  cover inv provides shifted (by decide +kernel) b30221_16 30221 65536 (by decide +kernel)
private def b62989_18 : Row314RegisteredPathCover.Tree Slot := (leaf 62989 18 w1 w7)
private theorem p62989_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62989 262144 :=
  cover inv provides shifted (by decide +kernel) b62989_18 62989 262144 (by decide +kernel)
private def b194061_19 : Row314RegisteredPathCover.Tree Slot := (leaf 194061 19 w104 w173)
private theorem p194061_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 194061 524288 :=
  cover inv provides shifted (by decide +kernel) b194061_19 194061 524288 (by decide +kernel)
private def b456205_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 456205 25 w1 w235) (Row314RegisteredPathCover.Tree.branch (leaf 17233421 26 w133 w525) (Row314RegisteredPathCover.Tree.branch (leaf 50787853 27 w70 w282) (leaf 117896717 27 w141 w529)))) (leaf 8844813 24 w104 w524)) (Row314RegisteredPathCover.Tree.branch (leaf 4650509 24 w1 w235) (leaf 13039117 24 w133 w525))) (leaf 2553357 22 w141 w183))
private theorem p456205_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 456205 2097152 :=
  cover inv provides shifted (by decide +kernel) b456205_21 456205 2097152 (by decide +kernel)
private def b1504781_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1504781 24 w1 w227) (leaf 9893389 24 w1 w224)) (leaf 5699085 23 w1 w59)) (leaf 3601933 22 w1 w235))
private theorem p1504781_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1504781 2097152 :=
  cover inv provides shifted (by decide +kernel) b1504781_21 1504781 2097152 (by decide +kernel)
private theorem p456205_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 456205 1048576 :=
  halves 456205 1048576 (p456205_21 inv) (p1504781_21 inv)
private def b980493_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 980493 21 w1 w346) (leaf 2029069 21 w141 w183))
private theorem p980493_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 980493 1048576 :=
  cover inv provides shifted (by decide +kernel) b980493_20 980493 1048576 (by decide +kernel)
private theorem p456205_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 456205 524288 :=
  halves 456205 524288 (p456205_20 inv) (p980493_20 inv)
private theorem p194061_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 194061 262144 :=
  halves 194061 262144 (p194061_19 inv) (p456205_19 inv)
private theorem p62989_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62989 131072 :=
  halves 62989 131072 (p62989_18 inv) (p194061_18 inv)
private def b128525_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 128525 20 w1 w7) (leaf 652813 20 w54 w183))
private theorem p128525_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 128525 524288 :=
  cover inv provides shifted (by decide +kernel) b128525_19 128525 524288 (by decide +kernel)
private def b390669_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 390669 22 w1 w373) (leaf 2487821 22 w169 w173)) (Row314RegisteredPathCover.Tree.branch (leaf 1439245 22 w54 w183) (Row314RegisteredPathCover.Tree.branch (leaf 3536397 23 w169 w173) (leaf 7730701 23 w1 w373)))) (Row314RegisteredPathCover.Tree.branch (leaf 914957 21 w141 w91) (leaf 1963533 21 w1 w373)))
private theorem p390669_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 390669 524288 :=
  cover inv provides shifted (by decide +kernel) b390669_19 390669 524288 (by decide +kernel)
private theorem p128525_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 128525 262144 :=
  halves 128525 262144 (p128525_19 inv) (p390669_19 inv)
private def b259597_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 259597 20 w141 w195) (Row314RegisteredPathCover.Tree.branch (leaf 783885 21 w141 w76) (Row314RegisteredPathCover.Tree.branch (leaf 1832461 22 w483 w51) (Row314RegisteredPathCover.Tree.branch (leaf 3929613 23 w331 w51) (leaf 8123917 23 w141 w514))))) (leaf 521741 19 w1 w7))
private theorem p259597_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 259597 262144 :=
  cover inv provides shifted (by decide +kernel) b259597_18 259597 262144 (by decide +kernel)
private theorem p128525_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 128525 131072 :=
  halves 128525 131072 (p128525_18 inv) (p259597_18 inv)
private theorem p62989_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62989 65536 :=
  halves 62989 65536 (p62989_17 inv) (p128525_17 inv)
private theorem p30221_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30221 32768 :=
  halves 30221 32768 (p30221_16 inv) (p62989_16 inv)
private theorem p13837_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13837 16384 :=
  halves 13837 16384 (p13837_15 inv) (p30221_15 inv)
private theorem p5645_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5645 8192 :=
  halves 5645 8192 (p5645_14 inv) (p13837_14 inv)
private theorem p1549_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1549 4096 :=
  halves 1549 4096 (p1549_13 inv) (p5645_13 inv)
private def b3597_13 : Row314RegisteredPathCover.Tree Slot := (leaf 3597 13 w1 w71)
private theorem p3597_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3597 8192 :=
  cover inv provides shifted (by decide +kernel) b3597_13 3597 8192 (by decide +kernel)
private def b7693_16 : Row314RegisteredPathCover.Tree Slot := (leaf 7693 16 w104 w91)
private theorem p7693_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7693 65536 :=
  cover inv provides shifted (by decide +kernel) b7693_16 7693 65536 (by decide +kernel)
private def b40461_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 40461 21 w1 w71) (leaf 1089037 21 w1 w403)) (leaf 564749 20 w1 w412)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 302605 22 w1 w476) (leaf 2399757 22 w1 w328)) (leaf 1351181 21 w1 w246)) (leaf 826893 20 w1 w403)))
private theorem p40461_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40461 262144 :=
  cover inv provides shifted (by decide +kernel) b40461_18 40461 262144 (by decide +kernel)
private def b171533_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 171533 20 w1 w327) (leaf 695821 20 w104 w37)) (leaf 433677 19 w1 w403))
private theorem p171533_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 171533 262144 :=
  cover inv provides shifted (by decide +kernel) b171533_18 171533 262144 (by decide +kernel)
private theorem p40461_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40461 131072 :=
  halves 40461 131072 (p40461_18 inv) (p171533_18 inv)
private def b105997_17 : Row314RegisteredPathCover.Tree Slot := (leaf 105997 17 w104 w282)
private theorem p105997_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 105997 131072 :=
  cover inv provides shifted (by decide +kernel) b105997_17 105997 131072 (by decide +kernel)
private theorem p40461_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40461 65536 :=
  halves 40461 65536 (p40461_17 inv) (p105997_17 inv)
private theorem p7693_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7693 32768 :=
  halves 7693 32768 (p7693_16 inv) (p40461_16 inv)
private def b24077_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 24077 16 w104 w282) (Row314RegisteredPathCover.Tree.branch (leaf 56845 17 w1 w80) (leaf 122381 17 w1 w282)))
private theorem p24077_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24077 32768 :=
  cover inv provides shifted (by decide +kernel) b24077_15 24077 32768 (by decide +kernel)
private theorem p7693_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7693 16384 :=
  halves 7693 16384 (p7693_15 inv) (p24077_15 inv)
private def b15885_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15885 17 w1 w7) (leaf 81421 17 w1 w329))
private theorem p15885_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15885 65536 :=
  cover inv provides shifted (by decide +kernel) b15885_16 15885 65536 (by decide +kernel)
private def b48653_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 48653 18 w1 w329) (leaf 179725 18 w1 w136))
private theorem p48653_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48653 131072 :=
  cover inv provides shifted (by decide +kernel) b48653_17 48653 131072 (by decide +kernel)
private def b114189_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 114189 19 w1 w329) (leaf 376333 19 w1 w136)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 245261 20 w104 w91) (Row314RegisteredPathCover.Tree.branch (leaf 769549 21 w1 w329) (leaf 1818125 21 w1 w136))) (Row314RegisteredPathCover.Tree.branch (leaf 507405 20 w1 w329) (leaf 1031693 20 w1 w136))))
private theorem p114189_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 114189 131072 :=
  cover inv provides shifted (by decide +kernel) b114189_17 114189 131072 (by decide +kernel)
private theorem p48653_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48653 65536 :=
  halves 48653 65536 (p48653_17 inv) (p114189_17 inv)
private theorem p15885_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15885 32768 :=
  halves 15885 32768 (p15885_16 inv) (p48653_16 inv)
private def b32269_15 : Row314RegisteredPathCover.Tree Slot := (leaf 32269 15 w169 w186)
private theorem p32269_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32269 32768 :=
  cover inv provides shifted (by decide +kernel) b32269_15 32269 32768 (by decide +kernel)
private theorem p15885_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15885 16384 :=
  halves 15885 16384 (p15885_15 inv) (p32269_15 inv)
private theorem p7693_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7693 8192 :=
  halves 7693 8192 (p7693_14 inv) (p15885_14 inv)
private theorem p3597_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3597 4096 :=
  halves 3597 4096 (p3597_13 inv) (p7693_13 inv)
private theorem p1549_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1549 2048 :=
  halves 1549 2048 (p1549_12 inv) (p3597_12 inv)
private theorem p525_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 525 1024 :=
  halves 525 1024 (p525_11 inv) (p1549_11 inv)
private theorem p13_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 512 :=
  halves 13 512 (p13_10 inv) (p525_10 inv)
private def b269_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 269 14 w1 w41) (leaf 8461 14 w1 w202))
private theorem p269_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 269 8192 :=
  cover inv provides shifted (by decide +kernel) b269_13 269 8192 (by decide +kernel)
private def b4365_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4365 15 w1 w202) (leaf 20749 15 w1 w41)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12557 16 w1 w41) (leaf 45325 16 w1 w202)) (Row314RegisteredPathCover.Tree.branch (leaf 28941 16 w46 w227) (Row314RegisteredPathCover.Tree.branch (leaf 61709 17 w46 w308) (leaf 127245 17 w46 w336)))))
private theorem p4365_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4365 8192 :=
  cover inv provides shifted (by decide +kernel) b4365_13 4365 8192 (by decide +kernel)
private theorem p269_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 269 4096 :=
  halves 269 4096 (p269_13 inv) (p4365_13 inv)
private def b2317_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2317 12 w1 w15)
private theorem p2317_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2317 4096 :=
  cover inv provides shifted (by decide +kernel) b2317_12 2317 4096 (by decide +kernel)
private theorem p269_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 269 2048 :=
  halves 269 2048 (p269_12 inv) (p2317_12 inv)
private def b1293_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1293 11 w1 w113)
private theorem p1293_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1293 2048 :=
  cover inv provides shifted (by decide +kernel) b1293_11 1293 2048 (by decide +kernel)
private theorem p269_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 269 1024 :=
  halves 269 1024 (p269_11 inv) (p1293_11 inv)
private def b781_10 : Row314RegisteredPathCover.Tree Slot := (leaf 781 10 w1 w71)
private theorem p781_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 781 1024 :=
  cover inv provides shifted (by decide +kernel) b781_10 781 1024 (by decide +kernel)
private theorem p269_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 269 512 :=
  halves 269 512 (p269_10 inv) (p781_10 inv)
private theorem p13_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 256 :=
  halves 13 256 (p13_9 inv) (p269_9 inv)
private def b141_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 141 10 w1 w80) (Row314RegisteredPathCover.Tree.branch (leaf 653 11 w1 w107) (Row314RegisteredPathCover.Tree.branch (leaf 1677 12 w1 w134) (leaf 3725 12 w1 w41)))) (leaf 397 9 w1 w71))
private theorem p141_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 141 256 :=
  cover inv provides shifted (by decide +kernel) b141_8 141 256 (by decide +kernel)
private theorem p13_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 128 :=
  halves 13 128 (p13_8 inv) (p141_8 inv)
private def b77_8 : Row314RegisteredPathCover.Tree Slot := (leaf 77 8 w1 w37)
private theorem p77_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 77 256 :=
  cover inv provides shifted (by decide +kernel) b77_8 77 256 (by decide +kernel)
private def b205_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 205 18 w1 w235) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 131277 20 w1 w412) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 655565 22 w287 w134) (leaf 2752717 22 w1 w101)) (leaf 1704141 21 w1 w248))) (leaf 393421 19 w46 w186)))
private theorem p205_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 131072 :=
  cover inv provides shifted (by decide +kernel) b205_17 205 131072 (by decide +kernel)
private def b65741_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 65741 18 w1 w346) (Row314RegisteredPathCover.Tree.branch (leaf 196813 19 w1 w37) (leaf 458957 19 w1 w302)))
private theorem p65741_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 65741 131072 :=
  cover inv provides shifted (by decide +kernel) b65741_17 65741 131072 (by decide +kernel)
private theorem p205_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 65536 :=
  halves 205 65536 (p205_17 inv) (p65741_17 inv)
private def b32973_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 32973 20 w1 w80) (leaf 557261 20 w1 w134)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 295117 21 w444 w372) (Row314RegisteredPathCover.Tree.branch (leaf 1343693 22 w1 w134) (leaf 3440845 22 w1 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 819405 21 w1 w80) (leaf 1867981 21 w1 w134))))
private theorem p32973_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32973 262144 :=
  cover inv provides shifted (by decide +kernel) b32973_18 32973 262144 (by decide +kernel)
private def b164045_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 164045 19 w1 w134) (leaf 426189 19 w1 w80))
private theorem p164045_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164045 262144 :=
  cover inv provides shifted (by decide +kernel) b164045_18 164045 262144 (by decide +kernel)
private theorem p32973_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32973 131072 :=
  halves 32973 131072 (p32973_18 inv) (p164045_18 inv)
private def b98509_17 : Row314RegisteredPathCover.Tree Slot := (leaf 98509 17 w1 w235)
private theorem p98509_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 98509 131072 :=
  cover inv provides shifted (by decide +kernel) b98509_17 98509 131072 (by decide +kernel)
private theorem p32973_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32973 65536 :=
  halves 32973 65536 (p32973_17 inv) (p98509_17 inv)
private theorem p205_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 32768 :=
  halves 205 32768 (p205_16 inv) (p32973_16 inv)
private def b16589_15 : Row314RegisteredPathCover.Tree Slot := (leaf 16589 15 w1 w136)
private theorem p16589_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16589 32768 :=
  cover inv provides shifted (by decide +kernel) b16589_15 16589 32768 (by decide +kernel)
private theorem p205_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 16384 :=
  halves 205 16384 (p205_15 inv) (p16589_15 inv)
private def b8397_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8397 18 w1 w159) (leaf 139469 18 w1 w136)) (Row314RegisteredPathCover.Tree.branch (leaf 73933 18 w46 w91) (leaf 205005 18 w46 w173))) (Row314RegisteredPathCover.Tree.branch (leaf 41165 17 w1 w159) (leaf 106701 17 w1 w136))) (Row314RegisteredPathCover.Tree.branch (leaf 24781 16 w1 w7) (leaf 57549 16 w1 w136)))
private theorem p8397_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8397 16384 :=
  cover inv provides shifted (by decide +kernel) b8397_14 8397 16384 (by decide +kernel)
private theorem p205_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 8192 :=
  halves 205 8192 (p205_14 inv) (p8397_14 inv)
private def b4301_14 : Row314RegisteredPathCover.Tree Slot := (leaf 4301 14 w1 w136)
private theorem p4301_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4301 16384 :=
  cover inv provides shifted (by decide +kernel) b4301_14 4301 16384 (by decide +kernel)
private def b12493_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12493 17 w1 w173) (leaf 78029 17 w1 w80)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 45261 18 w1 w80) (leaf 176333 18 w1 w173)) (Row314RegisteredPathCover.Tree.branch (leaf 110797 18 w46 w51) (Row314RegisteredPathCover.Tree.branch (leaf 241869 19 w46 w91) (leaf 504013 19 w46 w189)))))
private theorem p12493_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12493 32768 :=
  cover inv provides shifted (by decide +kernel) b12493_15 12493 32768 (by decide +kernel)
private def b28877_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 28877 16 w287 w173) (Row314RegisteredPathCover.Tree.branch (leaf 61645 17 w78 w91) (leaf 127181 17 w78 w173)))
private theorem p28877_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28877 32768 :=
  cover inv provides shifted (by decide +kernel) b28877_15 28877 32768 (by decide +kernel)
private theorem p12493_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12493 16384 :=
  halves 12493 16384 (p12493_15 inv) (p28877_15 inv)
private theorem p4301_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4301 8192 :=
  halves 4301 8192 (p4301_14 inv) (p12493_14 inv)
private theorem p205_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 4096 :=
  halves 205 4096 (p205_13 inv) (p4301_13 inv)
private def b2253_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2253 19 w1 w136) (leaf 264397 19 w1 w227)) (Row314RegisteredPathCover.Tree.branch (leaf 133325 19 w383 w189) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 395469 21 w1 w453) (Row314RegisteredPathCover.Tree.branch (leaf 1444045 22 w1 w136) (leaf 3541197 22 w1 w421))) (leaf 919757 20 w366 w6))))
private theorem p2253_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2253 131072 :=
  cover inv provides shifted (by decide +kernel) b2253_17 2253 131072 (by decide +kernel)
private def b67789_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 67789 18 w1 w294) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 198861 20 w1 w373) (Row314RegisteredPathCover.Tree.branch (leaf 723149 21 w1 w189) (leaf 1771725 21 w1 w136))) (leaf 461005 19 w141 w195)))
private theorem p67789_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67789 131072 :=
  cover inv provides shifted (by decide +kernel) b67789_17 67789 131072 (by decide +kernel)
private theorem p2253_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2253 65536 :=
  halves 2253 65536 (p2253_17 inv) (p67789_17 inv)
private def b35021_18 : Row314RegisteredPathCover.Tree Slot := (leaf 35021 18 w141 w91)
private theorem p35021_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35021 262144 :=
  cover inv provides shifted (by decide +kernel) b35021_18 35021 262144 (by decide +kernel)
private def b166093_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 166093 21 w1 w159) (Row314RegisteredPathCover.Tree.branch (leaf 1214669 22 w441 w480) (leaf 3311821 22 w141 w373)))
private theorem p166093_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 166093 1048576 :=
  cover inv provides shifted (by decide +kernel) b166093_20 166093 1048576 (by decide +kernel)
private def b690381_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 690381 24 w517 w6) (leaf 9078989 24 w445 w480)) (Row314RegisteredPathCover.Tree.branch (leaf 4884685 24 w46 w449) (leaf 13273293 24 w1 w159))) (Row314RegisteredPathCover.Tree.branch (leaf 2787533 23 w46 w449) (leaf 6981837 23 w1 w159))) (leaf 1738957 21 w46 w91))
private theorem p690381_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 690381 1048576 :=
  cover inv provides shifted (by decide +kernel) b690381_20 690381 1048576 (by decide +kernel)
private theorem p166093_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 166093 524288 :=
  halves 166093 524288 (p166093_20 inv) (p690381_20 inv)
private def b428237_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 428237 23 w141 w449) (leaf 4622541 23 w141 w136)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2525389 24 w141 w449) (leaf 10913997 24 w141 w136)) (leaf 6719693 23 w141 w59))) (Row314RegisteredPathCover.Tree.branch (leaf 1476813 22 w141 w449) (leaf 3573965 22 w141 w136))) (leaf 952525 20 w1 w159))
private theorem p428237_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 428237 524288 :=
  cover inv provides shifted (by decide +kernel) b428237_19 428237 524288 (by decide +kernel)
private theorem p166093_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 166093 262144 :=
  halves 166093 262144 (p166093_19 inv) (p428237_19 inv)
private theorem p35021_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35021 131072 :=
  halves 35021 131072 (p35021_18 inv) (p166093_18 inv)
private def b100557_20 : Row314RegisteredPathCover.Tree Slot := (leaf 100557 20 w141 w91)
private theorem p100557_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100557 1048576 :=
  cover inv provides shifted (by decide +kernel) b100557_20 100557 1048576 (by decide +kernel)
private def b624845_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 624845 24 w78 w76) (Row314RegisteredPathCover.Tree.branch (leaf 9013453 25 w78 w91) (leaf 25790669 25 w141 w373)))
private theorem p624845_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 624845 8388608 :=
  cover inv provides shifted (by decide +kernel) b624845_23 624845 8388608 (by decide +kernel)
private def b4819149_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4819149 24 w141 w519) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13207757 27 w541 w6) (leaf 80316621 27 w104 w439)) (Row314RegisteredPathCover.Tree.branch (leaf 46762189 27 w141 w543) (leaf 113871053 27 w441 w91))) (leaf 29984973 25 w441 w76)))
private theorem p4819149_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4819149 8388608 :=
  cover inv provides shifted (by decide +kernel) b4819149_23 4819149 8388608 (by decide +kernel)
private theorem p624845_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 624845 4194304 :=
  halves 624845 4194304 (p624845_23 inv) (p4819149_23 inv)
private def b2721997_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2721997 24 w70 w449) (Row314RegisteredPathCover.Tree.branch (leaf 11110605 25 w141 w339) (leaf 27887821 25 w141 w449))) (Row314RegisteredPathCover.Tree.branch (leaf 6916301 24 w141 w449) (leaf 15304909 24 w141 w159)))
private theorem p2721997_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2721997 4194304 :=
  cover inv provides shifted (by decide +kernel) b2721997_22 2721997 4194304 (by decide +kernel)
private theorem p624845_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 624845 2097152 :=
  halves 624845 2097152 (p624845_22 inv) (p2721997_22 inv)
private def b1673421_24 : Row314RegisteredPathCover.Tree Slot := (leaf 1673421 24 w78 w439)
private theorem p1673421_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1673421 16777216 :=
  cover inv provides shifted (by decide +kernel) b1673421_24 1673421 16777216 (by decide +kernel)
private def b10062029_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 10062029 26 w141 w421) (Row314RegisteredPathCover.Tree.branch (leaf 43616461 27 w287 w183) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 110725325 30 w141 w130) (leaf 647596237 30 w141 w482)) (leaf 379160781 29 w260 w487)) (leaf 244943053 28 w1 w558))))
private theorem p10062029_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10062029 33554432 :=
  cover inv provides shifted (by decide +kernel) b10062029_25 10062029 33554432 (by decide +kernel)
private def b26839245_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26839245 28 w68 w449) (Row314RegisteredPathCover.Tree.branch (leaf 161056973 29 w141 w421) (leaf 429492429 29 w477 w183))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 93948109 29 w68 w183) (leaf 362383565 29 w141 w346)) (leaf 228165837 28 w141 w421))) (leaf 60393677 26 w441 w91))
private theorem p26839245_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26839245 33554432 :=
  cover inv provides shifted (by decide +kernel) b26839245_25 26839245 33554432 (by decide +kernel)
private theorem p10062029_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10062029 16777216 :=
  halves 10062029 16777216 (p10062029_25 inv) (p26839245_25 inv)
private theorem p1673421_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1673421 8388608 :=
  halves 1673421 8388608 (p1673421_24 inv) (p10062029_24 inv)
private def b5867725_24 : Row314RegisteredPathCover.Tree Slot := (leaf 5867725 24 w444 w439)
private theorem p5867725_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5867725 16777216 :=
  cover inv provides shifted (by decide +kernel) b5867725_24 5867725 16777216 (by decide +kernel)
private def b14256333_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14256333 25 w237 w6) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31033549 28 w1 w243) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 165251277 30 w1 w321) (leaf 702122189 30 w552 w6)) (leaf 433686733 29 w104 w186))) (Row314RegisteredPathCover.Tree.branch (leaf 98142413 28 w552 w6) (leaf 232360141 28 w141 w321))) (leaf 64587981 26 w141 w527)))
private theorem p14256333_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14256333 16777216 :=
  cover inv provides shifted (by decide +kernel) b14256333_24 14256333 16777216 (by decide +kernel)
private theorem p5867725_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5867725 8388608 :=
  halves 5867725 8388608 (p5867725_24 inv) (p14256333_24 inv)
private theorem p1673421_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1673421 4194304 :=
  halves 1673421 4194304 (p1673421_23 inv) (p5867725_23 inv)
private def b3770573_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3770573 25 w104 w183) (Row314RegisteredPathCover.Tree.branch (leaf 20547789 26 w141 w183) (leaf 54102221 26 w141 w235))) (Row314RegisteredPathCover.Tree.branch (leaf 12159181 25 w141 w373) (leaf 28936397 25 w68 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 7964877 24 w502 w378) (leaf 16353485 24 w141 w527)))
private theorem p3770573_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3770573 4194304 :=
  cover inv provides shifted (by decide +kernel) b3770573_22 3770573 4194304 (by decide +kernel)
private theorem p1673421_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1673421 2097152 :=
  halves 1673421 2097152 (p1673421_22 inv) (p3770573_22 inv)
private theorem p624845_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 624845 1048576 :=
  halves 624845 1048576 (p624845_21 inv) (p1673421_21 inv)
private theorem p100557_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100557 524288 :=
  halves 100557 524288 (p100557_20 inv) (p624845_20 inv)
private def b362701_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 362701 23 w141 w91) (leaf 4557005 23 w445 w183)) (Row314RegisteredPathCover.Tree.branch (leaf 2459853 23 w1 w373) (leaf 6654157 23 w445 w480))) (Row314RegisteredPathCover.Tree.branch (leaf 1411277 22 w1 w373) (Row314RegisteredPathCover.Tree.branch (leaf 3508429 23 w1 w172) (Row314RegisteredPathCover.Tree.branch (leaf 7702733 24 w1 w212) (leaf 16091341 24 w1 w183)))))
private theorem p362701_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 362701 1048576 :=
  cover inv provides shifted (by decide +kernel) b362701_20 362701 1048576 (by decide +kernel)
private def b886989_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 886989 21 w141 w91) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1935565 23 w163 w76) (Row314RegisteredPathCover.Tree.branch (leaf 6129869 24 w382 w183) (leaf 14518477 24 w260 w487))) (Row314RegisteredPathCover.Tree.branch (leaf 4032717 23 w260 w487) (leaf 8227021 23 w141 w307))))
private theorem p886989_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 886989 1048576 :=
  cover inv provides shifted (by decide +kernel) b886989_20 886989 1048576 (by decide +kernel)
private theorem p362701_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 362701 524288 :=
  halves 362701 524288 (p362701_20 inv) (p886989_20 inv)
private theorem p100557_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100557 262144 :=
  halves 100557 262144 (p100557_19 inv) (p362701_19 inv)
private def b231629_18 : Row314RegisteredPathCover.Tree Slot := (leaf 231629 18 w1 w159)
private theorem p231629_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 231629 262144 :=
  cover inv provides shifted (by decide +kernel) b231629_18 231629 262144 (by decide +kernel)
private theorem p100557_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100557 131072 :=
  halves 100557 131072 (p100557_18 inv) (p231629_18 inv)
private theorem p35021_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35021 65536 :=
  halves 35021 65536 (p35021_17 inv) (p100557_17 inv)
private theorem p2253_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2253 32768 :=
  halves 2253 32768 (p2253_16 inv) (p35021_16 inv)
private def b18637_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18637 21 w1 w421) (leaf 1067213 21 w1 w136)) (leaf 542925 20 w68 w134)) (Row314RegisteredPathCover.Tree.branch (leaf 280781 20 w1 w421) (leaf 805069 20 w1 w136))) (leaf 149709 18 w141 w51)) (leaf 84173 17 w141 w76))
private theorem p18637_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18637 65536 :=
  cover inv provides shifted (by decide +kernel) b18637_16 18637 65536 (by decide +kernel)
private def b51405_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 51405 18 w46 w76) (leaf 182477 18 w141 w186)) (leaf 116941 17 w1 w136))
private theorem p51405_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51405 65536 :=
  cover inv provides shifted (by decide +kernel) b51405_16 51405 65536 (by decide +kernel)
private theorem p18637_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18637 32768 :=
  halves 18637 32768 (p18637_16 inv) (p51405_16 inv)
private theorem p2253_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2253 16384 :=
  halves 2253 16384 (p2253_15 inv) (p18637_15 inv)
private def b10445_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 10445 17 w46 w91) (Row314RegisteredPathCover.Tree.branch (leaf 75981 18 w287 w348) (Row314RegisteredPathCover.Tree.branch (leaf 207053 19 w46 w348) (leaf 469197 19 w46 w186))))
private theorem p10445_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10445 65536 :=
  cover inv provides shifted (by decide +kernel) b10445_16 10445 65536 (by decide +kernel)
private def b43213_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 43213 21 w68 w449) (leaf 1091789 21 w68 w173)) (leaf 567501 20 w68 w186)) (leaf 305357 19 w46 w91))
private theorem p43213_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43213 262144 :=
  cover inv provides shifted (by decide +kernel) b43213_18 43213 262144 (by decide +kernel)
private def b174285_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 174285 20 w46 w91) (leaf 698573 20 w68 w189)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 436429 21 w46 w91) (leaf 1485005 21 w68 w189)) (leaf 960717 20 w444 w189)))
private theorem p174285_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 174285 262144 :=
  cover inv provides shifted (by decide +kernel) b174285_18 174285 262144 (by decide +kernel)
private theorem p43213_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43213 131072 :=
  halves 43213 131072 (p43213_18 inv) (p174285_18 inv)
private def b108749_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 108749 21 w133 w91) (Row314RegisteredPathCover.Tree.branch (leaf 1157325 22 w141 w173) (leaf 3254477 22 w141 w490)))
private theorem p108749_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 108749 1048576 :=
  cover inv provides shifted (by decide +kernel) b108749_20 108749 1048576 (by decide +kernel)
private def b633037_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 633037 22 w237 w6) (leaf 2730189 22 w68 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 1681613 22 w68 w91) (Row314RegisteredPathCover.Tree.branch (leaf 3778765 23 w1 w7) (Row314RegisteredPathCover.Tree.branch (leaf 7973069 24 w141 w7) (leaf 16361677 24 w5 w473)))))
private theorem p633037_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 633037 1048576 :=
  cover inv provides shifted (by decide +kernel) b633037_20 633037 1048576 (by decide +kernel)
private theorem p108749_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 108749 524288 :=
  halves 108749 524288 (p108749_20 inv) (p633037_20 inv)
private def b370893_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 370893 23 w68 w473) (leaf 4565197 23 w1 w294)) (leaf 2468045 22 w104 w487))
private theorem p370893_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 370893 2097152 :=
  cover inv provides shifted (by decide +kernel) b370893_21 370893 2097152 (by decide +kernel)
private def b1419469_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1419469 25 w287 w482) (Row314RegisteredPathCover.Tree.branch (leaf 18196685 26 w5 w189) (leaf 51751117 26 w141 w294))) (leaf 9808077 24 w287 w480)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5613773 25 w141 w136) (leaf 22390989 25 w444 w189)) (leaf 14002381 24 w5 w189))) (leaf 3516621 22 w68 w473))
private theorem p1419469_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1419469 2097152 :=
  cover inv provides shifted (by decide +kernel) b1419469_21 1419469 2097152 (by decide +kernel)
private theorem p370893_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 370893 1048576 :=
  halves 370893 1048576 (p370893_21 inv) (p1419469_21 inv)
private def b895181_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 895181 23 w141 w500) (Row314RegisteredPathCover.Tree.branch (leaf 5089485 24 w141 w189) (leaf 13478093 24 w141 w37))) (Row314RegisteredPathCover.Tree.branch (leaf 2992333 23 w104 w189) (leaf 7186637 23 w141 w37))) (leaf 1943757 21 w68 w473))
private theorem p895181_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 895181 1048576 :=
  cover inv provides shifted (by decide +kernel) b895181_20 895181 1048576 (by decide +kernel)
private theorem p370893_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 370893 524288 :=
  halves 370893 524288 (p370893_20 inv) (p895181_20 inv)
private theorem p108749_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 108749 262144 :=
  halves 108749 262144 (p108749_19 inv) (p370893_19 inv)
private def b239821_18 : Row314RegisteredPathCover.Tree Slot := (leaf 239821 18 w141 w134)
private theorem p239821_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 239821 262144 :=
  cover inv provides shifted (by decide +kernel) b239821_18 239821 262144 (by decide +kernel)
private theorem p108749_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 108749 131072 :=
  halves 108749 131072 (p108749_18 inv) (p239821_18 inv)
private theorem p43213_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43213 65536 :=
  halves 43213 65536 (p43213_17 inv) (p108749_17 inv)
private theorem p10445_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10445 32768 :=
  halves 10445 32768 (p10445_16 inv) (p43213_16 inv)
private def b26829_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26829 19 w1 w373) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 288973 22 w1 w467) (leaf 2386125 22 w1 w290)) (leaf 1337549 21 w287 w467)) (leaf 813261 20 w68 w195))) (leaf 157901 18 w1 w294))
private theorem p26829_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26829 131072 :=
  cover inv provides shifted (by decide +kernel) b26829_17 26829 131072 (by decide +kernel)
private def b92365_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 92365 19 w46 w290) (leaf 354509 19 w46 w309)) (Row314RegisteredPathCover.Tree.branch (leaf 223437 19 w1 w7) (leaf 485581 19 w1 w294)))
private theorem p92365_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 92365 131072 :=
  cover inv provides shifted (by decide +kernel) b92365_17 92365 131072 (by decide +kernel)
private theorem p26829_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26829 65536 :=
  halves 26829 65536 (p26829_17 inv) (p92365_17 inv)
private def b59597_16 : Row314RegisteredPathCover.Tree Slot := (leaf 59597 16 w46 w91)
private theorem p59597_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59597 65536 :=
  cover inv provides shifted (by decide +kernel) b59597_16 59597 65536 (by decide +kernel)
private theorem p26829_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26829 32768 :=
  halves 26829 32768 (p26829_16 inv) (p59597_16 inv)
private theorem p10445_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10445 16384 :=
  halves 10445 16384 (p10445_15 inv) (p26829_15 inv)
private theorem p2253_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2253 8192 :=
  halves 2253 8192 (p2253_14 inv) (p10445_14 inv)
private def b6349_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6349 16 w46 w189) (leaf 39117 16 w46 w186)) (leaf 22733 15 w46 w51))
private theorem p6349_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6349 16384 :=
  cover inv provides shifted (by decide +kernel) b6349_14 6349 16384 (by decide +kernel)
private def b14541_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14541 16 w46 w51) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 47309 18 w104 w189) (Row314RegisteredPathCover.Tree.branch (leaf 178381 19 w46 w227) (leaf 440525 19 w46 w189))) (Row314RegisteredPathCover.Tree.branch (leaf 112845 18 w46 w227) (leaf 243917 18 w46 w372)))) (leaf 30925 15 w46 w76))
private theorem p14541_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14541 16384 :=
  cover inv provides shifted (by decide +kernel) b14541_14 14541 16384 (by decide +kernel)
private theorem p6349_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6349 8192 :=
  halves 6349 8192 (p6349_14 inv) (p14541_14 inv)
private theorem p2253_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2253 4096 :=
  halves 2253 4096 (p2253_13 inv) (p6349_13 inv)
private theorem p205_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 2048 :=
  halves 205 2048 (p205_12 inv) (p2253_12 inv)
private def b1229_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1229 14 w68 w189) (Row314RegisteredPathCover.Tree.branch (leaf 9421 15 w1 w235) (leaf 25805 15 w1 w18)))
private theorem p1229_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1229 8192 :=
  cover inv provides shifted (by decide +kernel) b1229_13 1229 8192 (by decide +kernel)
private def b5325_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5325 20 w1 w235) (leaf 529613 20 w72 w432))
private theorem p5325_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 524288 :=
  cover inv provides shifted (by decide +kernel) b5325_19 5325 524288 (by decide +kernel)
private def b267469_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 267469 21 w1 w235) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1316045 23 w68 w227) (leaf 5510349 23 w383 w91)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3413197 24 w68 w227) (leaf 11801805 24 w1 w248)) (leaf 7607501 23 w383 w76))))
private theorem p267469_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 267469 1048576 :=
  cover inv provides shifted (by decide +kernel) b267469_20 267469 1048576 (by decide +kernel)
private def b791757_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 791757 21 w72 w432) (Row314RegisteredPathCover.Tree.branch (leaf 1840333 22 w1 w235) (leaf 3937485 22 w68 w494)))
private theorem p791757_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 791757 1048576 :=
  cover inv provides shifted (by decide +kernel) b791757_20 791757 1048576 (by decide +kernel)
private theorem p267469_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 267469 524288 :=
  halves 267469 524288 (p267469_20 inv) (p791757_20 inv)
private theorem p5325_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 262144 :=
  halves 5325 262144 (p5325_19 inv) (p267469_19 inv)
private def b136397_19 : Row314RegisteredPathCover.Tree Slot := (leaf 136397 19 w1 w235)
private theorem p136397_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 136397 524288 :=
  cover inv provides shifted (by decide +kernel) b136397_19 136397 524288 (by decide +kernel)
private def b398541_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 398541 22 w5 w6) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2495693 25 w237 w76) (leaf 19272909 25 w68 w533)) (leaf 10884301 24 w237 w480)) (leaf 6689997 23 w1 w248)))
private theorem p398541_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 398541 2097152 :=
  cover inv provides shifted (by decide +kernel) b398541_21 398541 2097152 (by decide +kernel)
private def b1447117_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1447117 23 w237 w303) (Row314RegisteredPathCover.Tree.branch (leaf 5641421 24 w70 w6) (leaf 14030029 24 w5 w6))) (Row314RegisteredPathCover.Tree.branch (leaf 3544269 23 w5 w6) (leaf 7738573 23 w237 w195)))
private theorem p1447117_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1447117 2097152 :=
  cover inv provides shifted (by decide +kernel) b1447117_21 1447117 2097152 (by decide +kernel)
private theorem p398541_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 398541 1048576 :=
  halves 398541 1048576 (p398541_21 inv) (p1447117_21 inv)
private def b922829_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 922829 23 w1 w41) (leaf 5117133 23 w477 w6)) (leaf 3019981 22 w1 w115)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1971405 25 w1 w41) (leaf 18748621 25 w1 w303)) (leaf 10360013 24 w1 w177)) (leaf 6165709 23 w1 w115)) (leaf 4068557 22 w46 w480)))
private theorem p922829_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 922829 1048576 :=
  cover inv provides shifted (by decide +kernel) b922829_20 922829 1048576 (by decide +kernel)
private theorem p398541_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 398541 524288 :=
  halves 398541 524288 (p398541_20 inv) (p922829_20 inv)
private theorem p136397_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 136397 262144 :=
  halves 136397 262144 (p136397_19 inv) (p398541_19 inv)
private theorem p5325_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 131072 :=
  halves 5325 131072 (p5325_18 inv) (p136397_18 inv)
private def b70861_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 70861 18 w1 w71) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 201933 20 w68 w186) (leaf 726221 20 w68 w439)) (Row314RegisteredPathCover.Tree.branch (leaf 464077 20 w1 w419) (Row314RegisteredPathCover.Tree.branch (leaf 988365 21 w68 w186) (leaf 2036941 21 w1 w165)))))
private theorem p70861_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70861 131072 :=
  cover inv provides shifted (by decide +kernel) b70861_17 70861 131072 (by decide +kernel)
private theorem p5325_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 65536 :=
  halves 5325 65536 (p5325_17 inv) (p70861_17 inv)
private def b38093_16 : Row314RegisteredPathCover.Tree Slot := (leaf 38093 16 w68 w189)
private theorem p38093_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38093 65536 :=
  cover inv provides shifted (by decide +kernel) b38093_16 38093 65536 (by decide +kernel)
private theorem p5325_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 32768 :=
  halves 5325 32768 (p5325_16 inv) (p38093_16 inv)
private def b21709_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 21709 17 w287 w6) (leaf 87245 17 w1 w41)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54477 18 w1 w41) (leaf 185549 18 w287 w6)) (leaf 120013 17 w1 w161)))
private theorem p21709_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21709 32768 :=
  cover inv provides shifted (by decide +kernel) b21709_15 21709 32768 (by decide +kernel)
private theorem p5325_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 16384 :=
  halves 5325 16384 (p5325_15 inv) (p21709_15 inv)
private def b13517_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13517 17 w1 w189) (leaf 79053 17 w1 w328)) (leaf 46285 16 w1 w180)) (leaf 29901 15 w68 w189))
private theorem p13517_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13517 16384 :=
  cover inv provides shifted (by decide +kernel) b13517_14 13517 16384 (by decide +kernel)
private theorem p5325_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5325 8192 :=
  halves 5325 8192 (p5325_14 inv) (p13517_14 inv)
private theorem p1229_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1229 4096 :=
  halves 1229 4096 (p1229_13 inv) (p5325_13 inv)
private def b3277_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3277 16 w1 w113) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 36045 18 w1 w80) (leaf 167117 18 w1 w134)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 101581 19 w1 w189) (leaf 363725 19 w1 w80)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 232653 20 w1 w189) (leaf 756941 20 w1 w80)) (leaf 494797 19 w46 w91)))))
private theorem p3277_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3277 32768 :=
  cover inv provides shifted (by decide +kernel) b3277_15 3277 32768 (by decide +kernel)
private def b19661_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19661 17 w1 w37) (leaf 85197 17 w1 w113)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 52429 18 w1 w113) (leaf 183501 18 w1 w37)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 117965 19 w1 w113) (leaf 380109 19 w1 w243)) (leaf 249037 18 w68 w51))))
private theorem p19661_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19661 32768 :=
  cover inv provides shifted (by decide +kernel) b19661_15 19661 32768 (by decide +kernel)
private theorem p3277_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3277 16384 :=
  halves 3277 16384 (p3277_15 inv) (p19661_15 inv)
private def b11469_15 : Row314RegisteredPathCover.Tree Slot := (leaf 11469 15 w1 w113)
private theorem p11469_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11469 32768 :=
  cover inv provides shifted (by decide +kernel) b11469_15 11469 32768 (by decide +kernel)
private def b27853_16 : Row314RegisteredPathCover.Tree Slot := (leaf 27853 16 w1 w80)
private theorem p27853_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27853 65536 :=
  cover inv provides shifted (by decide +kernel) b27853_16 27853 65536 (by decide +kernel)
private def b60621_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 60621 20 w1 w134) (leaf 584909 20 w1 w292)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 322765 21 w1 w292) (leaf 1371341 21 w1 w134)) (leaf 847053 20 w441 w189))) (Row314RegisteredPathCover.Tree.branch (leaf 191693 19 w1 w134) (leaf 453837 19 w1 w292)))
private theorem p60621_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60621 131072 :=
  cover inv provides shifted (by decide +kernel) b60621_17 60621 131072 (by decide +kernel)
private def b126157_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 126157 18 w1 w134) (leaf 257229 18 w1 w292))
private theorem p126157_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 126157 131072 :=
  cover inv provides shifted (by decide +kernel) b126157_17 126157 131072 (by decide +kernel)
private theorem p60621_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60621 65536 :=
  halves 60621 65536 (p60621_17 inv) (p126157_17 inv)
private theorem p27853_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27853 32768 :=
  halves 27853 32768 (p27853_16 inv) (p60621_16 inv)
private theorem p11469_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11469 16384 :=
  halves 11469 16384 (p11469_15 inv) (p27853_15 inv)
private theorem p3277_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3277 8192 :=
  halves 3277 8192 (p3277_14 inv) (p11469_14 inv)
private def b7373_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7373 16 w1 w37) (leaf 40141 16 w1 w243)) (leaf 23757 15 w1 w256)) (Row314RegisteredPathCover.Tree.branch (leaf 15565 15 w1 w37) (leaf 31949 15 w1 w243)))
private theorem p7373_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7373 8192 :=
  cover inv provides shifted (by decide +kernel) b7373_13 7373 8192 (by decide +kernel)
private theorem p3277_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3277 4096 :=
  halves 3277 4096 (p3277_13 inv) (p7373_13 inv)
private theorem p1229_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1229 2048 :=
  halves 1229 2048 (p1229_12 inv) (p3277_12 inv)
private theorem p205_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 1024 :=
  halves 205 1024 (p205_11 inv) (p1229_11 inv)
private def b717_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 717 14 w1 w186) (leaf 8909 14 w68 w189)) (leaf 4813 13 w1 w172))
private theorem p717_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 717 4096 :=
  cover inv provides shifted (by decide +kernel) b717_12 717 4096 (by decide +kernel)
private def b2765_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2765 16 w1 w180) (leaf 35533 16 w1 w186)) (leaf 19149 15 w1 w250)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10957 16 w1 w276) (Row314RegisteredPathCover.Tree.branch (leaf 43725 17 w1 w315) (leaf 109261 17 w1 w323))) (leaf 27341 15 w1 w180)))
private theorem p2765_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2765 8192 :=
  cover inv provides shifted (by decide +kernel) b2765_13 2765 8192 (by decide +kernel)
private def b6861_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6861 15 w1 w15) (leaf 23245 15 w1 w202)) (Row314RegisteredPathCover.Tree.branch (leaf 15053 15 w1 w101) (leaf 31437 15 w46 w186)))
private theorem p6861_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6861 8192 :=
  cover inv provides shifted (by decide +kernel) b6861_13 6861 8192 (by decide +kernel)
private theorem p2765_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2765 4096 :=
  halves 2765 4096 (p2765_13 inv) (p6861_13 inv)
private theorem p717_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 717 2048 :=
  halves 717 2048 (p717_12 inv) (p2765_12 inv)
private def b1741_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1741 12 w1 w136)
private theorem p1741_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1741 4096 :=
  cover inv provides shifted (by decide +kernel) b1741_12 1741 4096 (by decide +kernel)
private def b3789_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3789 15 w1 w173) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20173 17 w1 w310) (Row314RegisteredPathCover.Tree.branch (leaf 85709 18 w1 w186) (leaf 216781 18 w1 w218))) (Row314RegisteredPathCover.Tree.branch (leaf 52941 17 w78 w320) (leaf 118477 17 w1 w218)))) (leaf 11981 14 w1 w80))
private theorem p3789_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3789 8192 :=
  cover inv provides shifted (by decide +kernel) b3789_13 3789 8192 (by decide +kernel)
private def b7885_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7885 16 w1 w80) (leaf 40653 16 w1 w290))
private theorem p7885_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7885 32768 :=
  cover inv provides shifted (by decide +kernel) b7885_15 7885 32768 (by decide +kernel)
private def b24269_16 : Row314RegisteredPathCover.Tree Slot := (leaf 24269 16 w141 w195)
private theorem p24269_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24269 65536 :=
  cover inv provides shifted (by decide +kernel) b24269_16 24269 65536 (by decide +kernel)
private def b57037_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 57037 18 w1 w80) (leaf 188109 18 w1 w290))
private theorem p57037_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 57037 131072 :=
  cover inv provides shifted (by decide +kernel) b57037_17 57037 131072 (by decide +kernel)
private def b122573_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 122573 19 w1 w290) (leaf 384717 19 w1 w80)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 253645 20 w1 w80) (leaf 777933 20 w1 w290)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 515789 21 w1 w80) (leaf 1564365 21 w1 w290)) (leaf 1040077 20 w78 w134))))
private theorem p122573_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 122573 131072 :=
  cover inv provides shifted (by decide +kernel) b122573_17 122573 131072 (by decide +kernel)
private theorem p57037_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 57037 65536 :=
  halves 57037 65536 (p57037_17 inv) (p122573_17 inv)
private theorem p24269_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24269 32768 :=
  halves 24269 32768 (p24269_16 inv) (p57037_16 inv)
private theorem p7885_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7885 16384 :=
  halves 7885 16384 (p7885_15 inv) (p24269_15 inv)
private def b16077_14 : Row314RegisteredPathCover.Tree Slot := (leaf 16077 14 w141 w189)
private theorem p16077_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16077 16384 :=
  cover inv provides shifted (by decide +kernel) b16077_14 16077 16384 (by decide +kernel)
private theorem p7885_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7885 8192 :=
  halves 7885 8192 (p7885_14 inv) (p16077_14 inv)
private theorem p3789_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3789 4096 :=
  halves 3789 4096 (p3789_13 inv) (p7885_13 inv)
private theorem p1741_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1741 2048 :=
  halves 1741 2048 (p1741_12 inv) (p3789_12 inv)
private theorem p717_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 717 1024 :=
  halves 717 1024 (p717_11 inv) (p1741_11 inv)
private theorem p205_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 512 :=
  halves 205 512 (p205_10 inv) (p717_10 inv)
private def b461_12 : Row314RegisteredPathCover.Tree Slot := (leaf 461 12 w1 w18)
private theorem p461_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 461 4096 :=
  cover inv provides shifted (by decide +kernel) b461_12 461 4096 (by decide +kernel)
private def b2509_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2509 17 w1 w295) (leaf 68045 17 w46 w195)) (Row314RegisteredPathCover.Tree.branch (leaf 35277 17 w1 w314) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 100813 19 w46 w51) (leaf 362957 19 w1 w279)) (leaf 231885 18 w1 w295)))) (leaf 18893 15 w1 w248))
private theorem p2509_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2509 16384 :=
  cover inv provides shifted (by decide +kernel) b2509_14 2509 16384 (by decide +kernel)
private def b10701_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 10701 15 w46 w51) (Row314RegisteredPathCover.Tree.branch (leaf 27085 16 w1 w218) (Row314RegisteredPathCover.Tree.branch (leaf 59853 17 w1 w322) (leaf 125389 17 w1 w41))))
private theorem p10701_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10701 16384 :=
  cover inv provides shifted (by decide +kernel) b10701_14 10701 16384 (by decide +kernel)
private theorem p2509_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2509 8192 :=
  halves 2509 8192 (p2509_14 inv) (p10701_14 inv)
private def b6605_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6605 19 w1 w309) (leaf 268749 19 w1 w392)) (leaf 137677 18 w1 w279)) (leaf 72141 17 w1 w324)) (leaf 39373 16 w1 w59))
private theorem p6605_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6605 32768 :=
  cover inv provides shifted (by decide +kernel) b6605_15 6605 32768 (by decide +kernel)
private def b22989_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 22989 17 w1 w184) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 88525 19 w5 w378) (leaf 350669 19 w1 w41)) (leaf 219597 18 w1 w115)))
private theorem p22989_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22989 65536 :=
  cover inv provides shifted (by decide +kernel) b22989_16 22989 65536 (by decide +kernel)
private def b55757_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 55757 18 w1 w71) (leaf 186829 18 w1 w59)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 121293 19 w1 w71) (leaf 383437 19 w1 w59)) (Row314RegisteredPathCover.Tree.branch (leaf 252365 19 w46 w113) (leaf 514509 19 w133 w186))))
private theorem p55757_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 55757 65536 :=
  cover inv provides shifted (by decide +kernel) b55757_16 55757 65536 (by decide +kernel)
private theorem p22989_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22989 32768 :=
  halves 22989 32768 (p22989_16 inv) (p55757_16 inv)
private theorem p6605_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6605 16384 :=
  halves 6605 16384 (p6605_15 inv) (p22989_15 inv)
private def b14797_14 : Row314RegisteredPathCover.Tree Slot := (leaf 14797 14 w46 w51)
private theorem p14797_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14797 16384 :=
  cover inv provides shifted (by decide +kernel) b14797_14 14797 16384 (by decide +kernel)
private theorem p6605_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6605 8192 :=
  halves 6605 8192 (p6605_14 inv) (p14797_14 inv)
private theorem p2509_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2509 4096 :=
  halves 2509 4096 (p2509_13 inv) (p6605_13 inv)
private theorem p461_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 461 2048 :=
  halves 461 2048 (p461_12 inv) (p2509_12 inv)
private def b1485_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1485 12 w46 w51)
private theorem p1485_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1485 4096 :=
  cover inv provides shifted (by decide +kernel) b1485_12 1485 4096 (by decide +kernel)
private def b3533_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3533 14 w46 w37) (leaf 11725 14 w1 w37))
private theorem p3533_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3533 8192 :=
  cover inv provides shifted (by decide +kernel) b3533_13 3533 8192 (by decide +kernel)
private def b7629_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7629 16 w46 w37) (leaf 40397 16 w1 w37))
private theorem p7629_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7629 32768 :=
  cover inv provides shifted (by decide +kernel) b7629_15 7629 32768 (by decide +kernel)
private def b24013_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24013 19 w1 w37) (leaf 286157 19 w46 w37)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 155085 20 w70 w6) (leaf 679373 20 w104 w303)) (Row314RegisteredPathCover.Tree.branch (leaf 417229 20 w46 w37) (leaf 941517 20 w1 w37)))) (Row314RegisteredPathCover.Tree.branch (leaf 89549 18 w46 w37) (leaf 220621 18 w1 w37)))
private theorem p24013_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24013 65536 :=
  cover inv provides shifted (by decide +kernel) b24013_16 24013 65536 (by decide +kernel)
private def b56781_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 56781 17 w46 w37) (leaf 122317 17 w1 w37))
private theorem p56781_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 56781 65536 :=
  cover inv provides shifted (by decide +kernel) b56781_16 56781 65536 (by decide +kernel)
private theorem p24013_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24013 32768 :=
  halves 24013 32768 (p24013_16 inv) (p56781_16 inv)
private theorem p7629_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7629 16384 :=
  halves 7629 16384 (p7629_15 inv) (p24013_15 inv)
private def b15821_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15821 15 w1 w37) (leaf 32205 15 w46 w37))
private theorem p15821_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15821 16384 :=
  cover inv provides shifted (by decide +kernel) b15821_14 15821 16384 (by decide +kernel)
private theorem p7629_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7629 8192 :=
  halves 7629 8192 (p7629_14 inv) (p15821_14 inv)
private theorem p3533_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3533 4096 :=
  halves 3533 4096 (p3533_13 inv) (p7629_13 inv)
private theorem p1485_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1485 2048 :=
  halves 1485 2048 (p1485_12 inv) (p3533_12 inv)
private theorem p461_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 461 1024 :=
  halves 461 1024 (p461_11 inv) (p1485_11 inv)
private def b973_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 973 13 w1 w41) (leaf 5069 13 w1 w173)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3021 14 w1 w41) (leaf 11213 14 w1 w173)) (leaf 7117 13 w1 w181)))
private theorem p973_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 973 2048 :=
  cover inv provides shifted (by decide +kernel) b973_11 973 2048 (by decide +kernel)
private def b1997_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1997 14 w46 w173) (leaf 10189 14 w46 w186))
private theorem p1997_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1997 8192 :=
  cover inv provides shifted (by decide +kernel) b1997_13 1997 8192 (by decide +kernel)
private def b6093_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6093 15 w1 w229) (Row314RegisteredPathCover.Tree.branch (leaf 22477 16 w1 w181) (Row314RegisteredPathCover.Tree.branch (leaf 55245 17 w46 w186) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 120781 19 w1 w276) (leaf 382925 19 w1 w134)) (Row314RegisteredPathCover.Tree.branch (leaf 251853 19 w133 w51) (leaf 513997 19 w1 w408)))))) (leaf 14285 14 w1 w18))
private theorem p6093_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6093 8192 :=
  cover inv provides shifted (by decide +kernel) b6093_13 6093 8192 (by decide +kernel)
private theorem p1997_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1997 4096 :=
  halves 1997 4096 (p1997_13 inv) (p6093_13 inv)
private def b4045_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4045 15 w1 w204) (leaf 20429 15 w1 w41)) (leaf 12237 14 w1 w155)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8141 15 w1 w218) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24525 17 w1 w313) (leaf 90061 17 w1 w202)) (leaf 57293 16 w1 w279))) (leaf 16333 14 w1 w161)))
private theorem p4045_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4045 4096 :=
  cover inv provides shifted (by decide +kernel) b4045_12 4045 4096 (by decide +kernel)
private theorem p1997_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1997 2048 :=
  halves 1997 2048 (p1997_12 inv) (p4045_12 inv)
private theorem p973_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 973 1024 :=
  halves 973 1024 (p973_11 inv) (p1997_11 inv)
private theorem p461_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 461 512 :=
  halves 461 512 (p461_10 inv) (p973_10 inv)
private theorem p205_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 205 256 :=
  halves 205 256 (p205_9 inv) (p461_9 inv)
private theorem p77_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 77 128 :=
  halves 77 128 (p77_8 inv) (p205_8 inv)
private theorem p13_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 64 :=
  halves 13 64 (p13_7 inv) (p77_7 inv)
private def b45_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 45 10 w1 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 557 13 w1 w160) (Row314RegisteredPathCover.Tree.branch (leaf 4653 14 w1 w196) (leaf 12845 14 w1 w56))) (leaf 2605 12 w1 w145)) (leaf 1581 11 w1 w115)))
private theorem p45_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45 512 :=
  cover inv provides shifted (by decide +kernel) b45_9 45 512 (by decide +kernel)
private def b301_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 301 17 w78 w51) (Row314RegisteredPathCover.Tree.branch (leaf 65837 18 w1 w347) (Row314RegisteredPathCover.Tree.branch (leaf 196909 19 w1 w387) (leaf 459053 19 w1 w349)))) (leaf 33069 16 w1 w161)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16685 17 w1 w161) (leaf 82221 17 w1 w103)) (leaf 49453 16 w78 w51)))
private theorem p301_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 301 16384 :=
  cover inv provides shifted (by decide +kernel) b301_14 301 16384 (by decide +kernel)
private def b8493_14 : Row314RegisteredPathCover.Tree Slot := (leaf 8493 14 w1 w15)
private theorem p8493_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8493 16384 :=
  cover inv provides shifted (by decide +kernel) b8493_14 8493 16384 (by decide +kernel)
private theorem p301_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 301 8192 :=
  halves 301 8192 (p301_14 inv) (p8493_14 inv)
private def b4397_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4397 14 w78 w51) (leaf 12589 14 w78 w204))
private theorem p4397_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4397 8192 :=
  cover inv provides shifted (by decide +kernel) b4397_13 4397 8192 (by decide +kernel)
private theorem p301_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 301 4096 :=
  halves 301 4096 (p301_13 inv) (p4397_13 inv)
private def b2349_14 : Row314RegisteredPathCover.Tree Slot := (leaf 2349 14 w78 w195)
private theorem p2349_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2349 16384 :=
  cover inv provides shifted (by decide +kernel) b2349_14 2349 16384 (by decide +kernel)
private def b10541_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10541 19 w78 w59) (Row314RegisteredPathCover.Tree.branch (leaf 272685 20 w78 w282) (leaf 796973 20 w1 w246))) (Row314RegisteredPathCover.Tree.branch (leaf 141613 19 w1 w246) (leaf 403757 19 w331 w91))) (Row314RegisteredPathCover.Tree.branch (leaf 76077 18 w78 w349) (leaf 207149 18 w1 w246))) (leaf 43309 16 w78 w227))
private theorem p10541_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10541 32768 :=
  cover inv provides shifted (by decide +kernel) b10541_15 10541 32768 (by decide +kernel)
private def b26925_15 : Row314RegisteredPathCover.Tree Slot := (leaf 26925 15 w78 w18)
private theorem p26925_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26925 32768 :=
  cover inv provides shifted (by decide +kernel) b26925_15 26925 32768 (by decide +kernel)
private theorem p10541_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10541 16384 :=
  halves 10541 16384 (p10541_15 inv) (p26925_15 inv)
private theorem p2349_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2349 8192 :=
  halves 2349 8192 (p2349_14 inv) (p10541_14 inv)
private def b6445_13 : Row314RegisteredPathCover.Tree Slot := (leaf 6445 13 w1 w15)
private theorem p6445_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6445 8192 :=
  cover inv provides shifted (by decide +kernel) b6445_13 6445 8192 (by decide +kernel)
private theorem p2349_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2349 4096 :=
  halves 2349 4096 (p2349_13 inv) (p6445_13 inv)
private theorem p301_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 301 2048 :=
  halves 301 2048 (p301_12 inv) (p2349_12 inv)
private def b1325_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1325 13 w1 w161) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5421 15 w1 w145) (leaf 21805 15 w68 w18)) (leaf 13613 14 w1 w115))) (leaf 3373 12 w1 w15))
private theorem p1325_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1325 2048 :=
  cover inv provides shifted (by decide +kernel) b1325_11 1325 2048 (by decide +kernel)
private theorem p301_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 301 1024 :=
  halves 301 1024 (p301_11 inv) (p1325_11 inv)
private def b813_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 813 11 w1 w15) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1837 15 w1 w221) (leaf 18221 15 w1 w244)) (leaf 10029 14 w1 w207)) (leaf 5933 13 w1 w82)) (leaf 3885 12 w1 w155)))
private theorem p813_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 813 1024 :=
  cover inv provides shifted (by decide +kernel) b813_10 813 1024 (by decide +kernel)
private theorem p301_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 301 512 :=
  halves 301 512 (p301_10 inv) (p813_10 inv)
private theorem p45_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45 256 :=
  halves 45 256 (p45_9 inv) (p301_9 inv)
private def b173_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 173 10 w1 w82) (Row314RegisteredPathCover.Tree.branch (leaf 685 11 w1 w109) (leaf 1709 11 w1 w118))) (leaf 429 9 w1 w15))
private theorem p173_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 173 256 :=
  cover inv provides shifted (by decide +kernel) b173_8 173 256 (by decide +kernel)
private theorem p45_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45 128 :=
  halves 45 128 (p45_8 inv) (p173_8 inv)
private def b109_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 109 13 w1 w41) (leaf 4205 13 w1 w106))
private theorem p109_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109 4096 :=
  cover inv provides shifted (by decide +kernel) b109_12 109 4096 (by decide +kernel)
private def b2157_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2157 20 w1 w71) (leaf 526445 20 w1 w41))
private theorem p2157_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 524288 :=
  cover inv provides shifted (by decide +kernel) b2157_19 2157 524288 (by decide +kernel)
private def b264301_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 264301 22 w1 w71) (leaf 2361453 22 w1 w41)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1312877 24 w1 w71) (leaf 9701485 24 w1 w41)) (Row314RegisteredPathCover.Tree.branch (leaf 5507181 24 w522 w318) (leaf 13895789 24 w522 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 3410029 23 w1 w41) (leaf 7604333 23 w1 w71))))
private theorem p264301_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 264301 1048576 :=
  cover inv provides shifted (by decide +kernel) b264301_20 264301 1048576 (by decide +kernel)
private def b788589_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 788589 21 w1 w41) (leaf 1837165 21 w1 w71))
private theorem p788589_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 788589 1048576 :=
  cover inv provides shifted (by decide +kernel) b788589_20 788589 1048576 (by decide +kernel)
private theorem p264301_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 264301 524288 :=
  halves 264301 524288 (p264301_20 inv) (p788589_20 inv)
private theorem p2157_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 262144 :=
  halves 2157 262144 (p2157_19 inv) (p264301_19 inv)
private def b133229_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 133229 19 w1 w41) (leaf 395373 19 w1 w71))
private theorem p133229_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 133229 262144 :=
  cover inv provides shifted (by decide +kernel) b133229_18 133229 262144 (by decide +kernel)
private theorem p2157_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 131072 :=
  halves 2157 131072 (p2157_18 inv) (p133229_18 inv)
private def b67693_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 67693 18 w1 w41) (leaf 198765 18 w1 w71))
private theorem p67693_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 67693 131072 :=
  cover inv provides shifted (by decide +kernel) b67693_17 67693 131072 (by decide +kernel)
private theorem p2157_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 65536 :=
  halves 2157 65536 (p2157_17 inv) (p67693_17 inv)
private def b34925_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 34925 17 w1 w71) (leaf 100461 17 w1 w41))
private theorem p34925_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 34925 65536 :=
  cover inv provides shifted (by decide +kernel) b34925_16 34925 65536 (by decide +kernel)
private theorem p2157_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 32768 :=
  halves 2157 32768 (p2157_16 inv) (p34925_16 inv)
private def b18541_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 18541 16 w1 w41) (leaf 51309 16 w1 w71))
private theorem p18541_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18541 32768 :=
  cover inv provides shifted (by decide +kernel) b18541_15 18541 32768 (by decide +kernel)
private theorem p2157_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 16384 :=
  halves 2157 16384 (p2157_15 inv) (p18541_15 inv)
private def b10349_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 10349 15 w1 w71) (leaf 26733 15 w1 w41))
private theorem p10349_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10349 16384 :=
  cover inv provides shifted (by decide +kernel) b10349_14 10349 16384 (by decide +kernel)
private theorem p2157_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 8192 :=
  halves 2157 8192 (p2157_14 inv) (p10349_14 inv)
private def b6253_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 6253 14 w1 w41) (leaf 14445 14 w1 w71))
private theorem p6253_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6253 8192 :=
  cover inv provides shifted (by decide +kernel) b6253_13 6253 8192 (by decide +kernel)
private theorem p2157_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2157 4096 :=
  halves 2157 4096 (p2157_13 inv) (p6253_13 inv)
private theorem p109_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109 2048 :=
  halves 109 2048 (p109_12 inv) (p2157_12 inv)
private def b1133_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1133 12 w1 w106) (leaf 3181 12 w1 w41))
private theorem p1133_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1133 2048 :=
  cover inv provides shifted (by decide +kernel) b1133_11 1133 2048 (by decide +kernel)
private theorem p109_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109 1024 :=
  halves 109 1024 (p109_11 inv) (p1133_11 inv)
private def b621_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 621 11 w1 w106) (leaf 1645 11 w1 w41))
private theorem p621_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 621 1024 :=
  cover inv provides shifted (by decide +kernel) b621_10 621 1024 (by decide +kernel)
private theorem p109_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109 512 :=
  halves 109 512 (p109_10 inv) (p621_10 inv)
private def b365_10 : Row314RegisteredPathCover.Tree Slot := (leaf 365 10 w1 w80)
private theorem p365_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 365 1024 :=
  cover inv provides shifted (by decide +kernel) b365_10 365 1024 (by decide +kernel)
private def b877_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 877 16 w1 w174) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 33645 18 w1 w343) (leaf 164717 18 w1 w207)) (leaf 99181 17 w46 w186))) (leaf 17261 15 w1 w201)) (leaf 9069 14 w1 w107))
private theorem p877_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 877 8192 :=
  cover inv provides shifted (by decide +kernel) b877_13 877 8192 (by decide +kernel)
private def b4973_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4973 21 w1 w387) (leaf 1053549 21 w1 w230)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 529261 22 w133 w91) (leaf 2626413 22 w133 w186)) (Row314RegisteredPathCover.Tree.branch (leaf 1577837 22 w1 w230) (leaf 3674989 22 w1 w387)))) (Row314RegisteredPathCover.Tree.branch (leaf 267117 20 w1 w230) (leaf 791405 20 w1 w387)))
private theorem p4973_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4973 262144 :=
  cover inv provides shifted (by decide +kernel) b4973_18 4973 262144 (by decide +kernel)
private def b136045_18 : Row314RegisteredPathCover.Tree Slot := (leaf 136045 18 w1 w201)
private theorem p136045_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 136045 262144 :=
  cover inv provides shifted (by decide +kernel) b136045_18 136045 262144 (by decide +kernel)
private theorem p4973_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4973 131072 :=
  halves 4973 131072 (p4973_18 inv) (p136045_18 inv)
private def b70509_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 70509 21 w1 w194) (leaf 1119085 21 w1 w201)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 594797 22 w1 w201) (leaf 2691949 22 w1 w194)) (leaf 1643373 21 w260 w372))) (Row314RegisteredPathCover.Tree.branch (leaf 332653 20 w1 w194) (leaf 856941 20 w1 w201)))
private theorem p70509_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70509 262144 :=
  cover inv provides shifted (by decide +kernel) b70509_18 70509 262144 (by decide +kernel)
private def b201581_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 201581 19 w1 w71) (leaf 463725 19 w1 w201))
private theorem p201581_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 201581 262144 :=
  cover inv provides shifted (by decide +kernel) b201581_18 201581 262144 (by decide +kernel)
private theorem p70509_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70509 131072 :=
  halves 70509 131072 (p70509_18 inv) (p201581_18 inv)
private theorem p4973_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4973 65536 :=
  halves 4973 65536 (p4973_17 inv) (p70509_17 inv)
private def b37741_16 : Row314RegisteredPathCover.Tree Slot := (leaf 37741 16 w1 w107)
private theorem p37741_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37741 65536 :=
  cover inv provides shifted (by decide +kernel) b37741_16 37741 65536 (by decide +kernel)
private theorem p4973_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4973 32768 :=
  halves 4973 32768 (p4973_16 inv) (p37741_16 inv)
private def b21357_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 21357 18 w1 w332) (leaf 152429 18 w1 w107)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 86893 20 w1 w107) (leaf 611181 20 w1 w332)) (leaf 349037 19 w169 w230)) (Row314RegisteredPathCover.Tree.branch (leaf 217965 19 w1 w107) (leaf 480109 19 w1 w332))))
private theorem p21357_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21357 65536 :=
  cover inv provides shifted (by decide +kernel) b21357_16 21357 65536 (by decide +kernel)
private def b54125_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 54125 17 w1 w107) (leaf 119661 17 w1 w332))
private theorem p54125_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54125 65536 :=
  cover inv provides shifted (by decide +kernel) b54125_16 54125 65536 (by decide +kernel)
private theorem p21357_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21357 32768 :=
  halves 21357 32768 (p21357_16 inv) (p54125_16 inv)
private theorem p4973_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4973 16384 :=
  halves 4973 16384 (p4973_15 inv) (p21357_15 inv)
private def b13165_15 : Row314RegisteredPathCover.Tree Slot := (leaf 13165 15 w1 w107)
private theorem p13165_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13165 32768 :=
  cover inv provides shifted (by decide +kernel) b13165_15 13165 32768 (by decide +kernel)
private def b29549_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 29549 17 w1 w82) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 95085 19 w46 w379) (leaf 357229 19 w46 w134)) (Row314RegisteredPathCover.Tree.branch (leaf 226157 19 w1 w231) (leaf 488301 19 w1 w362))))
private theorem p29549_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29549 65536 :=
  cover inv provides shifted (by decide +kernel) b29549_16 29549 65536 (by decide +kernel)
private def b62317_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 62317 19 w1 w80) (leaf 324461 19 w1 w82))
private theorem p62317_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62317 262144 :=
  cover inv provides shifted (by decide +kernel) b62317_18 62317 262144 (by decide +kernel)
private def b193389_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 193389 20 w1 w80) (leaf 717677 20 w1 w82))
private theorem p193389_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 193389 524288 :=
  cover inv provides shifted (by decide +kernel) b193389_19 193389 524288 (by decide +kernel)
private def b455533_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 455533 23 w1 w498) (leaf 4649837 23 w1 w506))
private theorem p455533_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455533 4194304 :=
  cover inv provides shifted (by decide +kernel) b455533_22 455533 4194304 (by decide +kernel)
private def b2552685_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2552685 24 w1 w80) (leaf 10941293 24 w1 w82)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6746989 26 w1 w80) (leaf 40301421 26 w1 w82)) (leaf 23524205 25 w46 w256)) (Row314RegisteredPathCover.Tree.branch (leaf 15135597 25 w1 w82) (leaf 31912813 25 w1 w80))))
private theorem p2552685_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2552685 4194304 :=
  cover inv provides shifted (by decide +kernel) b2552685_22 2552685 4194304 (by decide +kernel)
private theorem p455533_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455533 2097152 :=
  halves 455533 2097152 (p455533_22 inv) (p2552685_22 inv)
private def b1504109_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1504109 22 w1 w80) (leaf 3601261 22 w1 w82))
private theorem p1504109_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1504109 2097152 :=
  cover inv provides shifted (by decide +kernel) b1504109_21 1504109 2097152 (by decide +kernel)
private theorem p455533_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455533 1048576 :=
  halves 455533 1048576 (p455533_21 inv) (p1504109_21 inv)
private def b979821_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 979821 21 w1 w80) (leaf 2028397 21 w1 w82))
private theorem p979821_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 979821 1048576 :=
  cover inv provides shifted (by decide +kernel) b979821_20 979821 1048576 (by decide +kernel)
private theorem p455533_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 455533 524288 :=
  halves 455533 524288 (p455533_20 inv) (p979821_20 inv)
private theorem p193389_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 193389 262144 :=
  halves 193389 262144 (p193389_19 inv) (p455533_19 inv)
private theorem p62317_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62317 131072 :=
  halves 62317 131072 (p62317_18 inv) (p193389_18 inv)
private def b127853_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 127853 18 w1 w18) (leaf 258925 18 w1 w82))
private theorem p127853_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127853 131072 :=
  cover inv provides shifted (by decide +kernel) b127853_17 127853 131072 (by decide +kernel)
private theorem p62317_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62317 65536 :=
  halves 62317 65536 (p62317_17 inv) (p127853_17 inv)
private theorem p29549_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29549 32768 :=
  halves 29549 32768 (p29549_16 inv) (p62317_16 inv)
private theorem p13165_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13165 16384 :=
  halves 13165 16384 (p13165_15 inv) (p29549_15 inv)
private theorem p4973_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4973 8192 :=
  halves 4973 8192 (p4973_14 inv) (p13165_14 inv)
private theorem p877_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 877 4096 :=
  halves 877 4096 (p877_13 inv) (p4973_13 inv)
private def b2925_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2925 13 w1 w107) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7021 15 w1 w230) (leaf 23405 15 w1 w41)) (leaf 15213 14 w1 w82)))
private theorem p2925_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2925 4096 :=
  cover inv provides shifted (by decide +kernel) b2925_12 2925 4096 (by decide +kernel)
private theorem p877_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 877 2048 :=
  halves 877 2048 (p877_12 inv) (p2925_12 inv)
private def b1901_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1901 12 w1 w107) (Row314RegisteredPathCover.Tree.branch (leaf 3949 13 w1 w41) (leaf 8045 13 w1 w173)))
private theorem p1901_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1901 2048 :=
  cover inv provides shifted (by decide +kernel) b1901_11 1901 2048 (by decide +kernel)
private theorem p877_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 877 1024 :=
  halves 877 1024 (p877_11 inv) (p1901_11 inv)
private theorem p365_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 365 512 :=
  halves 365 512 (p365_10 inv) (p877_10 inv)
private theorem p109_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109 256 :=
  halves 109 256 (p109_9 inv) (p365_9 inv)
private def b237_15 : Row314RegisteredPathCover.Tree Slot := (leaf 237 15 w1 w145)
private theorem p237_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 32768 :=
  cover inv provides shifted (by decide +kernel) b237_15 237 32768 (by decide +kernel)
private def b16621_18 : Row314RegisteredPathCover.Tree Slot := (leaf 16621 18 w54 w183)
private theorem p16621_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16621 262144 :=
  cover inv provides shifted (by decide +kernel) b16621_18 16621 262144 (by decide +kernel)
private def b147693_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 147693 20 w1 w160) (leaf 671981 20 w1 w303))
private theorem p147693_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 147693 524288 :=
  cover inv provides shifted (by decide +kernel) b147693_19 147693 524288 (by decide +kernel)
private def b409837_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 409837 21 w1 w160) (leaf 1458413 21 w1 w303))
private theorem p409837_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 409837 1048576 :=
  cover inv provides shifted (by decide +kernel) b409837_20 409837 1048576 (by decide +kernel)
private def b934125_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 934125 23 w1 w160) (leaf 5128429 23 w1 w303)) (Row314RegisteredPathCover.Tree.branch (leaf 3031277 23 w370 w473) (Row314RegisteredPathCover.Tree.branch (leaf 7225581 24 w1 w303) (leaf 15614189 24 w1 w160)))) (Row314RegisteredPathCover.Tree.branch (leaf 1982701 22 w1 w303) (leaf 4079853 22 w1 w160)))
private theorem p934125_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 934125 1048576 :=
  cover inv provides shifted (by decide +kernel) b934125_20 934125 1048576 (by decide +kernel)
private theorem p409837_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 409837 524288 :=
  halves 409837 524288 (p409837_20 inv) (p934125_20 inv)
private theorem p147693_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 147693 262144 :=
  halves 147693 262144 (p147693_19 inv) (p409837_19 inv)
private theorem p16621_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16621 131072 :=
  halves 16621 131072 (p16621_18 inv) (p147693_18 inv)
private def b82157_17 : Row314RegisteredPathCover.Tree Slot := (leaf 82157 17 w237 w183)
private theorem p82157_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82157 131072 :=
  cover inv provides shifted (by decide +kernel) b82157_17 82157 131072 (by decide +kernel)
private theorem p16621_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16621 65536 :=
  halves 16621 65536 (p16621_17 inv) (p82157_17 inv)
private def b49389_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 49389 17 w1 w318) (leaf 114925 17 w1 w160))
private theorem p49389_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 49389 65536 :=
  cover inv provides shifted (by decide +kernel) b49389_16 49389 65536 (by decide +kernel)
private theorem p16621_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16621 32768 :=
  halves 16621 32768 (p16621_16 inv) (p49389_16 inv)
private theorem p237_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 16384 :=
  halves 237 16384 (p237_15 inv) (p16621_15 inv)
private def b8429_14 : Row314RegisteredPathCover.Tree Slot := (leaf 8429 14 w1 w201)
private theorem p8429_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8429 16384 :=
  cover inv provides shifted (by decide +kernel) b8429_14 8429 16384 (by decide +kernel)
private theorem p237_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 8192 :=
  halves 237 8192 (p237_14 inv) (p8429_14 inv)
private def b4333_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4333 19 w1 w118) (leaf 266477 19 w1 w202)) (leaf 135405 18 w1 w232)) (Row314RegisteredPathCover.Tree.branch (leaf 69869 18 w1 w118) (leaf 200941 18 w1 w202))) (Row314RegisteredPathCover.Tree.branch (leaf 37101 17 w1 w118) (leaf 102637 17 w1 w202))) (leaf 20717 15 w1 w201))
private theorem p4333_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4333 16384 :=
  cover inv provides shifted (by decide +kernel) b4333_14 4333 16384 (by decide +kernel)
private def b12525_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12525 18 w1 w201) (leaf 143597 18 w1 w37)) (Row314RegisteredPathCover.Tree.branch (leaf 78061 18 w1 w350) (Row314RegisteredPathCover.Tree.branch (leaf 209133 19 w1 w201) (leaf 471277 19 w1 w37)))) (Row314RegisteredPathCover.Tree.branch (leaf 45293 17 w1 w37) (leaf 110829 17 w1 w201)))
private theorem p12525_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12525 32768 :=
  cover inv provides shifted (by decide +kernel) b12525_15 12525 32768 (by decide +kernel)
private def b28909_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 28909 16 w1 w37) (leaf 61677 16 w1 w201))
private theorem p28909_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28909 32768 :=
  cover inv provides shifted (by decide +kernel) b28909_15 28909 32768 (by decide +kernel)
private theorem p12525_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12525 16384 :=
  halves 12525 16384 (p12525_15 inv) (p28909_15 inv)
private theorem p4333_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4333 8192 :=
  halves 4333 8192 (p4333_14 inv) (p12525_14 inv)
private theorem p237_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 4096 :=
  halves 237 4096 (p237_13 inv) (p4333_13 inv)
private def b2285_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2285 17 w1 w174) (Row314RegisteredPathCover.Tree.branch (leaf 67821 18 w1 w258) (leaf 198893 18 w1 w134)))
private theorem p2285_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2285 65536 :=
  cover inv provides shifted (by decide +kernel) b2285_16 2285 65536 (by decide +kernel)
private def b35053_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 35053 19 w1 w368) (leaf 297197 19 w1 w136)) (Row314RegisteredPathCover.Tree.branch (leaf 166125 19 w46 w274) (Row314RegisteredPathCover.Tree.branch (leaf 428269 20 w1 w368) (leaf 952557 20 w1 w41))))
private theorem p35053_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35053 131072 :=
  cover inv provides shifted (by decide +kernel) b35053_17 35053 131072 (by decide +kernel)
private def b100589_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 100589 19 w1 w145) (Row314RegisteredPathCover.Tree.branch (leaf 362733 20 w1 w82) (leaf 887021 20 w1 w196))) (leaf 231661 18 w1 w368))
private theorem p100589_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 100589 131072 :=
  cover inv provides shifted (by decide +kernel) b100589_17 100589 131072 (by decide +kernel)
private theorem p35053_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 35053 65536 :=
  halves 35053 65536 (p35053_17 inv) (p100589_17 inv)
private theorem p2285_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2285 32768 :=
  halves 2285 32768 (p2285_16 inv) (p35053_16 inv)
private def b18669_15 : Row314RegisteredPathCover.Tree Slot := (leaf 18669 15 w1 w246)
private theorem p18669_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 18669 32768 :=
  cover inv provides shifted (by decide +kernel) b18669_15 18669 32768 (by decide +kernel)
private theorem p2285_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2285 16384 :=
  halves 2285 16384 (p2285_15 inv) (p18669_15 inv)
private def b10477_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10477 17 w1 w288) (Row314RegisteredPathCover.Tree.branch (leaf 76013 18 w1 w221) (leaf 207085 18 w1 w207))) (leaf 43245 16 w1 w82))
private theorem p10477_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10477 32768 :=
  cover inv provides shifted (by decide +kernel) b10477_15 10477 32768 (by decide +kernel)
private def b26861_16 : Row314RegisteredPathCover.Tree Slot := (leaf 26861 16 w1 w276)
private theorem p26861_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26861 65536 :=
  cover inv provides shifted (by decide +kernel) b26861_16 26861 65536 (by decide +kernel)
private def b59629_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 59629 19 w46 w134) (leaf 321773 19 w1 w396)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 190701 20 w1 w134) (leaf 714989 20 w1 w396)) (Row314RegisteredPathCover.Tree.branch (leaf 452845 20 w430 w6) (Row314RegisteredPathCover.Tree.branch (leaf 977133 21 w1 w396) (leaf 2025709 21 w1 w134))))) (leaf 125165 17 w1 w82))
private theorem p59629_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 59629 65536 :=
  cover inv provides shifted (by decide +kernel) b59629_16 59629 65536 (by decide +kernel)
private theorem p26861_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26861 32768 :=
  halves 26861 32768 (p26861_16 inv) (p59629_16 inv)
private theorem p10477_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10477 16384 :=
  halves 10477 16384 (p10477_15 inv) (p26861_15 inv)
private theorem p2285_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2285 8192 :=
  halves 2285 8192 (p2285_14 inv) (p10477_14 inv)
private def b6381_15 : Row314RegisteredPathCover.Tree Slot := (leaf 6381 15 w1 w136)
private theorem p6381_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6381 32768 :=
  cover inv provides shifted (by decide +kernel) b6381_15 6381 32768 (by decide +kernel)
private def b22765_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22765 21 w448 w6) (leaf 1071341 21 w46 w134)) (leaf 547053 20 w68 w134)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 284909 21 w1 w201) (leaf 1333485 21 w1 w134)) (leaf 809197 20 w46 w134)))
private theorem p22765_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22765 262144 :=
  cover inv provides shifted (by decide +kernel) b22765_18 22765 262144 (by decide +kernel)
private def b153837_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 153837 21 w54 w438) (Row314RegisteredPathCover.Tree.branch (leaf 1202413 22 w1 w218) (leaf 3299565 22 w237 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 678125 21 w1 w41) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1726701 23 w502 w183) (Row314RegisteredPathCover.Tree.branch (leaf 5921005 24 w518 w183) (leaf 14309613 24 w68 w274))) (leaf 3823853 22 w54 w438))))
private theorem p153837_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 153837 524288 :=
  cover inv provides shifted (by decide +kernel) b153837_19 153837 524288 (by decide +kernel)
private def b415981_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 415981 22 w1 w368) (Row314RegisteredPathCover.Tree.branch (leaf 2513133 23 w46 w438) (leaf 6707437 23 w46 w91))) (Row314RegisteredPathCover.Tree.branch (leaf 1464557 22 w46 w91) (leaf 3561709 22 w46 w221)))
private theorem p415981_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 415981 1048576 :=
  cover inv provides shifted (by decide +kernel) b415981_20 415981 1048576 (by decide +kernel)
private def b940269_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 940269 25 w1 w425) (leaf 17717485 25 w1 w91)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9328877 26 w1 w425) (leaf 42883309 26 w1 w276)) (leaf 26106093 25 w46 w316))) (leaf 5134573 23 w54 w186)) (Row314RegisteredPathCover.Tree.branch (leaf 3037421 23 w1 w425) (leaf 7231725 23 w46 w37)))
private theorem p940269_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 940269 2097152 :=
  cover inv provides shifted (by decide +kernel) b940269_21 940269 2097152 (by decide +kernel)
private def b1988845_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1988845 21 w1 w368)
private theorem p1988845_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1988845 2097152 :=
  cover inv provides shifted (by decide +kernel) b1988845_21 1988845 2097152 (by decide +kernel)
private theorem p940269_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 940269 1048576 :=
  halves 940269 1048576 (p940269_21 inv) (p1988845_21 inv)
private theorem p415981_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 415981 524288 :=
  halves 415981 524288 (p415981_20 inv) (p940269_20 inv)
private theorem p153837_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 153837 262144 :=
  halves 153837 262144 (p153837_19 inv) (p415981_19 inv)
private theorem p22765_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22765 131072 :=
  halves 22765 131072 (p22765_18 inv) (p153837_18 inv)
private def b88301_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 88301 19 w1 w201) (Row314RegisteredPathCover.Tree.branch (leaf 350445 20 w1 w425) (Row314RegisteredPathCover.Tree.branch (leaf 874733 21 w1 w173) (leaf 1923309 21 w1 w472)))) (Row314RegisteredPathCover.Tree.branch (leaf 219373 19 w237 w183) (leaf 481517 19 w1 w368)))
private theorem p88301_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 88301 131072 :=
  cover inv provides shifted (by decide +kernel) b88301_17 88301 131072 (by decide +kernel)
private theorem p22765_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22765 65536 :=
  halves 22765 65536 (p22765_17 inv) (p88301_17 inv)
private def b55533_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 55533 20 w1 w276) (Row314RegisteredPathCover.Tree.branch (leaf 579821 21 w1 w145) (leaf 1628397 21 w68 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 317677 20 w68 w183) (Row314RegisteredPathCover.Tree.branch (leaf 841965 21 w1 w103) (leaf 1890541 21 w1 w276))))
private theorem p55533_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 55533 262144 :=
  cover inv provides shifted (by decide +kernel) b55533_18 55533 262144 (by decide +kernel)
private def b186605_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 186605 20 w46 w51) (leaf 710893 20 w46 w438)) (leaf 448749 19 w68 w183))
private theorem p186605_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 186605 262144 :=
  cover inv provides shifted (by decide +kernel) b186605_18 186605 262144 (by decide +kernel)
private theorem p55533_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 55533 131072 :=
  halves 55533 131072 (p55533_18 inv) (p186605_18 inv)
private def b121069_18 : Row314RegisteredPathCover.Tree Slot := (leaf 121069 18 w68 w183)
private theorem p121069_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 121069 262144 :=
  cover inv provides shifted (by decide +kernel) b121069_18 121069 262144 (by decide +kernel)
private def b252141_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 252141 24 w1 w516) (leaf 8640749 24 w1 w194)) (leaf 4446445 23 w68 w80)) (leaf 2349293 22 w68 w134)) (leaf 1300717 21 w68 w186))
private theorem p252141_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 252141 1048576 :=
  cover inv provides shifted (by decide +kernel) b252141_20 252141 1048576 (by decide +kernel)
private def b776429_23 : Row314RegisteredPathCover.Tree Slot := (leaf 776429 23 w46 w195)
private theorem p776429_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 776429 8388608 :=
  cover inv provides shifted (by decide +kernel) b776429_23 776429 8388608 (by decide +kernel)
private def b4970733_24 : Row314RegisteredPathCover.Tree Slot := (leaf 4970733 24 w68 w186)
private theorem p4970733_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4970733 16777216 :=
  cover inv provides shifted (by decide +kernel) b4970733_24 4970733 16777216 (by decide +kernel)
private def b13359341_25 : Row314RegisteredPathCover.Tree Slot := (leaf 13359341 25 w1 w246)
private theorem p13359341_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13359341 33554432 :=
  cover inv provides shifted (by decide +kernel) b13359341_25 13359341 33554432 (by decide +kernel)
private def b30136557_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30136557 29 w1 w212) (leaf 298572013 29 w1 w540)) (leaf 164354285 28 w237 w555)) (Row314RegisteredPathCover.Tree.branch (leaf 97245421 28 w68 w551) (Row314RegisteredPathCover.Tree.branch (leaf 231463149 29 w68 w243) (leaf 499898605 29 w46 w507))))
private theorem p30136557_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30136557 67108864 :=
  cover inv provides shifted (by decide +kernel) b30136557_26 30136557 67108864 (by decide +kernel)
private def b63690989_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 63690989 27 w1 w546) (Row314RegisteredPathCover.Tree.branch (leaf 130799853 28 w68 w302) (leaf 265017581 28 w1 w233)))
private theorem p63690989_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 63690989 67108864 :=
  cover inv provides shifted (by decide +kernel) b63690989_26 63690989 67108864 (by decide +kernel)
private theorem p30136557_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30136557 33554432 :=
  halves 30136557 33554432 (p30136557_26 inv) (p63690989_26 inv)
private theorem p13359341_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13359341 16777216 :=
  halves 13359341 16777216 (p13359341_25 inv) (p30136557_25 inv)
private theorem p4970733_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4970733 8388608 :=
  halves 4970733 8388608 (p4970733_24 inv) (p13359341_24 inv)
private theorem p776429_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 776429 4194304 :=
  halves 776429 4194304 (p776429_23 inv) (p4970733_23 inv)
private def b2873581_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2873581 23 w68 w186) (leaf 7067885 23 w1 w246))
private theorem p2873581_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2873581 4194304 :=
  cover inv provides shifted (by decide +kernel) b2873581_22 2873581 4194304 (by decide +kernel)
private theorem p776429_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 776429 2097152 :=
  halves 776429 2097152 (p776429_22 inv) (p2873581_22 inv)
private def b1825005_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1825005 22 w46 w195) (leaf 3922157 22 w68 w186))
private theorem p1825005_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1825005 2097152 :=
  cover inv provides shifted (by decide +kernel) b1825005_21 1825005 2097152 (by decide +kernel)
private theorem p776429_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 776429 1048576 :=
  halves 776429 1048576 (p776429_21 inv) (p1825005_21 inv)
private theorem p252141_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 252141 524288 :=
  halves 252141 524288 (p252141_20 inv) (p776429_20 inv)
private def b514285_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 514285 22 w1 w233) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2611437 25 w68 w529) (leaf 19388653 25 w477 w378)) (Row314RegisteredPathCover.Tree.branch (leaf 11000045 25 w1 w438) (leaf 27777261 25 w1 w276))) (leaf 6805741 23 w1 w509)))
private theorem p514285_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 514285 2097152 :=
  cover inv provides shifted (by decide +kernel) b514285_21 514285 2097152 (by decide +kernel)
private def b1562861_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1562861 23 w464 w438) (leaf 5757165 23 w1 w233)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3660013 24 w1 w233) (Row314RegisteredPathCover.Tree.branch (leaf 12048621 25 w46 w480) (leaf 28825837 25 w1 w536))) (leaf 7854317 23 w513 w438)))
private theorem p1562861_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1562861 2097152 :=
  cover inv provides shifted (by decide +kernel) b1562861_21 1562861 2097152 (by decide +kernel)
private theorem p514285_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 514285 1048576 :=
  halves 514285 1048576 (p514285_21 inv) (p1562861_21 inv)
private def b1038573_25 : Row314RegisteredPathCover.Tree Slot := (leaf 1038573 25 w169 w438)
private theorem p1038573_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1038573 33554432 :=
  cover inv provides shifted (by decide +kernel) b1038573_25 1038573 33554432 (by decide +kernel)
private def b17815789_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17815789 29 w50 w76) (Row314RegisteredPathCover.Tree.branch (leaf 286251245 30 w68 w227) (Row314RegisteredPathCover.Tree.branch (leaf 823122157 31 w46 w76) (leaf 1896863981 31 w1 w284)))) (Row314RegisteredPathCover.Tree.branch (leaf 152033517 29 w68 w227) (leaf 420468973 29 w1 w284)))
private theorem p17815789_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17815789 134217728 :=
  cover inv provides shifted (by decide +kernel) b17815789_27 17815789 134217728 (by decide +kernel)
private def b84924653_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 84924653 30 w68 w539) (leaf 621795565 30 w464 w134)) (leaf 353360109 29 w68 w561)) (leaf 219142381 28 w1 w284))
private theorem p84924653_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 84924653 134217728 :=
  cover inv provides shifted (by decide +kernel) b84924653_27 84924653 134217728 (by decide +kernel)
private theorem p17815789_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17815789 67108864 :=
  halves 17815789 67108864 (p17815789_27 inv) (p84924653_27 inv)
private def b51370221_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 51370221 27 w1 w284) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 118479085 29 w518 w378) (leaf 386914541 29 w68 w337)) (leaf 252696813 28 w68 w551)))
private theorem p51370221_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51370221 67108864 :=
  cover inv provides shifted (by decide +kernel) b51370221_26 51370221 67108864 (by decide +kernel)
private theorem p17815789_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17815789 33554432 :=
  halves 17815789 33554432 (p17815789_26 inv) (p51370221_26 inv)
private theorem p1038573_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1038573 16777216 :=
  halves 1038573 16777216 (p1038573_25 inv) (p17815789_25 inv)
private def b9427181_24 : Row314RegisteredPathCover.Tree Slot := (leaf 9427181 24 w46 w480)
private theorem p9427181_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9427181 16777216 :=
  cover inv provides shifted (by decide +kernel) b9427181_24 9427181 16777216 (by decide +kernel)
private theorem p1038573_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1038573 8388608 :=
  halves 1038573 8388608 (p1038573_24 inv) (p9427181_24 inv)
private def b5232877_25 : Row314RegisteredPathCover.Tree Slot := (leaf 5232877 25 w46 w480)
private theorem p5232877_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5232877 33554432 :=
  cover inv provides shifted (by decide +kernel) b5232877_25 5232877 33554432 (by decide +kernel)
private def b22010093_26 : Row314RegisteredPathCover.Tree Slot := (leaf 22010093 26 w430 w438)
private theorem p22010093_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22010093 67108864 :=
  cover inv provides shifted (by decide +kernel) b22010093_26 22010093 67108864 (by decide +kernel)
private def b55564525_27 : Row314RegisteredPathCover.Tree Slot := (leaf 55564525 27 w1 w532)
private theorem p55564525_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 55564525 134217728 :=
  cover inv provides shifted (by decide +kernel) b55564525_27 55564525 134217728 (by decide +kernel)
private def b122673389_30 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 122673389 32 w46 w186) (leaf 2270157037 32 w68 w308)) (leaf 1196415213 31 w46 w494))
private theorem p122673389_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 122673389 1073741824 :=
  cover inv provides shifted (by decide +kernel) b122673389_30 122673389 1073741824 (by decide +kernel)
private def b659544301_31 : Row314RegisteredPathCover.Tree Slot := (leaf 659544301 31 w46 w186)
private theorem p659544301_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 659544301 2147483648 :=
  cover inv provides shifted (by decide +kernel) b659544301_31 659544301 2147483648 (by decide +kernel)
private def b1733286125_31 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1733286125 36 w141 w494) (leaf 36093024493 36 w46 w569)) (leaf 18913155309 35 w141 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 10323220717 35 w382 w378) (Row314RegisteredPathCover.Tree.branch (leaf 27503089901 36 w341 w342) (leaf 61862828269 36 w141 w76)))) (leaf 6028253421 33 w513 w528)) (leaf 3880769773 32 w46 w449))
private theorem p1733286125_31 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1733286125 2147483648 :=
  cover inv provides shifted (by decide +kernel) b1733286125_31 1733286125 2147483648 (by decide +kernel)
private theorem p659544301_30 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 659544301 1073741824 :=
  halves 659544301 1073741824 (p659544301_31 inv) (p1733286125_31 inv)
private theorem p122673389_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 122673389 536870912 :=
  halves 122673389 536870912 (p122673389_30 inv) (p659544301_30 inv)
private def b391108845_29 : Row314RegisteredPathCover.Tree Slot := (leaf 391108845 29 w68 w307)
private theorem p391108845_29 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 391108845 536870912 :=
  cover inv provides shifted (by decide +kernel) b391108845_29 391108845 536870912 (by decide +kernel)
private theorem p122673389_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 122673389 268435456 :=
  halves 122673389 268435456 (p122673389_29 inv) (p391108845_29 inv)
private def b256891117_28 : Row314RegisteredPathCover.Tree Slot := (leaf 256891117 28 w46 w76)
private theorem p256891117_28 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256891117 268435456 :=
  cover inv provides shifted (by decide +kernel) b256891117_28 256891117 268435456 (by decide +kernel)
private theorem p122673389_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 122673389 134217728 :=
  halves 122673389 134217728 (p122673389_28 inv) (p256891117_28 inv)
private theorem p55564525_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 55564525 67108864 :=
  halves 55564525 67108864 (p55564525_27 inv) (p122673389_27 inv)
private theorem p22010093_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22010093 33554432 :=
  halves 22010093 33554432 (p22010093_26 inv) (p55564525_26 inv)
private theorem p5232877_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5232877 16777216 :=
  halves 5232877 16777216 (p5232877_25 inv) (p22010093_25 inv)
private def b13621485_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13621485 25 w1 w532) (leaf 30398701 25 w430 w438))
private theorem p13621485_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13621485 16777216 :=
  cover inv provides shifted (by decide +kernel) b13621485_24 13621485 16777216 (by decide +kernel)
private theorem p5232877_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5232877 8388608 :=
  halves 5232877 8388608 (p5232877_24 inv) (p13621485_24 inv)
private theorem p1038573_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1038573 4194304 :=
  halves 1038573 4194304 (p1038573_23 inv) (p5232877_23 inv)
private def b3135725_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3135725 27 w1 w233) (leaf 70244589 27 w1 w246)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 36690157 28 w1 w246) (leaf 170907885 28 w1 w233)) (leaf 103799021 27 w46 w134))) (Row314RegisteredPathCover.Tree.branch (leaf 19912941 26 w1 w233) (leaf 53467373 26 w1 w246))) (leaf 11524333 24 w46 w76))
private theorem p3135725_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3135725 8388608 :=
  cover inv provides shifted (by decide +kernel) b3135725_23 3135725 8388608 (by decide +kernel)
private def b7330029_23 : Row314RegisteredPathCover.Tree Slot := (leaf 7330029 23 w46 w480)
private theorem p7330029_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7330029 8388608 :=
  cover inv provides shifted (by decide +kernel) b7330029_23 7330029 8388608 (by decide +kernel)
private theorem p3135725_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3135725 4194304 :=
  halves 3135725 4194304 (p3135725_23 inv) (p7330029_23 inv)
private theorem p1038573_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1038573 2097152 :=
  halves 1038573 2097152 (p1038573_22 inv) (p3135725_22 inv)
private def b2087149_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2087149 24 w68 w37) (Row314RegisteredPathCover.Tree.branch (leaf 10475757 25 w68 w194) (leaf 27252973 25 w68 w303))) (Row314RegisteredPathCover.Tree.branch (leaf 6281453 24 w1 w101) (leaf 14670061 24 w237 w438))) (leaf 4184301 22 w46 w480))
private theorem p2087149_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2087149 2097152 :=
  cover inv provides shifted (by decide +kernel) b2087149_21 2087149 2097152 (by decide +kernel)
private theorem p1038573_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1038573 1048576 :=
  halves 1038573 1048576 (p1038573_21 inv) (p2087149_21 inv)
private theorem p514285_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 514285 524288 :=
  halves 514285 524288 (p514285_20 inv) (p1038573_20 inv)
private theorem p252141_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 252141 262144 :=
  halves 252141 262144 (p252141_19 inv) (p514285_19 inv)
private theorem p121069_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 121069 131072 :=
  halves 121069 131072 (p121069_18 inv) (p252141_18 inv)
private theorem p55533_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 55533 65536 :=
  halves 55533 65536 (p55533_17 inv) (p121069_17 inv)
private theorem p22765_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22765 32768 :=
  halves 22765 32768 (p22765_16 inv) (p55533_16 inv)
private theorem p6381_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6381 16384 :=
  halves 6381 16384 (p6381_15 inv) (p22765_15 inv)
private def b14573_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14573 17 w70 w183) (Row314RegisteredPathCover.Tree.branch (leaf 80109 18 w46 w51) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 211181 21 w1 w360) (leaf 1259757 21 w1 w246)) (leaf 735469 20 w46 w308)) (Row314RegisteredPathCover.Tree.branch (leaf 473325 20 w1 w246) (leaf 997613 20 w1 w360))))) (leaf 47341 16 w1 w136))
private theorem p14573_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14573 32768 :=
  cover inv provides shifted (by decide +kernel) b14573_15 14573 32768 (by decide +kernel)
private def b30957_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30957 17 w1 w136) (Row314RegisteredPathCover.Tree.branch (leaf 96493 18 w68 w183) (Row314RegisteredPathCover.Tree.branch (leaf 227565 19 w54 w183) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 489709 21 w46 w183) (leaf 1538285 21 w46 w159)) (leaf 1013997 20 w78 w274))))) (leaf 63725 16 w70 w204))
private theorem p30957_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30957 32768 :=
  cover inv provides shifted (by decide +kernel) b30957_15 30957 32768 (by decide +kernel)
private theorem p14573_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14573 16384 :=
  halves 14573 16384 (p14573_15 inv) (p30957_15 inv)
private theorem p6381_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6381 8192 :=
  halves 6381 8192 (p6381_14 inv) (p14573_14 inv)
private theorem p2285_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2285 4096 :=
  halves 2285 4096 (p2285_13 inv) (p6381_13 inv)
private theorem p237_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 2048 :=
  halves 237 2048 (p237_12 inv) (p2285_12 inv)
private def b1261_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1261 14 w1 w190) (leaf 9453 14 w1 w204)) (leaf 5357 13 w1 w82))
private theorem p1261_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1261 4096 :=
  cover inv provides shifted (by decide +kernel) b1261_12 1261 4096 (by decide +kernel)
private def b3309_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3309 16 w1 w18) (leaf 36077 16 w1 w174))
private theorem p3309_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3309 32768 :=
  cover inv provides shifted (by decide +kernel) b3309_15 3309 32768 (by decide +kernel)
private def b19693_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19693 17 w1 w18) (leaf 85229 17 w1 w174)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 52461 18 w1 w345) (Row314RegisteredPathCover.Tree.branch (leaf 183533 19 w1 w292) (leaf 445677 19 w1 w174))) (Row314RegisteredPathCover.Tree.branch (leaf 117997 18 w1 w292) (leaf 249069 18 w1 w174))))
private theorem p19693_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19693 32768 :=
  cover inv provides shifted (by decide +kernel) b19693_15 19693 32768 (by decide +kernel)
private theorem p3309_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3309 16384 :=
  halves 3309 16384 (p3309_15 inv) (p19693_15 inv)
private def b11501_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 11501 15 w1 w18) (leaf 27885 15 w1 w174))
private theorem p11501_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11501 16384 :=
  cover inv provides shifted (by decide +kernel) b11501_14 11501 16384 (by decide +kernel)
private theorem p3309_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3309 8192 :=
  halves 3309 8192 (p3309_14 inv) (p11501_14 inv)
private def b7405_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7405 15 w1 w231) (Row314RegisteredPathCover.Tree.branch (leaf 23789 16 w1 w281) (leaf 56557 16 w1 w207))) (leaf 15597 14 w1 w174))
private theorem p7405_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7405 8192 :=
  cover inv provides shifted (by decide +kernel) b7405_13 7405 8192 (by decide +kernel)
private theorem p3309_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3309 4096 :=
  halves 3309 4096 (p3309_13 inv) (p7405_13 inv)
private theorem p1261_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1261 2048 :=
  halves 1261 2048 (p1261_12 inv) (p3309_12 inv)
private theorem p237_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 1024 :=
  halves 237 1024 (p237_11 inv) (p1261_11 inv)
private def b749_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 749 15 w1 w218) (Row314RegisteredPathCover.Tree.branch (leaf 17133 16 w1 w279) (Row314RegisteredPathCover.Tree.branch (leaf 49901 17 w1 w118) (leaf 115437 17 w46 w173))))
private theorem p749_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 749 16384 :=
  cover inv provides shifted (by decide +kernel) b749_14 749 16384 (by decide +kernel)
private def b8941_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8941 16 w1 w218) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 41709 19 w1 w183) (leaf 303853 19 w1 w231)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 172781 20 w46 w303) (leaf 697069 20 w46 w18)) (Row314RegisteredPathCover.Tree.branch (leaf 434925 20 w1 w183) (leaf 959213 20 w1 w231)))) (leaf 107245 17 w46 w274)))
private theorem p8941_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941 32768 :=
  cover inv provides shifted (by decide +kernel) b8941_15 8941 32768 (by decide +kernel)
private def b25325_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 25325 16 w1 w284) (Row314RegisteredPathCover.Tree.branch (leaf 58093 17 w1 w80) (leaf 123629 17 w1 w218)))
private theorem p25325_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25325 32768 :=
  cover inv provides shifted (by decide +kernel) b25325_15 25325 32768 (by decide +kernel)
private theorem p8941_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8941 16384 :=
  halves 8941 16384 (p8941_15 inv) (p25325_15 inv)
private theorem p749_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 749 8192 :=
  halves 749 8192 (p749_14 inv) (p8941_14 inv)
private def b4845_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4845 14 w1 w41) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13037 17 w1 w303) (leaf 78573 17 w1 w288)) (leaf 45805 16 w1 w299)) (Row314RegisteredPathCover.Tree.branch (leaf 29421 16 w1 w288) (leaf 62189 16 w1 w303))))
private theorem p4845_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4845 8192 :=
  cover inv provides shifted (by decide +kernel) b4845_13 4845 8192 (by decide +kernel)
private theorem p749_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 749 4096 :=
  halves 749 4096 (p749_13 inv) (p4845_13 inv)
private def b2797_15 : Row314RegisteredPathCover.Tree Slot := (leaf 2797 15 w1 w154)
private theorem p2797_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2797 32768 :=
  cover inv provides shifted (by decide +kernel) b2797_15 2797 32768 (by decide +kernel)
private def b19181_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19181 18 w1 w340) (leaf 150253 18 w70 w18)) (leaf 84717 17 w70 w76))
private theorem p19181_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19181 65536 :=
  cover inv provides shifted (by decide +kernel) b19181_16 19181 65536 (by decide +kernel)
private def b51949_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 51949 21 w1 w450) (Row314RegisteredPathCover.Tree.branch (leaf 1100525 22 w1 w371) (leaf 3197677 22 w1 w489))) (Row314RegisteredPathCover.Tree.branch (leaf 576237 21 w1 w371) (leaf 1624813 21 w1 w231))) (leaf 314093 19 w70 w76))
private theorem p51949_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51949 262144 :=
  cover inv provides shifted (by decide +kernel) b51949_18 51949 262144 (by decide +kernel)
private def b183021_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 183021 20 w1 w145) (Row314RegisteredPathCover.Tree.branch (leaf 707309 21 w70 w76) (Row314RegisteredPathCover.Tree.branch (leaf 1755885 22 w1 w231) (leaf 3853037 22 w1 w303)))) (leaf 445165 19 w1 w368))
private theorem p183021_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 183021 262144 :=
  cover inv provides shifted (by decide +kernel) b183021_18 183021 262144 (by decide +kernel)
private theorem p51949_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51949 131072 :=
  halves 51949 131072 (p51949_18 inv) (p183021_18 inv)
private def b117485_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 117485 18 w70 w76) (Row314RegisteredPathCover.Tree.branch (leaf 248557 19 w1 w136) (leaf 510701 19 w70 w406)))
private theorem p117485_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 117485 131072 :=
  cover inv provides shifted (by decide +kernel) b117485_17 117485 131072 (by decide +kernel)
private theorem p51949_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51949 65536 :=
  halves 51949 65536 (p51949_17 inv) (p117485_17 inv)
private theorem p19181_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19181 32768 :=
  halves 19181 32768 (p19181_16 inv) (p51949_16 inv)
private theorem p2797_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2797 16384 :=
  halves 2797 16384 (p2797_15 inv) (p19181_15 inv)
private def b10989_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10989 19 w68 w303) (Row314RegisteredPathCover.Tree.branch (leaf 273133 20 w1 w360) (leaf 797421 20 w1 w154))) (Row314RegisteredPathCover.Tree.branch (leaf 142061 19 w1 w360) (leaf 404205 19 w1 w154)))
private theorem p10989_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10989 131072 :=
  cover inv provides shifted (by decide +kernel) b10989_17 10989 131072 (by decide +kernel)
private def b76525_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 76525 18 w1 w154) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 207597 20 w1 w330) (Row314RegisteredPathCover.Tree.branch (leaf 731885 21 w70 w91) (leaf 1780461 21 w70 w189))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 469741 21 w1 w80) (leaf 1518317 21 w1 w330)) (leaf 994029 20 w70 w91))))
private theorem p76525_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 76525 131072 :=
  cover inv provides shifted (by decide +kernel) b76525_17 76525 131072 (by decide +kernel)
private theorem p10989_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10989 65536 :=
  halves 10989 65536 (p10989_17 inv) (p76525_17 inv)
private def b43757_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 43757 19 w1 w246) (Row314RegisteredPathCover.Tree.branch (leaf 305901 20 w1 w422) (leaf 830189 20 w331 w440))) (leaf 174829 18 w1 w229)) (leaf 109293 17 w1 w154))
private theorem p43757_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43757 65536 :=
  cover inv provides shifted (by decide +kernel) b43757_16 43757 65536 (by decide +kernel)
private theorem p10989_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10989 32768 :=
  halves 10989 32768 (p10989_16 inv) (p43757_16 inv)
private def b27373_16 : Row314RegisteredPathCover.Tree Slot := (leaf 27373 16 w1 w154)
private theorem p27373_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27373 65536 :=
  cover inv provides shifted (by decide +kernel) b27373_16 27373 65536 (by decide +kernel)
private def b60141_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 60141 18 w1 w180) (Row314RegisteredPathCover.Tree.branch (leaf 191213 19 w1 w174) (Row314RegisteredPathCover.Tree.branch (leaf 453357 20 w1 w177) (leaf 977645 20 w1 w303))))
private theorem p60141_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60141 131072 :=
  cover inv provides shifted (by decide +kernel) b60141_17 60141 131072 (by decide +kernel)
private def b125677_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 125677 19 w1 w180) (Row314RegisteredPathCover.Tree.branch (leaf 387821 20 w68 w91) (leaf 912109 20 w1 w442)))
private theorem p125677_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125677 262144 :=
  cover inv provides shifted (by decide +kernel) b125677_18 125677 262144 (by decide +kernel)
private def b256749_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 256749 24 w50 w195) (leaf 8645357 24 w68 w406)) (Row314RegisteredPathCover.Tree.branch (leaf 4451053 24 w1 w80) (leaf 12839661 24 w1 w180))) (Row314RegisteredPathCover.Tree.branch (leaf 2353901 23 w1 w80) (leaf 6548205 23 w1 w180))) (Row314RegisteredPathCover.Tree.branch (leaf 1305325 22 w1 w180) (leaf 3402477 22 w1 w80)))
private theorem p256749_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256749 1048576 :=
  cover inv provides shifted (by decide +kernel) b256749_20 256749 1048576 (by decide +kernel)
private def b781037_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 781037 21 w1 w80) (leaf 1829613 21 w1 w180))
private theorem p781037_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 781037 1048576 :=
  cover inv provides shifted (by decide +kernel) b781037_20 781037 1048576 (by decide +kernel)
private theorem p256749_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256749 524288 :=
  halves 256749 524288 (p256749_20 inv) (p781037_20 inv)
private def b518893_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 518893 20 w1 w180) (leaf 1043181 20 w1 w80))
private theorem p518893_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 518893 524288 :=
  cover inv provides shifted (by decide +kernel) b518893_19 518893 524288 (by decide +kernel)
private theorem p256749_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 256749 262144 :=
  halves 256749 262144 (p256749_19 inv) (p518893_19 inv)
private theorem p125677_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125677 131072 :=
  halves 125677 131072 (p125677_18 inv) (p256749_18 inv)
private theorem p60141_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 60141 65536 :=
  halves 60141 65536 (p60141_17 inv) (p125677_17 inv)
private theorem p27373_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27373 32768 :=
  halves 27373 32768 (p27373_16 inv) (p60141_16 inv)
private theorem p10989_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10989 16384 :=
  halves 10989 16384 (p10989_15 inv) (p27373_15 inv)
private theorem p2797_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2797 8192 :=
  halves 2797 8192 (p2797_14 inv) (p10989_14 inv)
private def b6893_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6893 15 w1 w180) (Row314RegisteredPathCover.Tree.branch (leaf 23277 16 w1 w173) (leaf 56045 16 w1 w41))) (leaf 15085 14 w1 w154))
private theorem p6893_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6893 8192 :=
  cover inv provides shifted (by decide +kernel) b6893_13 6893 8192 (by decide +kernel)
private theorem p2797_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2797 4096 :=
  halves 2797 4096 (p2797_13 inv) (p6893_13 inv)
private theorem p749_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 749 2048 :=
  halves 749 2048 (p749_12 inv) (p2797_12 inv)
private def b1773_14 : Row314RegisteredPathCover.Tree Slot := (leaf 1773 14 w1 w194)
private theorem p1773_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1773 16384 :=
  cover inv provides shifted (by decide +kernel) b1773_14 1773 16384 (by decide +kernel)
private def b9965_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9965 17 w1 w305) (leaf 75501 17 w1 w15)) (leaf 42733 16 w1 w82)) (Row314RegisteredPathCover.Tree.branch (leaf 26349 16 w1 w201) (Row314RegisteredPathCover.Tree.branch (leaf 59117 17 w1 w82) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 124653 19 w1 w288) (leaf 386797 19 w1 w362)) (leaf 255725 18 w1 w217)))))
private theorem p9965_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9965 16384 :=
  cover inv provides shifted (by decide +kernel) b9965_14 9965 16384 (by decide +kernel)
private theorem p1773_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1773 8192 :=
  halves 1773 8192 (p1773_14 inv) (p9965_14 inv)
private def b5869_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5869 17 w1 w292) (leaf 71405 17 w1 w183))
private theorem p5869_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5869 65536 :=
  cover inv provides shifted (by decide +kernel) b5869_16 5869 65536 (by decide +kernel)
private def b38637_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 38637 19 w1 w101) (Row314RegisteredPathCover.Tree.branch (leaf 300781 20 w1 w292) (leaf 825069 20 w1 w212))) (Row314RegisteredPathCover.Tree.branch (leaf 169709 19 w1 w183) (leaf 431853 19 w1 w292))) (Row314RegisteredPathCover.Tree.branch (leaf 104173 18 w1 w292) (leaf 235245 18 w1 w183)))
private theorem p38637_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38637 65536 :=
  cover inv provides shifted (by decide +kernel) b38637_16 38637 65536 (by decide +kernel)
private theorem p5869_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5869 32768 :=
  halves 5869 32768 (p5869_16 inv) (p38637_16 inv)
private def b22253_15 : Row314RegisteredPathCover.Tree Slot := (leaf 22253 15 w1 w194)
private theorem p22253_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 22253 32768 :=
  cover inv provides shifted (by decide +kernel) b22253_15 22253 32768 (by decide +kernel)
private theorem p5869_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5869 16384 :=
  halves 5869 16384 (p5869_15 inv) (p22253_15 inv)
private def b14061_14 : Row314RegisteredPathCover.Tree Slot := (leaf 14061 14 w1 w212)
private theorem p14061_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14061 16384 :=
  cover inv provides shifted (by decide +kernel) b14061_14 14061 16384 (by decide +kernel)
private theorem p5869_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5869 8192 :=
  halves 5869 8192 (p5869_14 inv) (p14061_14 inv)
private theorem p1773_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1773 4096 :=
  halves 1773 4096 (p1773_13 inv) (p5869_13 inv)
private def b3821_17 : Row314RegisteredPathCover.Tree Slot := (leaf 3821 17 w1 w172)
private theorem p3821_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3821 131072 :=
  cover inv provides shifted (by decide +kernel) b3821_17 3821 131072 (by decide +kernel)
private def b69357_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 69357 22 w1 w300) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2166509 24 w237 w195) (leaf 10555117 24 w1 w339)) (Row314RegisteredPathCover.Tree.branch (leaf 6360813 24 w1 w523) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14749421 26 w374 w173) (leaf 48303853 26 w237 w316)) (leaf 31526637 25 w237 w537))))) (leaf 1117933 21 w1 w461))
private theorem p69357_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 69357 1048576 :=
  cover inv provides shifted (by decide +kernel) b69357_20 69357 1048576 (by decide +kernel)
private def b593645_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 593645 24 w1 w248) (leaf 8982253 24 w1 w290)) (Row314RegisteredPathCover.Tree.branch (leaf 4787949 24 w133 w91) (leaf 13176557 24 w366 w473))) (Row314RegisteredPathCover.Tree.branch (leaf 2690797 23 w1 w290) (leaf 6885101 23 w1 w248))) (leaf 1642221 21 w1 w300))
private theorem p593645_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 593645 1048576 :=
  cover inv provides shifted (by decide +kernel) b593645_20 593645 1048576 (by decide +kernel)
private theorem p69357_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 69357 524288 :=
  halves 69357 524288 (p69357_20 inv) (p593645_20 inv)
private def b331501_19 : Row314RegisteredPathCover.Tree Slot := (leaf 331501 19 w237 w189)
private theorem p331501_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 331501 524288 :=
  cover inv provides shifted (by decide +kernel) b331501_19 331501 524288 (by decide +kernel)
private theorem p69357_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 69357 262144 :=
  halves 69357 262144 (p69357_19 inv) (p331501_19 inv)
private def b200429_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 200429 22 w1 w475) (leaf 2297581 22 w78 w7)) (Row314RegisteredPathCover.Tree.branch (leaf 1249005 22 w78 w290) (Row314RegisteredPathCover.Tree.branch (leaf 3346157 23 w78 w7) (leaf 7540461 23 w1 w130))))
private theorem p200429_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 200429 1048576 :=
  cover inv provides shifted (by decide +kernel) b200429_20 200429 1048576 (by decide +kernel)
private def b724717_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 724717 22 w46 w195) (leaf 2821869 22 w104 w195)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1773293 23 w104 w195) (leaf 5967597 23 w1 w300)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3870445 24 w46 w195) (leaf 12259053 24 w1 w300)) (leaf 8064749 23 w1 w257))))
private theorem p724717_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 724717 1048576 :=
  cover inv provides shifted (by decide +kernel) b724717_20 724717 1048576 (by decide +kernel)
private theorem p200429_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 200429 524288 :=
  halves 200429 524288 (p200429_20 inv) (p724717_20 inv)
private def b462573_22 : Row314RegisteredPathCover.Tree Slot := (leaf 462573 22 w455 w173)
private theorem p462573_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 462573 4194304 :=
  cover inv provides shifted (by decide +kernel) b462573_22 462573 4194304 (by decide +kernel)
private def b2559725_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2559725 27 w46 w194) (Row314RegisteredPathCover.Tree.branch (leaf 69668589 28 w46 w362) (leaf 203886317 28 w46 w557))) (leaf 36114157 26 w46 w7))
private theorem p2559725_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2559725 33554432 :=
  cover inv provides shifted (by decide +kernel) b2559725_25 2559725 33554432 (by decide +kernel)
private def b19336941_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 19336941 29 w46 w330) (leaf 287772397 29 w104 w535)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 153554669 30 w46 w330) (leaf 690425581 30 w46 w535)) (leaf 421990125 29 w46 w562))) (leaf 86445805 27 w46 w7))
private theorem p19336941_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19336941 67108864 :=
  cover inv provides shifted (by decide +kernel) b19336941_26 19336941 67108864 (by decide +kernel)
private def b52891373_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 52891373 27 w46 w329) (Row314RegisteredPathCover.Tree.branch (leaf 120000237 28 w46 w7) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 254217965 30 w54 w227) (leaf 791088877 30 w46 w194)) (leaf 522653421 29 w72 w195))))
private theorem p52891373_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52891373 67108864 :=
  cover inv provides shifted (by decide +kernel) b52891373_26 52891373 67108864 (by decide +kernel)
private theorem p19336941_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19336941 33554432 :=
  halves 19336941 33554432 (p19336941_26 inv) (p52891373_26 inv)
private theorem p2559725_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2559725 16777216 :=
  halves 2559725 16777216 (p2559725_25 inv) (p19336941_25 inv)
private def b10948333_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10948333 26 w46 w537) (leaf 44502765 26 w46 w136)) (leaf 27725549 25 w46 w7))
private theorem p10948333_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10948333 16777216 :=
  cover inv provides shifted (by decide +kernel) b10948333_24 10948333 16777216 (by decide +kernel)
private theorem p2559725_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2559725 8388608 :=
  halves 2559725 8388608 (p2559725_24 inv) (p10948333_24 inv)
private def b6754029_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6754029 26 w46 w379) (leaf 40308461 26 w104 w274)) (leaf 23531245 25 w68 w535))
private theorem p6754029_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6754029 16777216 :=
  cover inv provides shifted (by decide +kernel) b6754029_24 6754029 16777216 (by decide +kernel)
private def b15142637_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15142637 28 w46 w7) (Row314RegisteredPathCover.Tree.branch (leaf 149360365 29 w46 w330) (leaf 417795821 29 w518 w473)))
private theorem p15142637_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15142637 134217728 :=
  cover inv provides shifted (by decide +kernel) b15142637_27 15142637 134217728 (by decide +kernel)
private def b82251501_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 82251501 29 w46 w7) (Row314RegisteredPathCover.Tree.branch (leaf 350686957 30 w46 w565) (Row314RegisteredPathCover.Tree.branch (leaf 887557869 31 w518 w537) (leaf 1961299693 31 w1 w567)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 216469229 30 w1 w461) (leaf 753340141 30 w46 w461)) (leaf 484904685 29 w104 w480)))
private theorem p82251501_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82251501 134217728 :=
  cover inv provides shifted (by decide +kernel) b82251501_27 82251501 134217728 (by decide +kernel)
private theorem p15142637_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15142637 67108864 :=
  halves 15142637 67108864 (p15142637_27 inv) (p82251501_27 inv)
private def b48697069_26 : Row314RegisteredPathCover.Tree Slot := (leaf 48697069 26 w68 w535)
private theorem p48697069_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48697069 67108864 :=
  cover inv provides shifted (by decide +kernel) b48697069_26 48697069 67108864 (by decide +kernel)
private theorem p15142637_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15142637 33554432 :=
  halves 15142637 33554432 (p15142637_26 inv) (p48697069_26 inv)
private def b31919853_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31919853 29 w46 w551) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 300355309 31 w1 w560) (leaf 1374097133 31 w1 w248)) (Row314RegisteredPathCover.Tree.branch (leaf 837226221 31 w46 w302) (Row314RegisteredPathCover.Tree.branch (leaf 1910968045 32 w1 w248) (leaf 4058451693 32 w1 w560))))) (leaf 166137581 28 w1 w7))
private theorem p31919853_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31919853 134217728 :=
  cover inv provides shifted (by decide +kernel) b31919853_27 31919853 134217728 (by decide +kernel)
private def b99028717_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 99028717 29 w1 w7) (leaf 367464173 29 w370 w473)) (leaf 233246445 28 w1 w511))
private theorem p99028717_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99028717 134217728 :=
  cover inv provides shifted (by decide +kernel) b99028717_27 99028717 134217728 (by decide +kernel)
private theorem p31919853_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31919853 67108864 :=
  halves 31919853 67108864 (p31919853_27 inv) (p99028717_27 inv)
private def b65474285_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 65474285 27 w68 w535) (Row314RegisteredPathCover.Tree.branch (leaf 132583149 28 w104 w397) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 266800877 30 w46 w526) (Row314RegisteredPathCover.Tree.branch (leaf 803671789 31 w518 w554) (leaf 1877413613 31 w46 w339))) (leaf 535236333 29 w46 w256))))
private theorem p65474285_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 65474285 67108864 :=
  cover inv provides shifted (by decide +kernel) b65474285_26 65474285 67108864 (by decide +kernel)
private theorem p31919853_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31919853 33554432 :=
  halves 31919853 33554432 (p31919853_26 inv) (p65474285_26 inv)
private theorem p15142637_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15142637 16777216 :=
  halves 15142637 16777216 (p15142637_25 inv) (p31919853_25 inv)
private theorem p6754029_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6754029 8388608 :=
  halves 6754029 8388608 (p6754029_24 inv) (p15142637_24 inv)
private theorem p2559725_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2559725 4194304 :=
  halves 2559725 4194304 (p2559725_23 inv) (p6754029_23 inv)
private theorem p462573_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 462573 2097152 :=
  halves 462573 2097152 (p462573_22 inv) (p2559725_22 inv)
private def b1511149_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1511149 25 w1 w475) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18288365 27 w46 w537) (leaf 85397229 27 w1 w547)) (leaf 51842797 26 w46 w290))) (Row314RegisteredPathCover.Tree.branch (leaf 9899757 25 w104 w195) (Row314RegisteredPathCover.Tree.branch (leaf 26676973 26 w104 w537) (Row314RegisteredPathCover.Tree.branch (leaf 60231405 27 w46 w500) (leaf 127340269 27 w366 w473)))))
private theorem p1511149_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1511149 8388608 :=
  cover inv provides shifted (by decide +kernel) b1511149_23 1511149 8388608 (by decide +kernel)
private def b5705453_23 : Row314RegisteredPathCover.Tree Slot := (leaf 5705453 23 w46 w507)
private theorem p5705453_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5705453 8388608 :=
  cover inv provides shifted (by decide +kernel) b5705453_23 5705453 8388608 (by decide +kernel)
private theorem p1511149_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1511149 4194304 :=
  halves 1511149 4194304 (p1511149_23 inv) (p5705453_23 inv)
private def b3608301_22 : Row314RegisteredPathCover.Tree Slot := (leaf 3608301 22 w455 w186)
private theorem p3608301_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3608301 4194304 :=
  cover inv provides shifted (by decide +kernel) b3608301_22 3608301 4194304 (by decide +kernel)
private theorem p1511149_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1511149 2097152 :=
  halves 1511149 2097152 (p1511149_22 inv) (p3608301_22 inv)
private theorem p462573_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 462573 1048576 :=
  halves 462573 1048576 (p462573_21 inv) (p1511149_21 inv)
private def b986861_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 986861 24 w455 w91) (leaf 9375469 24 w133 w91)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5181165 25 w46 w18) (leaf 21958381 25 w46 w393)) (leaf 13569773 24 w50 w76))) (Row314RegisteredPathCover.Tree.branch (leaf 3084013 23 w133 w91) (leaf 7278317 23 w455 w91))) (leaf 2035437 21 w455 w274))
private theorem p986861_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 986861 1048576 :=
  cover inv provides shifted (by decide +kernel) b986861_20 986861 1048576 (by decide +kernel)
private theorem p462573_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 462573 524288 :=
  halves 462573 524288 (p462573_20 inv) (p986861_20 inv)
private theorem p200429_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 200429 262144 :=
  halves 200429 262144 (p200429_19 inv) (p462573_19 inv)
private theorem p69357_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 69357 131072 :=
  halves 69357 131072 (p69357_18 inv) (p200429_18 inv)
private theorem p3821_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3821 65536 :=
  halves 3821 65536 (p3821_17 inv) (p69357_17 inv)
private def b36589_19 : Row314RegisteredPathCover.Tree Slot := (leaf 36589 19 w78 w195)
private theorem p36589_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36589 524288 :=
  cover inv provides shifted (by decide +kernel) b36589_19 36589 524288 (by decide +kernel)
private def b298733_20 : Row314RegisteredPathCover.Tree Slot := (leaf 298733 20 w78 w303)
private theorem p298733_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 298733 1048576 :=
  cover inv provides shifted (by decide +kernel) b298733_20 298733 1048576 (by decide +kernel)
private def b823021_21 : Row314RegisteredPathCover.Tree Slot := (leaf 823021 21 w1 w172)
private theorem p823021_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 823021 2097152 :=
  cover inv provides shifted (by decide +kernel) b823021_21 823021 2097152 (by decide +kernel)
private def b1871597_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1871597 23 w46 w308) (Row314RegisteredPathCover.Tree.branch (leaf 6065901 24 w46 w134) (leaf 14454509 24 w46 w202))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3968749 24 w133 w195) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12357357 26 w46 w80) (leaf 45911789 26 w382 w173)) (leaf 29134573 25 w1 w80))) (leaf 8163053 23 w304 w76)))
private theorem p1871597_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1871597 2097152 :=
  cover inv provides shifted (by decide +kernel) b1871597_21 1871597 2097152 (by decide +kernel)
private theorem p823021_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 823021 1048576 :=
  halves 823021 1048576 (p823021_21 inv) (p1871597_21 inv)
private theorem p298733_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 298733 524288 :=
  halves 298733 524288 (p298733_20 inv) (p823021_20 inv)
private theorem p36589_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36589 262144 :=
  halves 36589 262144 (p36589_19 inv) (p298733_19 inv)
private def b167661_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 167661 19 w1 w172) (leaf 429805 19 w331 w195))
private theorem p167661_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 167661 262144 :=
  cover inv provides shifted (by decide +kernel) b167661_18 167661 262144 (by decide +kernel)
private theorem p36589_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36589 131072 :=
  halves 36589 131072 (p36589_18 inv) (p167661_18 inv)
private def b102125_18 : Row314RegisteredPathCover.Tree Slot := (leaf 102125 18 w1 w172)
private theorem p102125_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102125 262144 :=
  cover inv provides shifted (by decide +kernel) b102125_18 102125 262144 (by decide +kernel)
private def b233197_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 233197 24 w46 w515) (Row314RegisteredPathCover.Tree.branch (leaf 8621805 25 w46 w421) (leaf 25399021 25 w72 w274))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4427501 25 w304 w195) (leaf 21204717 25 w46 w398)) (leaf 12816109 24 w46 w290)))
private theorem p233197_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233197 4194304 :=
  cover inv provides shifted (by decide +kernel) b233197_22 233197 4194304 (by decide +kernel)
private def b2330349_23 : Row314RegisteredPathCover.Tree Slot := (leaf 2330349 23 w46 w290)
private theorem p2330349_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2330349 8388608 :=
  cover inv provides shifted (by decide +kernel) b2330349_23 2330349 8388608 (by decide +kernel)
private def b6524653_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 6524653 24 w104 w473) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14913261 26 w46 w80) (leaf 48467693 26 w46 w473)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31690477 27 w382 w537) (Row314RegisteredPathCover.Tree.branch (leaf 98799341 28 w46 w473) (leaf 233017069 28 w46 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 65244909 27 w46 w80) (leaf 132353773 27 w46 w473)))))
private theorem p6524653_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6524653 8388608 :=
  cover inv provides shifted (by decide +kernel) b6524653_23 6524653 8388608 (by decide +kernel)
private theorem p2330349_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2330349 4194304 :=
  halves 2330349 4194304 (p2330349_23 inv) (p6524653_23 inv)
private theorem p233197_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233197 2097152 :=
  halves 233197 2097152 (p233197_22 inv) (p2330349_22 inv)
private def b1281773_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1281773 21 w331 w195)
private theorem p1281773_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1281773 2097152 :=
  cover inv provides shifted (by decide +kernel) b1281773_21 1281773 2097152 (by decide +kernel)
private theorem p233197_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233197 1048576 :=
  halves 233197 1048576 (p233197_21 inv) (p1281773_21 inv)
private def b757485_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 757485 22 w331 w195) (leaf 2854637 22 w78 w186)) (Row314RegisteredPathCover.Tree.branch (leaf 1806061 22 w72 w274) (leaf 3903213 22 w46 w7)))
private theorem p757485_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 757485 1048576 :=
  cover inv provides shifted (by decide +kernel) b757485_20 757485 1048576 (by decide +kernel)
private theorem p233197_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233197 524288 :=
  halves 233197 524288 (p233197_20 inv) (p757485_20 inv)
private def b495341_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 495341 21 w455 w173) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1543917 24 w237 w189) (leaf 9932525 24 w46 w194)) (leaf 5738221 23 w46 w398)) (Row314RegisteredPathCover.Tree.branch (leaf 3641069 23 w78 w91) (Row314RegisteredPathCover.Tree.branch (leaf 7835373 24 w133 w186) (leaf 16223981 24 w46 w526)))))
private theorem p495341_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495341 1048576 :=
  cover inv provides shifted (by decide +kernel) b495341_20 495341 1048576 (by decide +kernel)
private def b1019629_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1019629 22 w455 w227) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3116781 24 w1 w212) (leaf 11505389 24 w1 w235)) (leaf 7311085 23 w455 w173))) (Row314RegisteredPathCover.Tree.branch (leaf 2068205 22 w1 w485) (leaf 4165357 22 w1 w212)))
private theorem p1019629_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1019629 1048576 :=
  cover inv provides shifted (by decide +kernel) b1019629_20 1019629 1048576 (by decide +kernel)
private theorem p495341_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495341 524288 :=
  halves 495341 524288 (p495341_20 inv) (p1019629_20 inv)
private theorem p233197_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 233197 262144 :=
  halves 233197 262144 (p233197_19 inv) (p495341_19 inv)
private theorem p102125_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 102125 131072 :=
  halves 102125 131072 (p102125_18 inv) (p233197_18 inv)
private theorem p36589_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36589 65536 :=
  halves 36589 65536 (p36589_17 inv) (p102125_17 inv)
private theorem p3821_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3821 32768 :=
  halves 3821 32768 (p3821_16 inv) (p36589_16 inv)
private def b20205_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 20205 26 w1 w248) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 33574637 28 w1 w229) (leaf 167792365 28 w78 w372)) (leaf 100683501 27 w477 w378)))
private theorem p20205_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 33554432 :=
  cover inv provides shifted (by decide +kernel) b20205_25 20205 33554432 (by decide +kernel)
private def b16797421_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16797421 28 w1 w194) (Row314RegisteredPathCover.Tree.branch (leaf 151015149 29 w1 w559) (Row314RegisteredPathCover.Tree.branch (leaf 419450605 30 w1 w292) (leaf 956321517 30 w141 w274)))) (leaf 83906285 27 w72 w80)) (Row314RegisteredPathCover.Tree.branch (leaf 50351853 27 w331 w76) (leaf 117460717 27 w1 w194)))
private theorem p16797421_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16797421 33554432 :=
  cover inv provides shifted (by decide +kernel) b16797421_25 16797421 33554432 (by decide +kernel)
private theorem p20205_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 16777216 :=
  halves 20205 16777216 (p20205_25 inv) (p16797421_25 inv)
private def b8408813_24 : Row314RegisteredPathCover.Tree Slot := (leaf 8408813 24 w72 w473)
private theorem p8408813_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8408813 16777216 :=
  cover inv provides shifted (by decide +kernel) b8408813_24 8408813 16777216 (by decide +kernel)
private theorem p20205_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 8388608 :=
  halves 20205 8388608 (p20205_24 inv) (p8408813_24 inv)
private def b4214509_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4214509 25 w1 w530) (leaf 20991725 25 w72 w473)) (Row314RegisteredPathCover.Tree.branch (leaf 12603117 25 w72 w227) (leaf 29380333 25 w477 w378)))
private theorem p4214509_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4214509 8388608 :=
  cover inv provides shifted (by decide +kernel) b4214509_23 4214509 8388608 (by decide +kernel)
private theorem p20205_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 4194304 :=
  halves 20205 4194304 (p20205_23 inv) (p4214509_23 inv)
private def b2117357_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2117357 22 w1 w364)
private theorem p2117357_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2117357 4194304 :=
  cover inv provides shifted (by decide +kernel) b2117357_22 2117357 4194304 (by decide +kernel)
private theorem p20205_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 2097152 :=
  halves 20205 2097152 (p20205_22 inv) (p2117357_22 inv)
private def b1068781_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1068781 22 w72 w274) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3165933 26 w1 w538) (leaf 36720365 26 w1 w403)) (leaf 19943149 25 w1 w59)) (leaf 11554541 24 w1 w360)) (leaf 7360237 23 w1 w511)))
private theorem p1068781_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1068781 2097152 :=
  cover inv provides shifted (by decide +kernel) b1068781_21 1068781 2097152 (by decide +kernel)
private theorem p20205_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 1048576 :=
  halves 20205 1048576 (p20205_21 inv) (p1068781_21 inv)
private def b544493_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 544493 22 w477 w378) (Row314RegisteredPathCover.Tree.branch (leaf 2641645 23 w46 w504) (leaf 6835949 23 w78 w186)))
private theorem p544493_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 544493 2097152 :=
  cover inv provides shifted (by decide +kernel) b544493_21 544493 2097152 (by decide +kernel)
private def b1593069_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1593069 24 w68 w473) (Row314RegisteredPathCover.Tree.branch (leaf 9981677 25 w477 w378) (leaf 26758893 25 w78 w186))) (Row314RegisteredPathCover.Tree.branch (leaf 5787373 24 w1 w194) (leaf 14175981 24 w1 w308))) (leaf 3690221 22 w78 w76))
private theorem p1593069_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1593069 2097152 :=
  cover inv provides shifted (by decide +kernel) b1593069_21 1593069 2097152 (by decide +kernel)
private theorem p544493_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 544493 1048576 :=
  halves 544493 1048576 (p544493_21 inv) (p1593069_21 inv)
private theorem p20205_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 524288 :=
  halves 20205 524288 (p20205_20 inv) (p544493_20 inv)
private def b282349_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 282349 22 w1 w59) (Row314RegisteredPathCover.Tree.branch (leaf 2379501 23 w1 w134) (leaf 6573805 23 w1 w403))) (leaf 1330925 21 w1 w360))
private theorem p282349_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 282349 1048576 :=
  cover inv provides shifted (by decide +kernel) b282349_20 282349 1048576 (by decide +kernel)
private def b806637_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 806637 22 w1 w136) (leaf 2903789 22 w1 w360)) (Row314RegisteredPathCover.Tree.branch (leaf 1855213 22 w46 w398) (Row314RegisteredPathCover.Tree.branch (leaf 3952365 23 w1 w136) (leaf 8146669 23 w1 w360))))
private theorem p806637_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 806637 1048576 :=
  cover inv provides shifted (by decide +kernel) b806637_20 806637 1048576 (by decide +kernel)
private theorem p282349_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 282349 524288 :=
  halves 282349 524288 (p282349_20 inv) (p806637_20 inv)
private theorem p20205_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 262144 :=
  halves 20205 262144 (p20205_19 inv) (p282349_19 inv)
private def b151277_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 151277 24 w46 w186) (leaf 8539885 24 w141 w186)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4345581 25 w1 w257) (leaf 21122797 25 w141 w406)) (leaf 12734189 24 w1 w461)))
private theorem p151277_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 151277 4194304 :=
  cover inv provides shifted (by decide +kernel) b151277_22 151277 4194304 (by decide +kernel)
private def b2248429_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2248429 27 w141 w507) (leaf 69357293 27 w46 w507)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 35802861 28 w46 w507) (leaf 170020589 28 w141 w507)) (Row314RegisteredPathCover.Tree.branch (leaf 102911725 28 w331 w76) (Row314RegisteredPathCover.Tree.branch (leaf 237129453 29 w70 w134) (Row314RegisteredPathCover.Tree.branch (leaf 505564909 30 w141 w507) (leaf 1042435821 30 w141 w76))))))
private theorem p2248429_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2248429 33554432 :=
  cover inv provides shifted (by decide +kernel) b2248429_25 2248429 33554432 (by decide +kernel)
private def b19025645_25 : Row314RegisteredPathCover.Tree Slot := (leaf 19025645 25 w260 w362)
private theorem p19025645_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19025645 33554432 :=
  cover inv provides shifted (by decide +kernel) b19025645_25 19025645 33554432 (by decide +kernel)
private theorem p2248429_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2248429 16777216 :=
  halves 2248429 16777216 (p2248429_25 inv) (p19025645_25 inv)
private def b10637037_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10637037 27 w237 w378) (leaf 77745901 27 w68 w378)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 44191469 28 w237 w378) (leaf 178409197 28 w68 w378)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 111300333 29 w46 w537) (leaf 379735789 29 w1 w461)) (leaf 245518061 28 w46 w290))))
private theorem p10637037_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10637037 33554432 :=
  cover inv provides shifted (by decide +kernel) b10637037_25 10637037 33554432 (by decide +kernel)
private def b27414253_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 27414253 28 w1 w549) (leaf 161631981 28 w78 w76)) (leaf 94523117 27 w1 w461)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 60968685 28 w141 w307) (leaf 195186413 28 w1 w461)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 128077549 29 w46 w360) (leaf 396513005 29 w46 w537)) (leaf 262295277 28 w46 w329))))
private theorem p27414253_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27414253 33554432 :=
  cover inv provides shifted (by decide +kernel) b27414253_25 27414253 33554432 (by decide +kernel)
private theorem p10637037_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10637037 16777216 :=
  halves 10637037 16777216 (p10637037_25 inv) (p27414253_25 inv)
private theorem p2248429_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2248429 8388608 :=
  halves 2248429 8388608 (p2248429_24 inv) (p10637037_24 inv)
private def b6442733_23 : Row314RegisteredPathCover.Tree Slot := (leaf 6442733 23 w46 w186)
private theorem p6442733_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6442733 8388608 :=
  cover inv provides shifted (by decide +kernel) b6442733_23 6442733 8388608 (by decide +kernel)
private theorem p2248429_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2248429 4194304 :=
  halves 2248429 4194304 (p2248429_23 inv) (p6442733_23 inv)
private theorem p151277_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 151277 2097152 :=
  halves 151277 2097152 (p151277_22 inv) (p2248429_22 inv)
private def b1199853_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1199853 25 w46 w186) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17977069 27 w141 w76) (Row314RegisteredPathCover.Tree.branch (leaf 85085933 28 w518 w189) (Row314RegisteredPathCover.Tree.branch (leaf 219303661 29 w1 w257) (leaf 487739117 29 w1 w511)))) (Row314RegisteredPathCover.Tree.branch (leaf 51531501 27 w46 w500) (leaf 118640365 27 w1 w511))))
private theorem p1199853_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1199853 16777216 :=
  cover inv provides shifted (by decide +kernel) b1199853_24 1199853 16777216 (by decide +kernel)
private def b9588461_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9588461 28 w1 w547) (leaf 143806189 28 w141 w480)) (leaf 76697325 27 w46 w186)) (leaf 43142893 26 w366 w189)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26365677 27 w366 w189) (Row314RegisteredPathCover.Tree.branch (leaf 93474541 28 w141 w76) (leaf 227692269 28 w141 w189))) (leaf 59920109 26 w141 w480)))
private theorem p9588461_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9588461 16777216 :=
  cover inv provides shifted (by decide +kernel) b9588461_24 9588461 16777216 (by decide +kernel)
private theorem p1199853_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1199853 8388608 :=
  halves 1199853 8388608 (p1199853_24 inv) (p9588461_24 inv)
private def b5394157_23 : Row314RegisteredPathCover.Tree Slot := (leaf 5394157 23 w331 w76)
private theorem p5394157_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5394157 8388608 :=
  cover inv provides shifted (by decide +kernel) b5394157_23 5394157 8388608 (by decide +kernel)
private theorem p1199853_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1199853 4194304 :=
  halves 1199853 4194304 (p1199853_23 inv) (p5394157_23 inv)
private def b3297005_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3297005 26 w1 w346) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 36851437 28 w46 w485) (Row314RegisteredPathCover.Tree.branch (leaf 171069165 29 w1 w560) (leaf 439504621 29 w141 w195))) (leaf 103960301 27 w68 w378))) (Row314RegisteredPathCover.Tree.branch (leaf 20074221 26 w141 w195) (Row314RegisteredPathCover.Tree.branch (leaf 53628653 27 w46 w473) (leaf 120737517 27 w133 w525))))
private theorem p3297005_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3297005 16777216 :=
  cover inv provides shifted (by decide +kernel) b3297005_24 3297005 16777216 (by decide +kernel)
private def b11685613_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 11685613 25 w141 w195) (leaf 28462829 25 w46 w473))
private theorem p11685613_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11685613 16777216 :=
  cover inv provides shifted (by decide +kernel) b11685613_24 11685613 16777216 (by decide +kernel)
private theorem p3297005_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3297005 8388608 :=
  halves 3297005 8388608 (p3297005_24 inv) (p11685613_24 inv)
private def b7491309_23 : Row314RegisteredPathCover.Tree Slot := (leaf 7491309 23 w1 w512)
private theorem p7491309_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7491309 8388608 :=
  cover inv provides shifted (by decide +kernel) b7491309_23 7491309 8388608 (by decide +kernel)
private theorem p3297005_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3297005 4194304 :=
  halves 3297005 4194304 (p3297005_23 inv) (p7491309_23 inv)
private theorem p1199853_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1199853 2097152 :=
  halves 1199853 2097152 (p1199853_22 inv) (p3297005_22 inv)
private theorem p151277_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 151277 1048576 :=
  halves 151277 1048576 (p151277_21 inv) (p1199853_21 inv)
private def b675565_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 675565 22 w1 w257) (Row314RegisteredPathCover.Tree.branch (leaf 2772717 23 w46 w290) (Row314RegisteredPathCover.Tree.branch (leaf 6967021 24 w1 w360) (Row314RegisteredPathCover.Tree.branch (leaf 15355629 25 w477 w378) (leaf 32132845 25 w1 w194)))))
private theorem p675565_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 675565 2097152 :=
  cover inv provides shifted (by decide +kernel) b675565_21 675565 2097152 (by decide +kernel)
private def b1724141_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1724141 22 w1 w461) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3821293 24 w1 w447) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12209901 27 w46 w515) (leaf 79318765 27 w141 w307)) (Row314RegisteredPathCover.Tree.branch (leaf 45764333 27 w50 w76) (leaf 112873197 27 w1 w248))) (leaf 28987117 25 w1 w398))) (leaf 8015597 23 w1 w257)))
private theorem p1724141_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1724141 2097152 :=
  cover inv provides shifted (by decide +kernel) b1724141_21 1724141 2097152 (by decide +kernel)
private theorem p675565_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 675565 1048576 :=
  halves 675565 1048576 (p675565_21 inv) (p1724141_21 inv)
private theorem p151277_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 151277 524288 :=
  halves 151277 524288 (p151277_20 inv) (p675565_20 inv)
private def b413421_20 : Row314RegisteredPathCover.Tree Slot := (leaf 413421 20 w46 w307)
private theorem p413421_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 413421 1048576 :=
  cover inv provides shifted (by decide +kernel) b413421_20 413421 1048576 (by decide +kernel)
private def b937709_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 937709 23 w1 w248) (Row314RegisteredPathCover.Tree.branch (leaf 5132013 24 w1 w194) (leaf 13520621 24 w1 w186)))
private theorem p937709_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 937709 4194304 :=
  cover inv provides shifted (by decide +kernel) b937709_22 937709 4194304 (by decide +kernel)
private def b3034861_23 : Row314RegisteredPathCover.Tree Slot := (leaf 3034861 23 w72 w76)
private theorem p3034861_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3034861 8388608 :=
  cover inv provides shifted (by decide +kernel) b3034861_23 3034861 8388608 (by decide +kernel)
private def b7229165_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7229165 26 w1 w248) (leaf 40783597 26 w1 w80)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24006381 28 w1 w248) (leaf 158224109 28 w1 w80)) (Row314RegisteredPathCover.Tree.branch (leaf 91115245 28 w1 w550) (leaf 225332973 28 w46 w91))) (leaf 57560813 26 w331 w195)))
private theorem p7229165_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7229165 16777216 :=
  cover inv provides shifted (by decide +kernel) b7229165_24 7229165 16777216 (by decide +kernel)
private def b15617773_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15617773 25 w1 w80) (leaf 32394989 25 w1 w248))
private theorem p15617773_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15617773 16777216 :=
  cover inv provides shifted (by decide +kernel) b15617773_24 15617773 16777216 (by decide +kernel)
private theorem p7229165_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7229165 8388608 :=
  halves 7229165 8388608 (p7229165_24 inv) (p15617773_24 inv)
private theorem p3034861_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3034861 4194304 :=
  halves 3034861 4194304 (p3034861_23 inv) (p7229165_23 inv)
private theorem p937709_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 937709 2097152 :=
  halves 937709 2097152 (p937709_22 inv) (p3034861_22 inv)
private def b1986285_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1986285 21 w46 w186)
private theorem p1986285_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1986285 2097152 :=
  cover inv provides shifted (by decide +kernel) b1986285_21 1986285 2097152 (by decide +kernel)
private theorem p937709_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 937709 1048576 :=
  halves 937709 1048576 (p937709_21 inv) (p1986285_21 inv)
private theorem p413421_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 413421 524288 :=
  halves 413421 524288 (p413421_20 inv) (p937709_20 inv)
private theorem p151277_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 151277 262144 :=
  halves 151277 262144 (p151277_19 inv) (p413421_19 inv)
private theorem p20205_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 131072 :=
  halves 20205 131072 (p20205_18 inv) (p151277_18 inv)
private def b85741_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 85741 21 w1 w18) (leaf 1134317 21 w1 w194)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 610029 22 w1 w80) (leaf 2707181 22 w1 w194)) (leaf 1658605 21 w1 w357))) (Row314RegisteredPathCover.Tree.branch (leaf 347885 20 w1 w18) (leaf 872173 20 w1 w194)))
private theorem p85741_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 85741 262144 :=
  cover inv provides shifted (by decide +kernel) b85741_18 85741 262144 (by decide +kernel)
private def b216813_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 216813 21 w46 w173) (leaf 1265389 21 w46 w18)) (leaf 741101 20 w104 w173)) (Row314RegisteredPathCover.Tree.branch (leaf 478957 20 w46 w18) (leaf 1003245 20 w1 w447)))
private theorem p216813_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 216813 262144 :=
  cover inv provides shifted (by decide +kernel) b216813_18 216813 262144 (by decide +kernel)
private theorem p85741_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 85741 131072 :=
  halves 85741 131072 (p85741_18 inv) (p216813_18 inv)
private theorem p20205_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 65536 :=
  halves 20205 65536 (p20205_17 inv) (p85741_17 inv)
private def b52973_16 : Row314RegisteredPathCover.Tree Slot := (leaf 52973 16 w1 w172)
private theorem p52973_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 52973 65536 :=
  cover inv provides shifted (by decide +kernel) b52973_16 52973 65536 (by decide +kernel)
private theorem p20205_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20205 32768 :=
  halves 20205 32768 (p20205_16 inv) (p52973_16 inv)
private theorem p3821_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3821 16384 :=
  halves 3821 16384 (p3821_15 inv) (p20205_15 inv)
private def b12013_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 12013 17 w46 w308) (Row314RegisteredPathCover.Tree.branch (leaf 77549 18 w46 w194) (leaf 208621 18 w46 w134)))
private theorem p12013_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12013 65536 :=
  cover inv provides shifted (by decide +kernel) b12013_16 12013 65536 (by decide +kernel)
private def b44781_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 44781 17 w1 w212) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 110317 19 w1 w194) (Row314RegisteredPathCover.Tree.branch (leaf 372461 20 w1 w427) (Row314RegisteredPathCover.Tree.branch (leaf 896749 21 w1 w338) (leaf 1945325 21 w1 w303)))) (leaf 241389 18 w46 w308)))
private theorem p44781_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 44781 65536 :=
  cover inv provides shifted (by decide +kernel) b44781_16 44781 65536 (by decide +kernel)
private theorem p12013_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12013 32768 :=
  halves 12013 32768 (p12013_16 inv) (p44781_16 inv)
private def b28397_15 : Row314RegisteredPathCover.Tree Slot := (leaf 28397 15 w1 w71)
private theorem p28397_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28397 32768 :=
  cover inv provides shifted (by decide +kernel) b28397_15 28397 32768 (by decide +kernel)
private theorem p12013_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12013 16384 :=
  halves 12013 16384 (p12013_15 inv) (p28397_15 inv)
private theorem p3821_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3821 8192 :=
  halves 3821 8192 (p3821_14 inv) (p12013_14 inv)
private def b7917_14 : Row314RegisteredPathCover.Tree Slot := (leaf 7917 14 w1 w71)
private theorem p7917_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7917 16384 :=
  cover inv provides shifted (by decide +kernel) b7917_14 7917 16384 (by decide +kernel)
private def b16109_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 16109 17 w46 w76) (leaf 81645 17 w1 w154))
private theorem p16109_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16109 65536 :=
  cover inv provides shifted (by decide +kernel) b16109_16 16109 65536 (by decide +kernel)
private def b48877_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 48877 19 w46 w76) (Row314RegisteredPathCover.Tree.branch (leaf 311021 20 w46 w186) (Row314RegisteredPathCover.Tree.branch (leaf 835309 21 w1 w172) (leaf 1883885 21 w1 w154)))) (Row314RegisteredPathCover.Tree.branch (leaf 179949 19 w1 w172) (leaf 442093 19 w1 w154)))
private theorem p48877_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48877 131072 :=
  cover inv provides shifted (by decide +kernel) b48877_17 48877 131072 (by decide +kernel)
private def b114413_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 114413 21 w1 w246) (leaf 1162989 21 w1 w348)) (leaf 638701 20 w1 w436)) (Row314RegisteredPathCover.Tree.branch (leaf 376557 20 w1 w246) (leaf 900845 20 w1 w202))) (leaf 245485 18 w1 w154))
private theorem p114413_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 114413 131072 :=
  cover inv provides shifted (by decide +kernel) b114413_17 114413 131072 (by decide +kernel)
private theorem p48877_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48877 65536 :=
  halves 48877 65536 (p48877_17 inv) (p114413_17 inv)
private theorem p16109_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16109 32768 :=
  halves 16109 32768 (p16109_16 inv) (p48877_16 inv)
private def b32493_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 32493 17 w46 w91) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 98029 19 w46 w202) (leaf 360173 19 w46 w308)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 229101 21 w46 w202) (leaf 1277677 21 w46 w308)) (leaf 753389 20 w46 w243)) (Row314RegisteredPathCover.Tree.branch (leaf 491245 20 w46 w308) (leaf 1015533 20 w46 w202)))))
private theorem p32493_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32493 65536 :=
  cover inv provides shifted (by decide +kernel) b32493_16 32493 65536 (by decide +kernel)
private def b65261_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 65261 19 w1 w357) (Row314RegisteredPathCover.Tree.branch (leaf 327405 20 w1 w381) (leaf 851693 20 w54 w189))) (leaf 196333 18 w1 w360))
private theorem p65261_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 65261 131072 :=
  cover inv provides shifted (by decide +kernel) b65261_17 65261 131072 (by decide +kernel)
private def b130797_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 130797 20 w1 w184) (leaf 655085 20 w1 w37)) (leaf 392941 19 w46 w91)) (Row314RegisteredPathCover.Tree.branch (leaf 261869 19 w1 w184) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 524013 21 w1 w143) (Row314RegisteredPathCover.Tree.branch (leaf 1572589 22 w1 w173) (leaf 3669741 22 w1 w201))) (leaf 1048301 20 w46 w91))))
private theorem p130797_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 130797 131072 :=
  cover inv provides shifted (by decide +kernel) b130797_17 130797 131072 (by decide +kernel)
private theorem p65261_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 65261 65536 :=
  halves 65261 65536 (p65261_17 inv) (p130797_17 inv)
private theorem p32493_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32493 32768 :=
  halves 32493 32768 (p32493_16 inv) (p65261_16 inv)
private theorem p16109_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16109 16384 :=
  halves 16109 16384 (p16109_15 inv) (p32493_15 inv)
private theorem p7917_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7917 8192 :=
  halves 7917 8192 (p7917_14 inv) (p16109_14 inv)
private theorem p3821_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3821 4096 :=
  halves 3821 4096 (p3821_13 inv) (p7917_13 inv)
private theorem p1773_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1773 2048 :=
  halves 1773 2048 (p1773_12 inv) (p3821_12 inv)
private theorem p749_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 749 1024 :=
  halves 749 1024 (p749_11 inv) (p1773_11 inv)
private theorem p237_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 512 :=
  halves 237 512 (p237_10 inv) (p749_10 inv)
private def b493_13 : Row314RegisteredPathCover.Tree Slot := (leaf 493 13 w1 w159)
private theorem p493_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 493 8192 :=
  cover inv provides shifted (by decide +kernel) b493_13 493 8192 (by decide +kernel)
private def b4589_17 : Row314RegisteredPathCover.Tree Slot := (leaf 4589 17 w50 w76)
private theorem p4589_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4589 131072 :=
  cover inv provides shifted (by decide +kernel) b4589_17 4589 131072 (by decide +kernel)
private def b70125_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 70125 20 w237 w183) (Row314RegisteredPathCover.Tree.branch (leaf 594413 21 w104 w183) (Row314RegisteredPathCover.Tree.branch (leaf 1642989 22 w70 w183) (leaf 3740141 22 w70 w227)))) (leaf 332269 19 w70 w397))
private theorem p70125_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70125 262144 :=
  cover inv provides shifted (by decide +kernel) b70125_18 70125 262144 (by decide +kernel)
private def b201197_19 : Row314RegisteredPathCover.Tree Slot := (leaf 201197 19 w237 w183)
private theorem p201197_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 201197 524288 :=
  cover inv provides shifted (by decide +kernel) b201197_19 201197 524288 (by decide +kernel)
private def b463341_20 : Row314RegisteredPathCover.Tree Slot := (leaf 463341 20 w70 w397)
private theorem p463341_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 463341 1048576 :=
  cover inv provides shifted (by decide +kernel) b463341_20 463341 1048576 (by decide +kernel)
private def b987629_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 987629 24 w46 w282) (Row314RegisteredPathCover.Tree.branch (leaf 9376237 25 w1 w521) (leaf 26153453 25 w78 w186)))
private theorem p987629_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 987629 8388608 :=
  cover inv provides shifted (by decide +kernel) b987629_23 987629 8388608 (by decide +kernel)
private def b5181933_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5181933 24 w1 w521) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13570541 28 w104 w397) (leaf 147788269 28 w46 w398)) (leaf 80679405 27 w104 w186)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 47124973 28 w1 w167) (leaf 181342701 28 w104 w556)) (leaf 114233837 27 w46 w500))) (leaf 30347757 25 w1 w37)))
private theorem p5181933_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5181933 8388608 :=
  cover inv provides shifted (by decide +kernel) b5181933_23 5181933 8388608 (by decide +kernel)
private theorem p987629_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 987629 4194304 :=
  halves 987629 4194304 (p987629_23 inv) (p5181933_23 inv)
private def b3084781_22 : Row314RegisteredPathCover.Tree Slot := (leaf 3084781 22 w374 w378)
private theorem p3084781_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3084781 4194304 :=
  cover inv provides shifted (by decide +kernel) b3084781_22 3084781 4194304 (by decide +kernel)
private theorem p987629_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 987629 2097152 :=
  halves 987629 2097152 (p987629_22 inv) (p3084781_22 inv)
private def b2036205_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2036205 23 w70 w308) (Row314RegisteredPathCover.Tree.branch (leaf 6230509 24 w70 w202) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14619117 26 w1 w172) (leaf 48173549 26 w1 w539)) (leaf 31396333 25 w448 w6))))
private theorem p2036205_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2036205 4194304 :=
  cover inv provides shifted (by decide +kernel) b2036205_22 2036205 4194304 (by decide +kernel)
private def b4133357_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4133357 24 w68 w397) (Row314RegisteredPathCover.Tree.branch (leaf 12521965 25 w46 w76) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29299181 27 w46 w282) (leaf 96408045 27 w46 w397)) (Row314RegisteredPathCover.Tree.branch (leaf 62853613 27 w104 w282) (leaf 129962477 27 w68 w363))))) (Row314RegisteredPathCover.Tree.branch (leaf 8327661 24 w70 w308) (leaf 16716269 24 w46 w76)))
private theorem p4133357_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4133357 4194304 :=
  cover inv provides shifted (by decide +kernel) b4133357_22 4133357 4194304 (by decide +kernel)
private theorem p2036205_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2036205 2097152 :=
  halves 2036205 2097152 (p2036205_22 inv) (p4133357_22 inv)
private theorem p987629_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 987629 1048576 :=
  halves 987629 1048576 (p987629_21 inv) (p2036205_21 inv)
private theorem p463341_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 463341 524288 :=
  halves 463341 524288 (p463341_20 inv) (p987629_20 inv)
private theorem p201197_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 201197 262144 :=
  halves 201197 262144 (p201197_19 inv) (p463341_19 inv)
private theorem p70125_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 70125 131072 :=
  halves 70125 131072 (p70125_18 inv) (p201197_18 inv)
private theorem p4589_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4589 65536 :=
  halves 4589 65536 (p4589_17 inv) (p70125_17 inv)
private def b37357_16 : Row314RegisteredPathCover.Tree Slot := (leaf 37357 16 w1 w136)
private theorem p37357_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37357 65536 :=
  cover inv provides shifted (by decide +kernel) b37357_16 37357 65536 (by decide +kernel)
private theorem p4589_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4589 32768 :=
  halves 4589 32768 (p4589_16 inv) (p37357_16 inv)
private def b20973_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 20973 21 w1 w329) (Row314RegisteredPathCover.Tree.branch (leaf 1069549 22 w70 w398) (Row314RegisteredPathCover.Tree.branch (leaf 3166701 23 w464 w282) (leaf 7361005 23 w70 w330)))) (leaf 545261 20 w70 w91))
private theorem p20973_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20973 524288 :=
  cover inv provides shifted (by decide +kernel) b20973_19 20973 524288 (by decide +kernel)
private def b283117_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 283117 23 w70 w91) (Row314RegisteredPathCover.Tree.branch (leaf 4477421 24 w518 w378) (leaf 12866029 24 w1 w398)))
private theorem p283117_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 283117 4194304 :=
  cover inv provides shifted (by decide +kernel) b283117_22 283117 4194304 (by decide +kernel)
private def b2380269_23 : Row314RegisteredPathCover.Tree Slot := (leaf 2380269 23 w1 w398)
private theorem p2380269_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2380269 8388608 :=
  cover inv provides shifted (by decide +kernel) b2380269_23 2380269 8388608 (by decide +kernel)
private def b6574573_24 : Row314RegisteredPathCover.Tree Slot := (leaf 6574573 24 w70 w91)
private theorem p6574573_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6574573 16777216 :=
  cover inv provides shifted (by decide +kernel) b6574573_24 6574573 16777216 (by decide +kernel)
private def b14963181_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14963181 26 w464 w183) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 48517613 29 w1 w37) (leaf 316953069 29 w1 w553)) (leaf 182735341 28 w78 w183)) (Row314RegisteredPathCover.Tree.branch (leaf 115626477 28 w1 w553) (Row314RegisteredPathCover.Tree.branch (leaf 249844205 29 w78 w183) (leaf 518279661 29 w1 w229)))))
private theorem p14963181_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14963181 33554432 :=
  cover inv provides shifted (by decide +kernel) b14963181_25 14963181 33554432 (by decide +kernel)
private def b31740397_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31740397 27 w72 w528) (leaf 98849261 27 w464 w183)) (Row314RegisteredPathCover.Tree.branch (leaf 65294829 27 w133 w397) (Row314RegisteredPathCover.Tree.branch (leaf 132403693 28 w1 w257) (leaf 266621421 28 w72 w528))))
private theorem p31740397_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31740397 33554432 :=
  cover inv provides shifted (by decide +kernel) b31740397_25 31740397 33554432 (by decide +kernel)
private theorem p14963181_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14963181 16777216 :=
  halves 14963181 16777216 (p14963181_25 inv) (p31740397_25 inv)
private theorem p6574573_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6574573 8388608 :=
  halves 6574573 8388608 (p6574573_24 inv) (p14963181_24 inv)
private theorem p2380269_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2380269 4194304 :=
  halves 2380269 4194304 (p2380269_23 inv) (p6574573_23 inv)
private theorem p283117_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 283117 2097152 :=
  halves 283117 2097152 (p283117_22 inv) (p2380269_22 inv)
private def b1331693_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1331693 27 w68 w7) (leaf 68440557 27 w260 w183)) (leaf 34886125 26 w68 w371)) (leaf 18108909 25 w448 w183)) (leaf 9720301 24 w78 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 5525997 24 w70 w308) (Row314RegisteredPathCover.Tree.branch (leaf 13914605 25 w70 w398) (leaf 30691821 25 w1 w398))))
private theorem p1331693_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1331693 4194304 :=
  cover inv provides shifted (by decide +kernel) b1331693_22 1331693 4194304 (by decide +kernel)
private def b3428845_22 : Row314RegisteredPathCover.Tree Slot := (leaf 3428845 22 w70 w91)
private theorem p3428845_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3428845 4194304 :=
  cover inv provides shifted (by decide +kernel) b3428845_22 3428845 4194304 (by decide +kernel)
private theorem p1331693_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1331693 2097152 :=
  halves 1331693 2097152 (p1331693_22 inv) (p3428845_22 inv)
private theorem p283117_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 283117 1048576 :=
  halves 283117 1048576 (p283117_21 inv) (p1331693_21 inv)
private def b807405_20 : Row314RegisteredPathCover.Tree Slot := (leaf 807405 20 w1 w329)
private theorem p807405_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 807405 1048576 :=
  cover inv provides shifted (by decide +kernel) b807405_20 807405 1048576 (by decide +kernel)
private theorem p283117_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 283117 524288 :=
  halves 283117 524288 (p283117_20 inv) (p807405_20 inv)
private theorem p20973_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20973 262144 :=
  halves 20973 262144 (p20973_19 inv) (p283117_19 inv)
private def b152045_18 : Row314RegisteredPathCover.Tree Slot := (leaf 152045 18 w1 w136)
private theorem p152045_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 152045 262144 :=
  cover inv provides shifted (by decide +kernel) b152045_18 152045 262144 (by decide +kernel)
private theorem p20973_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20973 131072 :=
  halves 20973 131072 (p20973_18 inv) (p152045_18 inv)
private def b86509_21 : Row314RegisteredPathCover.Tree Slot := (leaf 86509 21 w1 w136)
private theorem p86509_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 86509 2097152 :=
  cover inv provides shifted (by decide +kernel) b86509_21 86509 2097152 (by decide +kernel)
private def b1135085_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1135085 23 w78 w274) (Row314RegisteredPathCover.Tree.branch (leaf 5329389 24 w237 w76) (Row314RegisteredPathCover.Tree.branch (leaf 13717997 25 w1 w329) (leaf 30495213 25 w1 w256))))
private theorem p1135085_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1135085 4194304 :=
  cover inv provides shifted (by decide +kernel) b1135085_22 1135085 4194304 (by decide +kernel)
private def b3232237_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3232237 24 w70 w256) (Row314RegisteredPathCover.Tree.branch (leaf 11620845 25 w70 w91) (leaf 28398061 25 w237 w386))) (Row314RegisteredPathCover.Tree.branch (leaf 7426541 24 w70 w372) (leaf 15815149 24 w70 w91)))
private theorem p3232237_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3232237 4194304 :=
  cover inv provides shifted (by decide +kernel) b3232237_22 3232237 4194304 (by decide +kernel)
private theorem p1135085_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1135085 2097152 :=
  halves 1135085 2097152 (p1135085_22 inv) (p3232237_22 inv)
private theorem p86509_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 86509 1048576 :=
  halves 86509 1048576 (p86509_21 inv) (p1135085_21 inv)
private def b610797_20 : Row314RegisteredPathCover.Tree Slot := (leaf 610797 20 w104 w183)
private theorem p610797_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 610797 1048576 :=
  cover inv provides shifted (by decide +kernel) b610797_20 610797 1048576 (by decide +kernel)
private theorem p86509_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 86509 524288 :=
  halves 86509 524288 (p86509_20 inv) (p610797_20 inv)
private def b348653_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 348653 24 w46 w227) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8737261 27 w1 w329) (leaf 75846125 27 w68 w413)) (Row314RegisteredPathCover.Tree.branch (leaf 42291693 27 w46 w542) (leaf 109400557 27 w46 w548))) (Row314RegisteredPathCover.Tree.branch (leaf 25514477 26 w46 w178) (leaf 59068909 26 w260 w76))))
private theorem p348653_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 348653 8388608 :=
  cover inv provides shifted (by decide +kernel) b348653_23 348653 8388608 (by decide +kernel)
private def b4542957_26 : Row314RegisteredPathCover.Tree Slot := (leaf 4542957 26 w46 w413)
private theorem p4542957_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4542957 67108864 :=
  cover inv provides shifted (by decide +kernel) b4542957_26 4542957 67108864 (by decide +kernel)
private def b38097389_27 : Row314RegisteredPathCover.Tree Slot := (leaf 38097389 27 w68 w186)
private theorem p38097389_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38097389 134217728 :=
  cover inv provides shifted (by decide +kernel) b38097389_27 38097389 134217728 (by decide +kernel)
private def b105206253_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 105206253 29 w46 w363) (Row314RegisteredPathCover.Tree.branch (leaf 373641709 30 w46 w422) (Row314RegisteredPathCover.Tree.branch (leaf 910512621 31 w46 w338) (leaf 1984254445 31 w78 w134)))) (Row314RegisteredPathCover.Tree.branch (leaf 239423981 29 w68 w113) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 507859437 31 w1 w534) (leaf 1581601261 31 w1 w302)) (leaf 1044730349 30 w46 w363))))
private theorem p105206253_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 105206253 134217728 :=
  cover inv provides shifted (by decide +kernel) b105206253_27 105206253 134217728 (by decide +kernel)
private theorem p38097389_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38097389 67108864 :=
  halves 38097389 67108864 (p38097389_27 inv) (p105206253_27 inv)
private theorem p4542957_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4542957 33554432 :=
  halves 4542957 33554432 (p4542957_26 inv) (p38097389_26 inv)
private def b21320173_25 : Row314RegisteredPathCover.Tree Slot := (leaf 21320173 25 w46 w534)
private theorem p21320173_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21320173 33554432 :=
  cover inv provides shifted (by decide +kernel) b21320173_25 21320173 33554432 (by decide +kernel)
private theorem p4542957_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4542957 16777216 :=
  halves 4542957 16777216 (p4542957_25 inv) (p21320173_25 inv)
private def b12931565_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 12931565 25 w46 w413) (Row314RegisteredPathCover.Tree.branch (leaf 29708781 26 w46 w212) (Row314RegisteredPathCover.Tree.branch (leaf 63263213 27 w68 w76) (leaf 130372077 27 w46 w332))))
private theorem p12931565_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12931565 16777216 :=
  cover inv provides shifted (by decide +kernel) b12931565_24 12931565 16777216 (by decide +kernel)
private theorem p4542957_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4542957 8388608 :=
  halves 4542957 8388608 (p4542957_24 inv) (p12931565_24 inv)
private theorem p348653_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 348653 4194304 :=
  halves 348653 4194304 (p348653_23 inv) (p4542957_23 inv)
private def b2445805_22 : Row314RegisteredPathCover.Tree Slot := (leaf 2445805 22 w46 w186)
private theorem p2445805_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2445805 4194304 :=
  cover inv provides shifted (by decide +kernel) b2445805_22 2445805 4194304 (by decide +kernel)
private theorem p348653_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 348653 2097152 :=
  halves 348653 2097152 (p348653_22 inv) (p2445805_22 inv)
private def b1397229_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1397229 21 w46 w183)
private theorem p1397229_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1397229 2097152 :=
  cover inv provides shifted (by decide +kernel) b1397229_21 1397229 2097152 (by decide +kernel)
private theorem p348653_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 348653 1048576 :=
  halves 348653 1048576 (p348653_21 inv) (p1397229_21 inv)
private def b872941_20 : Row314RegisteredPathCover.Tree Slot := (leaf 872941 20 w1 w136)
private theorem p872941_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 872941 1048576 :=
  cover inv provides shifted (by decide +kernel) b872941_20 872941 1048576 (by decide +kernel)
private theorem p348653_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 348653 524288 :=
  halves 348653 524288 (p348653_20 inv) (p872941_20 inv)
private theorem p86509_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 86509 262144 :=
  halves 86509 262144 (p86509_19 inv) (p348653_19 inv)
private def b217581_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 217581 19 w78 w274) (leaf 479725 19 w1 w136))
private theorem p217581_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 217581 262144 :=
  cover inv provides shifted (by decide +kernel) b217581_18 217581 262144 (by decide +kernel)
private theorem p86509_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 86509 131072 :=
  halves 86509 131072 (p86509_18 inv) (p217581_18 inv)
private theorem p20973_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20973 65536 :=
  halves 20973 65536 (p20973_17 inv) (p86509_17 inv)
private def b53741_17 : Row314RegisteredPathCover.Tree Slot := (leaf 53741 17 w1 w136)
private theorem p53741_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53741 131072 :=
  cover inv provides shifted (by decide +kernel) b53741_17 53741 131072 (by decide +kernel)
private def b119277_22 : Row314RegisteredPathCover.Tree Slot := (leaf 119277 22 w237 w282)
private theorem p119277_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119277 4194304 :=
  cover inv provides shifted (by decide +kernel) b119277_22 119277 4194304 (by decide +kernel)
private def b2216429_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2216429 24 w1 w329) (leaf 10605037 24 w1 w475))
private theorem p2216429_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2216429 8388608 :=
  cover inv provides shifted (by decide +kernel) b2216429_23 2216429 8388608 (by decide +kernel)
private def b6410733_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6410733 26 w1 w475) (leaf 39965165 26 w1 w329)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23187949 27 w1 w475) (leaf 90296813 27 w1 w329)) (Row314RegisteredPathCover.Tree.branch (leaf 56742381 27 w544 w183) (Row314RegisteredPathCover.Tree.branch (leaf 123851245 28 w1 w329) (leaf 258068973 28 w1 w475)))))
private theorem p6410733_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6410733 16777216 :=
  cover inv provides shifted (by decide +kernel) b6410733_24 6410733 16777216 (by decide +kernel)
private def b14799341_24 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14799341 25 w1 w475) (leaf 31576557 25 w1 w329))
private theorem p14799341_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14799341 16777216 :=
  cover inv provides shifted (by decide +kernel) b14799341_24 14799341 16777216 (by decide +kernel)
private theorem p6410733_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6410733 8388608 :=
  halves 6410733 8388608 (p6410733_24 inv) (p14799341_24 inv)
private theorem p2216429_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2216429 4194304 :=
  halves 2216429 4194304 (p2216429_23 inv) (p6410733_23 inv)
private theorem p119277_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119277 2097152 :=
  halves 119277 2097152 (p119277_22 inv) (p2216429_22 inv)
private def b1167853_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1167853 22 w1 w7) (leaf 3265005 22 w1 w475))
private theorem p1167853_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1167853 2097152 :=
  cover inv provides shifted (by decide +kernel) b1167853_21 1167853 2097152 (by decide +kernel)
private theorem p119277_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119277 1048576 :=
  halves 119277 1048576 (p119277_21 inv) (p1167853_21 inv)
private def b643565_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 643565 24 w1 w413) (leaf 9032173 24 w1 w136)) (leaf 4837869 23 w1 w381)) (Row314RegisteredPathCover.Tree.branch (leaf 2740717 23 w1 w136) (leaf 6935021 23 w1 w413))) (leaf 1692141 21 w237 w282))
private theorem p643565_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 643565 1048576 :=
  cover inv provides shifted (by decide +kernel) b643565_20 643565 1048576 (by decide +kernel)
private theorem p119277_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119277 524288 :=
  halves 119277 524288 (p119277_20 inv) (p643565_20 inv)
private def b381421_19 : Row314RegisteredPathCover.Tree Slot := (leaf 381421 19 w1 w302)
private theorem p381421_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 381421 524288 :=
  cover inv provides shifted (by decide +kernel) b381421_19 381421 524288 (by decide +kernel)
private theorem p119277_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119277 262144 :=
  halves 119277 262144 (p119277_19 inv) (p381421_19 inv)
private def b250349_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 250349 19 w237 w282) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 512493 21 w237 w91) (Row314RegisteredPathCover.Tree.branch (leaf 1561069 22 w78 w274) (leaf 3658221 22 w1 w302))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1036781 22 w237 w183) (leaf 3133933 22 w237 w91)) (leaf 2085357 21 w1 w302))))
private theorem p250349_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 250349 262144 :=
  cover inv provides shifted (by decide +kernel) b250349_18 250349 262144 (by decide +kernel)
private theorem p119277_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 119277 131072 :=
  halves 119277 131072 (p119277_18 inv) (p250349_18 inv)
private theorem p53741_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 53741 65536 :=
  halves 53741 65536 (p53741_17 inv) (p119277_17 inv)
private theorem p20973_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 20973 32768 :=
  halves 20973 32768 (p20973_16 inv) (p53741_16 inv)
private theorem p4589_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4589 16384 :=
  halves 4589 16384 (p4589_15 inv) (p20973_15 inv)
private def b12781_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12781 17 w70 w91) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 78317 19 w1 w80) (leaf 340461 19 w1 w398)) (leaf 209389 18 w1 w363))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 45549 19 w1 w159) (leaf 307693 19 w1 w173)) (leaf 176621 18 w1 w357)) (leaf 111085 17 w1 w80)))
private theorem p12781_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12781 32768 :=
  cover inv provides shifted (by decide +kernel) b12781_15 12781 32768 (by decide +kernel)
private def b29165_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 29165 16 w70 w91) (leaf 61933 16 w1 w302))
private theorem p29165_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29165 32768 :=
  cover inv provides shifted (by decide +kernel) b29165_15 29165 32768 (by decide +kernel)
private theorem p12781_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12781 16384 :=
  halves 12781 16384 (p12781_15 inv) (p29165_15 inv)
private theorem p4589_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4589 8192 :=
  halves 4589 8192 (p4589_14 inv) (p12781_14 inv)
private theorem p493_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 493 4096 :=
  halves 493 4096 (p493_13 inv) (p4589_13 inv)
private def b2541_14 : Row314RegisteredPathCover.Tree Slot := (leaf 2541 14 w1 w159)
private theorem p2541_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2541 16384 :=
  cover inv provides shifted (by decide +kernel) b2541_14 2541 16384 (by decide +kernel)
private def b10733_16 : Row314RegisteredPathCover.Tree Slot := (leaf 10733 16 w78 w91)
private theorem p10733_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10733 65536 :=
  cover inv provides shifted (by decide +kernel) b10733_16 10733 65536 (by decide +kernel)
private def b43501_17 : Row314RegisteredPathCover.Tree Slot := (leaf 43501 17 w78 w183)
private theorem p43501_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43501 131072 :=
  cover inv provides shifted (by decide +kernel) b43501_17 43501 131072 (by decide +kernel)
private def b109037_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 109037 20 w70 w173) (leaf 633325 20 w430 w6)) (leaf 371181 19 w1 w302))
private theorem p109037_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109037 262144 :=
  cover inv provides shifted (by decide +kernel) b109037_18 109037 262144 (by decide +kernel)
private def b240109_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 240109 21 w1 w446) (leaf 1288685 21 w1 w302))
private theorem p240109_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 240109 1048576 :=
  cover inv provides shifted (by decide +kernel) b240109_20 240109 1048576 (by decide +kernel)
private def b764397_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 764397 24 w1 w302) (leaf 9153005 24 w1 w446)) (Row314RegisteredPathCover.Tree.branch (leaf 4958701 24 w46 w520) (Row314RegisteredPathCover.Tree.branch (leaf 13347309 25 w1 w302) (leaf 30124525 25 w1 w446)))) (Row314RegisteredPathCover.Tree.branch (leaf 2861549 23 w1 w446) (leaf 7055853 23 w1 w302))) (leaf 1812973 21 w237 w378))
private theorem p764397_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 764397 1048576 :=
  cover inv provides shifted (by decide +kernel) b764397_20 764397 1048576 (by decide +kernel)
private theorem p240109_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 240109 524288 :=
  halves 240109 524288 (p240109_20 inv) (p764397_20 inv)
private def b502253_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 502253 20 w1 w302) (leaf 1026541 20 w1 w7))
private theorem p502253_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 502253 524288 :=
  cover inv provides shifted (by decide +kernel) b502253_19 502253 524288 (by decide +kernel)
private theorem p240109_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 240109 262144 :=
  halves 240109 262144 (p240109_19 inv) (p502253_19 inv)
private theorem p109037_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109037 131072 :=
  halves 109037 131072 (p109037_18 inv) (p240109_18 inv)
private theorem p43501_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 43501 65536 :=
  halves 43501 65536 (p43501_17 inv) (p109037_17 inv)
private theorem p10733_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10733 32768 :=
  halves 10733 32768 (p10733_16 inv) (p43501_16 inv)
private def b27117_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 27117 18 w1 w80) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 158189 20 w1 w413) (leaf 682477 20 w1 w159)) (leaf 420333 19 w1 w194))) (leaf 92653 17 w78 w91)) (leaf 59885 16 w78 w76))
private theorem p27117_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27117 32768 :=
  cover inv provides shifted (by decide +kernel) b27117_15 27117 32768 (by decide +kernel)
private theorem p10733_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10733 16384 :=
  halves 10733 16384 (p10733_15 inv) (p27117_15 inv)
private theorem p2541_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2541 8192 :=
  halves 2541 8192 (p2541_14 inv) (p10733_14 inv)
private def b6637_20 : Row314RegisteredPathCover.Tree Slot := (leaf 6637 20 w237 w183)
private theorem p6637_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 1048576 :=
  cover inv provides shifted (by decide +kernel) b6637_20 6637 1048576 (by decide +kernel)
private def b530925_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 530925 22 w1 w429) (Row314RegisteredPathCover.Tree.branch (leaf 2628077 23 w70 w159) (leaf 6822381 23 w1 w37)))
private theorem p530925_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 530925 2097152 :=
  cover inv provides shifted (by decide +kernel) b530925_21 530925 2097152 (by decide +kernel)
private def b1579501_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1579501 23 w70 w80) (leaf 5773805 23 w68 w227))
private theorem p1579501_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1579501 4194304 :=
  cover inv provides shifted (by decide +kernel) b1579501_22 1579501 4194304 (by decide +kernel)
private def b3676653_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3676653 26 w1 w419) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 37231085 28 w1 w392) (leaf 171448813 28 w141 w91)) (leaf 104339949 27 w1 w246))) (leaf 20453869 25 w1 w80)) (leaf 12065261 24 w68 w7))
private theorem p3676653_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3676653 8388608 :=
  cover inv provides shifted (by decide +kernel) b3676653_23 3676653 8388608 (by decide +kernel)
private def b7870957_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7870957 26 w141 w173) (leaf 41425389 26 w1 w310)) (leaf 24648173 25 w141 w76)) (leaf 16259565 24 w1 w80))
private theorem p7870957_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7870957 8388608 :=
  cover inv provides shifted (by decide +kernel) b7870957_23 7870957 8388608 (by decide +kernel)
private theorem p3676653_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3676653 4194304 :=
  halves 3676653 4194304 (p3676653_23 inv) (p7870957_23 inv)
private theorem p1579501_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1579501 2097152 :=
  halves 1579501 2097152 (p1579501_22 inv) (p3676653_22 inv)
private theorem p530925_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 530925 1048576 :=
  halves 530925 1048576 (p530925_21 inv) (p1579501_21 inv)
private theorem p6637_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 524288 :=
  halves 6637 524288 (p6637_20 inv) (p530925_20 inv)
private def b268781_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 268781 21 w70 w159) (Row314RegisteredPathCover.Tree.branch (leaf 1317357 22 w70 w41) (leaf 3414509 22 w375 w183)))
private theorem p268781_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 268781 1048576 :=
  cover inv provides shifted (by decide +kernel) b268781_20 268781 1048576 (by decide +kernel)
private def b793069_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 793069 23 w68 w195) (leaf 4987373 23 w70 w173)) (Row314RegisteredPathCover.Tree.branch (leaf 2890221 23 w70 w381) (Row314RegisteredPathCover.Tree.branch (leaf 7084525 24 w70 w173) (leaf 15473133 24 w133 w195)))) (leaf 1841645 21 w68 w183))
private theorem p793069_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 793069 1048576 :=
  cover inv provides shifted (by decide +kernel) b793069_20 793069 1048576 (by decide +kernel)
private theorem p268781_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 268781 524288 :=
  halves 268781 524288 (p268781_20 inv) (p793069_20 inv)
private theorem p6637_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 262144 :=
  halves 6637 262144 (p6637_19 inv) (p268781_19 inv)
private def b137709_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 137709 21 w1 w398) (leaf 1186285 21 w1 w329)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 661997 24 w1 w329) (leaf 9050605 24 w1 w398)) (leaf 4856301 23 w141 w183)) (leaf 2759149 22 w141 w195)) (Row314RegisteredPathCover.Tree.branch (leaf 1710573 22 w1 w398) (leaf 3807725 22 w1 w329))))
private theorem p137709_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 137709 524288 :=
  cover inv provides shifted (by decide +kernel) b137709_19 137709 524288 (by decide +kernel)
private def b399853_21 : Row314RegisteredPathCover.Tree Slot := (leaf 399853 21 w141 w76)
private theorem p399853_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 399853 2097152 :=
  cover inv provides shifted (by decide +kernel) b399853_21 399853 2097152 (by decide +kernel)
private def b1448429_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1448429 24 w141 w371) (Row314RegisteredPathCover.Tree.branch (leaf 9837037 25 w141 w7) (Row314RegisteredPathCover.Tree.branch (leaf 26614253 26 w1 w364) (leaf 60168685 26 w1 w302)))) (leaf 5642733 23 w54 w371))
private theorem p1448429_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1448429 4194304 :=
  cover inv provides shifted (by decide +kernel) b1448429_22 1448429 4194304 (by decide +kernel)
private def b3545581_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 3545581 24 w1 w339) (Row314RegisteredPathCover.Tree.branch (leaf 11934189 25 w1 w337) (Row314RegisteredPathCover.Tree.branch (leaf 28711405 26 w54 w76) (Row314RegisteredPathCover.Tree.branch (leaf 62265837 27 w1 w545) (Row314RegisteredPathCover.Tree.branch (leaf 129374701 28 w1 w246) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 263592429 30 w68 w564) (leaf 800463341 30 w1 w288)) (leaf 532027885 29 w1 w563)))))))
private theorem p3545581_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3545581 8388608 :=
  cover inv provides shifted (by decide +kernel) b3545581_23 3545581 8388608 (by decide +kernel)
private def b7739885_23 : Row314RegisteredPathCover.Tree Slot := (leaf 7739885 23 w141 w303)
private theorem p7739885_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7739885 8388608 :=
  cover inv provides shifted (by decide +kernel) b7739885_23 7739885 8388608 (by decide +kernel)
private theorem p3545581_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3545581 4194304 :=
  halves 3545581 4194304 (p3545581_23 inv) (p7739885_23 inv)
private theorem p1448429_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1448429 2097152 :=
  halves 1448429 2097152 (p1448429_22 inv) (p3545581_22 inv)
private theorem p399853_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 399853 1048576 :=
  halves 399853 1048576 (p399853_21 inv) (p1448429_21 inv)
private def b924141_20 : Row314RegisteredPathCover.Tree Slot := (leaf 924141 20 w1 w37)
private theorem p924141_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 924141 1048576 :=
  cover inv provides shifted (by decide +kernel) b924141_20 924141 1048576 (by decide +kernel)
private theorem p399853_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 399853 524288 :=
  halves 399853 524288 (p399853_20 inv) (p924141_20 inv)
private theorem p137709_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 137709 262144 :=
  halves 137709 262144 (p137709_19 inv) (p399853_19 inv)
private theorem p6637_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 131072 :=
  halves 6637 131072 (p6637_18 inv) (p137709_18 inv)
private def b72173_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 72173 19 w70 w37) (Row314RegisteredPathCover.Tree.branch (leaf 334317 20 w70 w224) (leaf 858605 20 w70 w303))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 203245 20 w70 w398) (leaf 727533 20 w104 w183)) (Row314RegisteredPathCover.Tree.branch (leaf 465389 20 w141 w183) (leaf 989677 20 w141 w397))))
private theorem p72173_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 72173 131072 :=
  cover inv provides shifted (by decide +kernel) b72173_17 72173 131072 (by decide +kernel)
private theorem p6637_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 65536 :=
  halves 6637 65536 (p6637_17 inv) (p72173_17 inv)
private def b39405_16 : Row314RegisteredPathCover.Tree Slot := (leaf 39405 16 w1 w159)
private theorem p39405_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 39405 65536 :=
  cover inv provides shifted (by decide +kernel) b39405_16 39405 65536 (by decide +kernel)
private theorem p6637_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 32768 :=
  halves 6637 32768 (p6637_16 inv) (p39405_16 inv)
private def b23021_15 : Row314RegisteredPathCover.Tree Slot := (leaf 23021 15 w78 w224)
private theorem p23021_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23021 32768 :=
  cover inv provides shifted (by decide +kernel) b23021_15 23021 32768 (by decide +kernel)
private theorem p6637_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 16384 :=
  halves 6637 16384 (p6637_15 inv) (p23021_15 inv)
private def b14829_18 : Row314RegisteredPathCover.Tree Slot := (leaf 14829 18 w141 w183)
private theorem p14829_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14829 262144 :=
  cover inv provides shifted (by decide +kernel) b14829_18 14829 262144 (by decide +kernel)
private def b145901_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 145901 19 w1 w172) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 408045 21 w1 w194) (leaf 1456621 21 w1 w173)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 932333 22 w1 w173) (leaf 3029485 22 w1 w194)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1980909 23 w1 w194) (leaf 6175213 23 w1 w173)) (leaf 4078061 22 w1 w332)))))
private theorem p145901_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 145901 262144 :=
  cover inv provides shifted (by decide +kernel) b145901_18 145901 262144 (by decide +kernel)
private theorem p14829_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14829 131072 :=
  halves 14829 131072 (p14829_18 inv) (p145901_18 inv)
private def b80365_18 : Row314RegisteredPathCover.Tree Slot := (leaf 80365 18 w70 w183)
private theorem p80365_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 80365 262144 :=
  cover inv provides shifted (by decide +kernel) b80365_18 80365 262144 (by decide +kernel)
private def b211437_21 : Row314RegisteredPathCover.Tree Slot := (leaf 211437 21 w237 w378)
private theorem p211437_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211437 2097152 :=
  cover inv provides shifted (by decide +kernel) b211437_21 211437 2097152 (by decide +kernel)
private def b1260013_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1260013 25 w366 w6) (Row314RegisteredPathCover.Tree.branch (leaf 18037229 26 w141 w308) (Row314RegisteredPathCover.Tree.branch (leaf 51591661 27 w141 w393) (Row314RegisteredPathCover.Tree.branch (leaf 118700525 28 w237 w554) (Row314RegisteredPathCover.Tree.branch (leaf 252918253 29 w141 w253) (Row314RegisteredPathCover.Tree.branch (leaf 521353709 30 w141 w201) (leaf 1058224621 30 w141 w554))))))) (leaf 9648621 24 w1 w446))
private theorem p1260013_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1260013 8388608 :=
  cover inv provides shifted (by decide +kernel) b1260013_23 1260013 8388608 (by decide +kernel)
private def b5454317_23 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5454317 25 w1 w446) (leaf 22231533 25 w141 w134)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 13842925 26 w141 w134) (leaf 47397357 26 w1 w446)) (leaf 30620141 25 w237 w134)))
private theorem p5454317_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5454317 8388608 :=
  cover inv provides shifted (by decide +kernel) b5454317_23 5454317 8388608 (by decide +kernel)
private theorem p1260013_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1260013 4194304 :=
  halves 1260013 4194304 (p1260013_23 inv) (p5454317_23 inv)
private def b3357165_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3357165 25 w70 w194) (leaf 20134381 25 w141 w307)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11745773 27 w464 w540) (Row314RegisteredPathCover.Tree.branch (leaf 78854637 28 w68 w480) (leaf 213072365 28 w68 w134))) (leaf 45300205 26 w141 w307)) (leaf 28522989 25 w464 w227))) (leaf 7551469 23 w1 w446))
private theorem p3357165_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3357165 4194304 :=
  cover inv provides shifted (by decide +kernel) b3357165_22 3357165 4194304 (by decide +kernel)
private theorem p1260013_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1260013 2097152 :=
  halves 1260013 2097152 (p1260013_22 inv) (p3357165_22 inv)
private theorem p211437_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211437 1048576 :=
  halves 211437 1048576 (p211437_21 inv) (p1260013_21 inv)
private def b735725_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 735725 23 w366 w6) (leaf 4930029 23 w70 w227))
private theorem p735725_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 735725 4194304 :=
  cover inv provides shifted (by decide +kernel) b735725_22 735725 4194304 (by decide +kernel)
private def b2832877_24 : Row314RegisteredPathCover.Tree Slot := (leaf 2832877 24 w70 w227)
private theorem p2832877_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2832877 16777216 :=
  cover inv provides shifted (by decide +kernel) b2832877_24 2832877 16777216 (by decide +kernel)
private def b11221485_25 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 11221485 26 w141 w76) (Row314RegisteredPathCover.Tree.branch (leaf 44775917 27 w133 w186) (leaf 111884781 27 w141 w186)))
private theorem p11221485_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11221485 33554432 :=
  cover inv provides shifted (by decide +kernel) b11221485_25 11221485 33554432 (by decide +kernel)
private def b27998701_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 27998701 28 w70 w500) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 162216429 31 w464 w186) (leaf 1235958253 31 w133 w186)) (leaf 699087341 30 w141 w76)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 430651885 32 w70 w307) (leaf 2578135533 32 w70 w568)) (leaf 1504393709 31 w141 w76)) (leaf 967522797 30 w566 w438))))
private theorem p27998701_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27998701 134217728 :=
  cover inv provides shifted (by decide +kernel) b27998701_27 27998701 134217728 (by decide +kernel)
private def b95107565_27 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 95107565 28 w141 w76) (Row314RegisteredPathCover.Tree.branch (leaf 229325293 29 w141 w397) (Row314RegisteredPathCover.Tree.branch (leaf 497760749 30 w237 w378) (leaf 1034631661 30 w141 w186))))
private theorem p95107565_27 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 95107565 134217728 :=
  cover inv provides shifted (by decide +kernel) b95107565_27 95107565 134217728 (by decide +kernel)
private theorem p27998701_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27998701 67108864 :=
  halves 27998701 67108864 (p27998701_27 inv) (p95107565_27 inv)
private def b61553133_26 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 61553133 27 w141 w76) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 128661997 30 w68 w438) (leaf 665532909 30 w1 w316)) (Row314RegisteredPathCover.Tree.branch (leaf 397097453 30 w54 w438) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 933968365 32 w1 w316) (leaf 3081452013 32 w70 w438)) (leaf 2007710189 31 w68 w438)))) (leaf 262879725 28 w70 w307)))
private theorem p61553133_26 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61553133 67108864 :=
  cover inv provides shifted (by decide +kernel) b61553133_26 61553133 67108864 (by decide +kernel)
private theorem p27998701_25 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 27998701 33554432 :=
  halves 27998701 33554432 (p27998701_26 inv) (p61553133_26 inv)
private theorem p11221485_24 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11221485 16777216 :=
  halves 11221485 16777216 (p11221485_25 inv) (p27998701_25 inv)
private theorem p2832877_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2832877 8388608 :=
  halves 2832877 8388608 (p2832877_24 inv) (p11221485_24 inv)
private def b7027181_23 : Row314RegisteredPathCover.Tree Slot := (leaf 7027181 23 w237 w378)
private theorem p7027181_23 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7027181 8388608 :=
  cover inv provides shifted (by decide +kernel) b7027181_23 7027181 8388608 (by decide +kernel)
private theorem p2832877_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2832877 4194304 :=
  halves 2832877 4194304 (p2832877_23 inv) (p7027181_23 inv)
private theorem p735725_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 735725 2097152 :=
  halves 735725 2097152 (p735725_22 inv) (p2832877_22 inv)
private def b1784301_21 : Row314RegisteredPathCover.Tree Slot := (leaf 1784301 21 w1 w446)
private theorem p1784301_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1784301 2097152 :=
  cover inv provides shifted (by decide +kernel) b1784301_21 1784301 2097152 (by decide +kernel)
private theorem p735725_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 735725 1048576 :=
  halves 735725 1048576 (p735725_21 inv) (p1784301_21 inv)
private theorem p211437_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211437 524288 :=
  halves 211437 524288 (p211437_20 inv) (p735725_20 inv)
private def b473581_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 473581 22 w68 w413) (Row314RegisteredPathCover.Tree.branch (leaf 2570733 23 w70 w446) (leaf 6765037 23 w70 w413))) (Row314RegisteredPathCover.Tree.branch (leaf 1522157 22 w1 w429) (leaf 3619309 22 w70 w413))) (leaf 997869 20 w1 w446))
private theorem p473581_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 473581 524288 :=
  cover inv provides shifted (by decide +kernel) b473581_19 473581 524288 (by decide +kernel)
private theorem p211437_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 211437 262144 :=
  halves 211437 262144 (p211437_19 inv) (p473581_19 inv)
private theorem p80365_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 80365 131072 :=
  halves 80365 131072 (p80365_18 inv) (p211437_18 inv)
private theorem p14829_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14829 65536 :=
  halves 14829 65536 (p14829_17 inv) (p80365_17 inv)
private def b47597_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 47597 17 w1 w316) (leaf 113133 17 w70 w183))
private theorem p47597_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47597 65536 :=
  cover inv provides shifted (by decide +kernel) b47597_16 47597 65536 (by decide +kernel)
private theorem p14829_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14829 32768 :=
  halves 14829 32768 (p14829_16 inv) (p47597_16 inv)
private def b31213_15 : Row314RegisteredPathCover.Tree Slot := (leaf 31213 15 w1 w159)
private theorem p31213_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31213 32768 :=
  cover inv provides shifted (by decide +kernel) b31213_15 31213 32768 (by decide +kernel)
private theorem p14829_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14829 16384 :=
  halves 14829 16384 (p14829_15 inv) (p31213_15 inv)
private theorem p6637_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6637 8192 :=
  halves 6637 8192 (p6637_14 inv) (p14829_14 inv)
private theorem p2541_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2541 4096 :=
  halves 2541 4096 (p2541_13 inv) (p6637_13 inv)
private theorem p493_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 493 2048 :=
  halves 493 2048 (p493_12 inv) (p2541_12 inv)
private def b1517_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1517 14 w68 w183) (Row314RegisteredPathCover.Tree.branch (leaf 9709 15 w70 w183) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26093 17 w1 w173) (leaf 91629 17 w1 w41)) (leaf 58861 16 w70 w186))))
private theorem p1517_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1517 8192 :=
  cover inv provides shifted (by decide +kernel) b1517_13 1517 8192 (by decide +kernel)
private def b5613_18 : Row314RegisteredPathCover.Tree Slot := (leaf 5613 18 w1 w218)
private theorem p5613_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5613 262144 :=
  cover inv provides shifted (by decide +kernel) b5613_18 5613 262144 (by decide +kernel)
private def b136685_19 : Row314RegisteredPathCover.Tree Slot := (leaf 136685 19 w1 w143)
private theorem p136685_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 136685 524288 :=
  cover inv provides shifted (by decide +kernel) b136685_19 136685 524288 (by decide +kernel)
private def b398829_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 398829 23 w1 w497) (leaf 4593133 23 w1 w173)) (Row314RegisteredPathCover.Tree.branch (leaf 2495981 23 w68 w480) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6690285 25 w1 w531) (Row314RegisteredPathCover.Tree.branch (leaf 23467501 26 w1 w173) (leaf 57021933 26 w1 w497))) (leaf 15078893 24 w68 w186))))
private theorem p398829_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 398829 2097152 :=
  cover inv provides shifted (by decide +kernel) b398829_21 398829 2097152 (by decide +kernel)
private def b1447405_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1447405 22 w1 w281) (leaf 3544557 22 w1 w173))
private theorem p1447405_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1447405 2097152 :=
  cover inv provides shifted (by decide +kernel) b1447405_21 1447405 2097152 (by decide +kernel)
private theorem p398829_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 398829 1048576 :=
  halves 398829 1048576 (p398829_21 inv) (p1447405_21 inv)
private def b923117_20 : Row314RegisteredPathCover.Tree Slot := (leaf 923117 20 w1 w145)
private theorem p923117_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 923117 1048576 :=
  cover inv provides shifted (by decide +kernel) b923117_20 923117 1048576 (by decide +kernel)
private theorem p398829_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 398829 524288 :=
  halves 398829 524288 (p398829_20 inv) (p923117_20 inv)
private theorem p136685_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 136685 262144 :=
  halves 136685 262144 (p136685_19 inv) (p398829_19 inv)
private theorem p5613_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5613 131072 :=
  halves 5613 131072 (p5613_18 inv) (p136685_18 inv)
private def b71149_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 71149 19 w1 w218) (Row314RegisteredPathCover.Tree.branch (leaf 333293 20 w1 w253) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 857581 22 w68 w172) (leaf 2954733 22 w1 w396)) (leaf 1906157 21 w1 w217)))) (Row314RegisteredPathCover.Tree.branch (leaf 202221 19 w1 w284) (Row314RegisteredPathCover.Tree.branch (leaf 464365 20 w68 w91) (leaf 988653 20 w1 w218))))
private theorem p71149_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71149 131072 :=
  cover inv provides shifted (by decide +kernel) b71149_17 71149 131072 (by decide +kernel)
private theorem p5613_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5613 65536 :=
  halves 5613 65536 (p5613_17 inv) (p71149_17 inv)
private def b38381_16 : Row314RegisteredPathCover.Tree Slot := (leaf 38381 16 w70 w227)
private theorem p38381_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 38381 65536 :=
  cover inv provides shifted (by decide +kernel) b38381_16 38381 65536 (by decide +kernel)
private theorem p5613_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5613 32768 :=
  halves 5613 32768 (p5613_16 inv) (p38381_16 inv)
private def b21997_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 21997 17 w70 w227) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 87533 19 w1 w184) (leaf 349677 19 w1 w80)) (leaf 218605 18 w366 w6)))
private theorem p21997_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21997 65536 :=
  cover inv provides shifted (by decide +kernel) b21997_16 21997 65536 (by decide +kernel)
private def b54765_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54765 19 w1 w41) (Row314RegisteredPathCover.Tree.branch (leaf 316909 20 w1 w392) (Row314RegisteredPathCover.Tree.branch (leaf 841197 21 w1 w221) (leaf 1889773 21 w1 w173)))) (leaf 185837 18 w1 w326)) (leaf 120301 17 w1 w184))
private theorem p54765_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54765 65536 :=
  cover inv provides shifted (by decide +kernel) b54765_16 54765 65536 (by decide +kernel)
private theorem p21997_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21997 32768 :=
  halves 21997 32768 (p21997_16 inv) (p54765_16 inv)
private theorem p5613_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5613 16384 :=
  halves 5613 16384 (p5613_15 inv) (p21997_15 inv)
private def b13805_14 : Row314RegisteredPathCover.Tree Slot := (leaf 13805 14 w70 w183)
private theorem p13805_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13805 16384 :=
  cover inv provides shifted (by decide +kernel) b13805_14 13805 16384 (by decide +kernel)
private theorem p5613_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5613 8192 :=
  halves 5613 8192 (p5613_14 inv) (p13805_14 inv)
private theorem p1517_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1517 4096 :=
  halves 1517 4096 (p1517_13 inv) (p5613_13 inv)
private def b3565_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3565 15 w70 w18) (leaf 19949 15 w70 w252)) (leaf 11757 14 w78 w186))
private theorem p3565_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3565 8192 :=
  cover inv provides shifted (by decide +kernel) b3565_13 3565 8192 (by decide +kernel)
private def b7661_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7661 18 w1 w252) (leaf 138733 18 w1 w18)) (leaf 73197 17 w1 w326)) (Row314RegisteredPathCover.Tree.branch (leaf 40429 17 w70 w305) (leaf 105965 17 w70 w18)))
private theorem p7661_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7661 32768 :=
  cover inv provides shifted (by decide +kernel) b7661_15 7661 32768 (by decide +kernel)
private def b24045_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24045 19 w70 w18) (leaf 286189 19 w70 w393)) (leaf 155117 18 w70 w41))
private theorem p24045_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24045 131072 :=
  cover inv provides shifted (by decide +kernel) b24045_17 24045 131072 (by decide +kernel)
private def b89581_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 89581 21 w1 w343) (leaf 1138157 21 w1 w207)) (leaf 613869 20 w1 w217)) (leaf 351725 19 w1 w41))
private theorem p89581_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 89581 262144 :=
  cover inv provides shifted (by decide +kernel) b89581_18 89581 262144 (by decide +kernel)
private def b220653_20 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 220653 21 w1 w183) (leaf 1269229 21 w1 w41))
private theorem p220653_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 220653 1048576 :=
  cover inv provides shifted (by decide +kernel) b220653_20 220653 1048576 (by decide +kernel)
private def b744941_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 744941 25 w104 w528) (Row314RegisteredPathCover.Tree.branch (leaf 17522157 26 w1 w41) (leaf 51076589 26 w1 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 9133549 25 w1 w41) (leaf 25910765 25 w1 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 4939245 24 w1 w183) (leaf 13327853 24 w1 w41)))
private theorem p744941_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 744941 4194304 :=
  cover inv provides shifted (by decide +kernel) b744941_22 744941 4194304 (by decide +kernel)
private def b2842093_22 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2842093 23 w1 w41) (leaf 7036397 23 w1 w183))
private theorem p2842093_22 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2842093 4194304 :=
  cover inv provides shifted (by decide +kernel) b2842093_22 2842093 4194304 (by decide +kernel)
private theorem p744941_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 744941 2097152 :=
  halves 744941 2097152 (p744941_22 inv) (p2842093_22 inv)
private def b1793517_21 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1793517 22 w1 w183) (leaf 3890669 22 w1 w41))
private theorem p1793517_21 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1793517 2097152 :=
  cover inv provides shifted (by decide +kernel) b1793517_21 1793517 2097152 (by decide +kernel)
private theorem p744941_20 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 744941 1048576 :=
  halves 744941 1048576 (p744941_21 inv) (p1793517_21 inv)
private theorem p220653_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 220653 524288 :=
  halves 220653 524288 (p220653_20 inv) (p744941_20 inv)
private def b482797_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 482797 20 w1 w41) (leaf 1007085 20 w1 w183))
private theorem p482797_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 482797 524288 :=
  cover inv provides shifted (by decide +kernel) b482797_19 482797 524288 (by decide +kernel)
private theorem p220653_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 220653 262144 :=
  halves 220653 262144 (p220653_19 inv) (p482797_19 inv)
private theorem p89581_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 89581 131072 :=
  halves 89581 131072 (p89581_18 inv) (p220653_18 inv)
private theorem p24045_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24045 65536 :=
  halves 24045 65536 (p24045_17 inv) (p89581_17 inv)
private def b56813_16 : Row314RegisteredPathCover.Tree Slot := (leaf 56813 16 w70 w7)
private theorem p56813_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 56813 65536 :=
  cover inv provides shifted (by decide +kernel) b56813_16 56813 65536 (by decide +kernel)
private theorem p24045_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24045 32768 :=
  halves 24045 32768 (p24045_16 inv) (p56813_16 inv)
private theorem p7661_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7661 16384 :=
  halves 7661 16384 (p7661_15 inv) (p24045_15 inv)
private def b15853_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 15853 19 w70 w183) (Row314RegisteredPathCover.Tree.branch (leaf 277997 20 w1 w419) (Row314RegisteredPathCover.Tree.branch (leaf 802285 21 w1 w173) (leaf 1850861 21 w1 w330))))
private theorem p15853_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15853 262144 :=
  cover inv provides shifted (by decide +kernel) b15853_18 15853 262144 (by decide +kernel)
private def b146925_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 146925 21 w1 w326) (Row314RegisteredPathCover.Tree.branch (leaf 1195501 22 w1 w276) (leaf 3292653 22 w1 w393))) (leaf 671213 20 w70 w178)) (leaf 409069 19 w1 w357))
private theorem p146925_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 146925 262144 :=
  cover inv provides shifted (by decide +kernel) b146925_18 146925 262144 (by decide +kernel)
private theorem p15853_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15853 131072 :=
  halves 15853 131072 (p15853_18 inv) (p146925_18 inv)
private def b81389_17 : Row314RegisteredPathCover.Tree Slot := (leaf 81389 17 w1 w212)
private theorem p81389_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 81389 131072 :=
  cover inv provides shifted (by decide +kernel) b81389_17 81389 131072 (by decide +kernel)
private theorem p15853_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15853 65536 :=
  halves 15853 65536 (p15853_17 inv) (p81389_17 inv)
private def b48621_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 48621 18 w1 w173) (Row314RegisteredPathCover.Tree.branch (leaf 179693 19 w70 w136) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 441837 21 w104 w413) (Row314RegisteredPathCover.Tree.branch (leaf 1490413 22 w1 w310) (Row314RegisteredPathCover.Tree.branch (leaf 3587565 23 w104 w505) (leaf 7781869 23 w1 w347)))) (leaf 966125 20 w104 w186)))) (leaf 114157 17 w70 w183))
private theorem p48621_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48621 65536 :=
  cover inv provides shifted (by decide +kernel) b48621_16 48621 65536 (by decide +kernel)
private theorem p15853_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15853 32768 :=
  halves 15853 32768 (p15853_16 inv) (p48621_16 inv)
private def b32237_16 : Row314RegisteredPathCover.Tree Slot := (leaf 32237 16 w70 w183)
private theorem p32237_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32237 65536 :=
  cover inv provides shifted (by decide +kernel) b32237_16 32237 65536 (by decide +kernel)
private def b65005_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 65005 18 w1 w159) (leaf 196077 18 w70 w159))
private theorem p65005_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 65005 131072 :=
  cover inv provides shifted (by decide +kernel) b65005_17 65005 131072 (by decide +kernel)
private def b130541_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 130541 20 w1 w302) (leaf 654829 20 w70 w302)) (Row314RegisteredPathCover.Tree.branch (leaf 392685 20 w70 w429) (Row314RegisteredPathCover.Tree.branch (leaf 916973 21 w1 w302) (leaf 1965549 21 w70 w302)))) (Row314RegisteredPathCover.Tree.branch (leaf 261613 19 w70 w302) (leaf 523757 19 w1 w302)))
private theorem p130541_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 130541 131072 :=
  cover inv provides shifted (by decide +kernel) b130541_17 130541 131072 (by decide +kernel)
private theorem p65005_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 65005 65536 :=
  halves 65005 65536 (p65005_17 inv) (p130541_17 inv)
private theorem p32237_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32237 32768 :=
  halves 32237 32768 (p32237_16 inv) (p65005_16 inv)
private theorem p15853_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15853 16384 :=
  halves 15853 16384 (p15853_15 inv) (p32237_15 inv)
private theorem p7661_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7661 8192 :=
  halves 7661 8192 (p7661_14 inv) (p15853_14 inv)
private theorem p3565_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3565 4096 :=
  halves 3565 4096 (p3565_13 inv) (p7661_13 inv)
private theorem p1517_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1517 2048 :=
  halves 1517 2048 (p1517_12 inv) (p3565_12 inv)
private theorem p493_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 493 1024 :=
  halves 493 1024 (p493_11 inv) (p1517_11 inv)
private def b1005_12 : Row314RegisteredPathCover.Tree Slot := (leaf 1005 12 w1 w80)
private theorem p1005_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1005 4096 :=
  cover inv provides shifted (by decide +kernel) b1005_12 1005 4096 (by decide +kernel)
private def b3053_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3053 15 w1 w224) (leaf 19437 15 w1 w41)) (leaf 11245 14 w1 w180)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7149 15 w1 w180) (Row314RegisteredPathCover.Tree.branch (leaf 23533 16 w1 w279) (leaf 56301 16 w237 w183))) (Row314RegisteredPathCover.Tree.branch (leaf 15341 15 w78 w91) (leaf 31725 15 w237 w183))))
private theorem p3053_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3053 4096 :=
  cover inv provides shifted (by decide +kernel) b3053_12 3053 4096 (by decide +kernel)
private theorem p1005_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1005 2048 :=
  halves 1005 2048 (p1005_12 inv) (p3053_12 inv)
private def b2029_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2029 15 w1 w136) (leaf 18413 15 w1 w80)) (Row314RegisteredPathCover.Tree.branch (leaf 10221 15 w70 w91) (Row314RegisteredPathCover.Tree.branch (leaf 26605 16 w1 w80) (leaf 59373 16 w1 w136)))) (Row314RegisteredPathCover.Tree.branch (leaf 6125 14 w1 w80) (leaf 14317 14 w1 w7)))
private theorem p2029_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2029 4096 :=
  cover inv provides shifted (by decide +kernel) b2029_12 2029 4096 (by decide +kernel)
private def b4077_13 : Row314RegisteredPathCover.Tree Slot := (leaf 4077 13 w1 w80)
private theorem p4077_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4077 8192 :=
  cover inv provides shifted (by decide +kernel) b4077_13 4077 8192 (by decide +kernel)
private def b8173_16 : Row314RegisteredPathCover.Tree Slot := (leaf 8173 16 w1 w183)
private theorem p8173_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8173 65536 :=
  cover inv provides shifted (by decide +kernel) b8173_16 8173 65536 (by decide +kernel)
private def b40941_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 40941 19 w1 w165) (leaf 303085 19 w1 w379)) (leaf 172013 18 w1 w233))
private theorem p40941_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40941 131072 :=
  cover inv provides shifted (by decide +kernel) b40941_17 40941 131072 (by decide +kernel)
private def b106477_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 106477 21 w1 w392) (leaf 1155053 21 w1 w362)) (Row314RegisteredPathCover.Tree.branch (leaf 630765 21 w1 w299) (Row314RegisteredPathCover.Tree.branch (leaf 1679341 22 w1 w362) (leaf 3776493 22 w1 w392)))) (Row314RegisteredPathCover.Tree.branch (leaf 368621 20 w1 w362) (leaf 892909 20 w1 w392))) (leaf 237549 18 w1 w165))
private theorem p106477_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 106477 131072 :=
  cover inv provides shifted (by decide +kernel) b106477_17 106477 131072 (by decide +kernel)
private theorem p40941_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40941 65536 :=
  halves 40941 65536 (p40941_17 inv) (p106477_17 inv)
private theorem p8173_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8173 32768 :=
  halves 8173 32768 (p8173_16 inv) (p40941_16 inv)
private def b24557_15 : Row314RegisteredPathCover.Tree Slot := (leaf 24557 15 w1 w154)
private theorem p24557_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24557 32768 :=
  cover inv provides shifted (by decide +kernel) b24557_15 24557 32768 (by decide +kernel)
private theorem p8173_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8173 16384 :=
  halves 8173 16384 (p8173_15 inv) (p24557_15 inv)
private def b16365_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 16365 15 w1 w183) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 32749 18 w70 w109) (Row314RegisteredPathCover.Tree.branch (leaf 163821 19 w1 w80) (leaf 425965 19 w1 w174))) (leaf 98285 17 w331 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 65517 17 w78 w274) (leaf 131053 17 w1 w174))))
private theorem p16365_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16365 16384 :=
  cover inv provides shifted (by decide +kernel) b16365_14 16365 16384 (by decide +kernel)
private theorem p8173_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8173 8192 :=
  halves 8173 8192 (p8173_14 inv) (p16365_14 inv)
private theorem p4077_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4077 4096 :=
  halves 4077 4096 (p4077_13 inv) (p8173_13 inv)
private theorem p2029_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2029 2048 :=
  halves 2029 2048 (p2029_12 inv) (p4077_12 inv)
private theorem p1005_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1005 1024 :=
  halves 1005 1024 (p1005_11 inv) (p2029_11 inv)
private theorem p493_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 493 512 :=
  halves 493 512 (p493_10 inv) (p1005_10 inv)
private theorem p237_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 237 256 :=
  halves 237 256 (p237_9 inv) (p493_9 inv)
private theorem p109_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 109 128 :=
  halves 109 128 (p109_8 inv) (p237_8 inv)
private theorem p45_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 45 64 :=
  halves 45 64 (p45_7 inv) (p109_7 inv)
private theorem p13_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 32 :=
  halves 13 32 (p13_6 inv) (p45_6 inv)
private def b29_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29 9 w1 w56) (leaf 285 9 w1 w41)) (Row314RegisteredPathCover.Tree.branch (leaf 157 9 w1 w59) (Row314RegisteredPathCover.Tree.branch (leaf 413 10 w1 w41) (leaf 925 10 w1 w56))))
private theorem p29_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29 128 :=
  cover inv provides shifted (by decide +kernel) b29_7 29 128 (by decide +kernel)
private def b93_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 93 8 w1 w41) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 221 10 w1 w83) (leaf 733 10 w1 w93)) (leaf 477 9 w1 w75)))
private theorem p93_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 93 128 :=
  cover inv provides shifted (by decide +kernel) b93_7 93 128 (by decide +kernel)
private theorem p29_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29 64 :=
  halves 29 64 (p29_7 inv) (p93_7 inv)
private def b61_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 61 10 w78 w56) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 573 12 w1 w107) (leaf 2621 12 w1 w56)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1597 13 w1 w107) (leaf 5693 13 w1 w56)) (Row314RegisteredPathCover.Tree.branch (leaf 3645 13 w1 w165) (Row314RegisteredPathCover.Tree.branch (leaf 7741 14 w1 w107) (leaf 15933 14 w1 w56))))))
private theorem p61_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61 512 :=
  cover inv provides shifted (by decide +kernel) b61_9 61 512 (by decide +kernel)
private def b317_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 317 14 w70 w56) (leaf 8509 14 w70 w106)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 4413 15 w70 w106) (leaf 20797 15 w1 w253)) (leaf 12605 14 w5 w106))) (Row314RegisteredPathCover.Tree.branch (leaf 2365 13 w70 w56) (leaf 6461 13 w1 w180)))
private theorem p317_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 317 2048 :=
  cover inv provides shifted (by decide +kernel) b317_11 317 2048 (by decide +kernel)
private def b1341_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1341 13 w1 w106) (leaf 5437 13 w1 w177)) (leaf 3389 12 w78 w56))
private theorem p1341_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1341 2048 :=
  cover inv provides shifted (by decide +kernel) b1341_11 1341 2048 (by decide +kernel)
private theorem p317_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 317 1024 :=
  halves 317 1024 (p317_11 inv) (p1341_11 inv)
private def b829_11 : Row314RegisteredPathCover.Tree Slot := (leaf 829 11 w78 w56)
private theorem p829_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 829 2048 :=
  cover inv provides shifted (by decide +kernel) b829_11 829 2048 (by decide +kernel)
private def b1853_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1853 15 w1 w155) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 18237 17 w1 w309) (leaf 83773 17 w1 w310)) (leaf 51005 16 w1 w143)))
private theorem p1853_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1853 16384 :=
  cover inv provides shifted (by decide +kernel) b1853_14 1853 16384 (by decide +kernel)
private def b10045_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 10045 18 w1 w338) (Row314RegisteredPathCover.Tree.branch (leaf 141117 19 w1 w93) (leaf 403261 19 w70 w371))) (leaf 75581 17 w1 w174)) (leaf 42813 16 w1 w295)) (leaf 26429 15 w1 w246))
private theorem p10045_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 10045 16384 :=
  cover inv provides shifted (by decide +kernel) b10045_14 10045 16384 (by decide +kernel)
private theorem p1853_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1853 8192 :=
  halves 1853 8192 (p1853_14 inv) (p10045_14 inv)
private def b5949_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5949 18 w1 w337) (leaf 137021 18 w1 w161)) (leaf 71485 17 w141 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 38717 17 w1 w161) (leaf 104253 17 w1 w15))) (leaf 22333 15 w78 w106))
private theorem p5949_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5949 16384 :=
  cover inv provides shifted (by decide +kernel) b5949_14 5949 16384 (by decide +kernel)
private def b14141_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 14141 17 w1 w165) (leaf 79677 17 w1 w106)) (leaf 46909 16 w260 w51)) (leaf 30525 15 w1 w161))
private theorem p14141_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14141 16384 :=
  cover inv provides shifted (by decide +kernel) b14141_14 14141 16384 (by decide +kernel)
private theorem p5949_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5949 8192 :=
  halves 5949 8192 (p5949_14 inv) (p14141_14 inv)
private theorem p1853_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1853 4096 :=
  halves 1853 4096 (p1853_13 inv) (p5949_13 inv)
private def b3901_13 : Row314RegisteredPathCover.Tree Slot := (leaf 3901 13 w1 w167)
private theorem p3901_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3901 8192 :=
  cover inv provides shifted (by decide +kernel) b3901_13 3901 8192 (by decide +kernel)
private def b7997_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7997 17 w1 w130) (leaf 73533 17 w1 w327))
private theorem p7997_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7997 65536 :=
  cover inv provides shifted (by decide +kernel) b7997_16 7997 65536 (by decide +kernel)
private def b40765_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 40765 18 w1 w130) (leaf 171837 18 w1 w327)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 106301 19 w382 w255) (Row314RegisteredPathCover.Tree.branch (leaf 368445 20 w1 w130) (leaf 892733 20 w1 w327))) (Row314RegisteredPathCover.Tree.branch (leaf 237373 19 w1 w130) (leaf 499517 19 w1 w327))))
private theorem p40765_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 40765 65536 :=
  cover inv provides shifted (by decide +kernel) b40765_16 40765 65536 (by decide +kernel)
private theorem p7997_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7997 32768 :=
  halves 7997 32768 (p7997_16 inv) (p40765_16 inv)
private def b24381_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 24381 20 w1 w410) (leaf 548669 20 w1 w165)) (leaf 286525 19 w1 w143)) (leaf 155453 18 w1 w295)) (leaf 89917 17 w1 w330)) (leaf 57149 16 w1 w266))
private theorem p24381_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 24381 32768 :=
  cover inv provides shifted (by decide +kernel) b24381_15 24381 32768 (by decide +kernel)
private theorem p7997_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7997 16384 :=
  halves 7997 16384 (p7997_15 inv) (p24381_15 inv)
private def b16189_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 16189 16 w1 w229) (Row314RegisteredPathCover.Tree.branch (leaf 48957 17 w1 w101) (leaf 114493 17 w133 w51))) (leaf 32573 15 w1 w266))
private theorem p16189_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16189 16384 :=
  cover inv provides shifted (by decide +kernel) b16189_14 16189 16384 (by decide +kernel)
private theorem p7997_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7997 8192 :=
  halves 7997 8192 (p7997_14 inv) (p16189_14 inv)
private theorem p3901_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3901 4096 :=
  halves 3901 4096 (p3901_13 inv) (p7997_13 inv)
private theorem p1853_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1853 2048 :=
  halves 1853 2048 (p1853_12 inv) (p3901_12 inv)
private theorem p829_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 829 1024 :=
  halves 829 1024 (p829_11 inv) (p1853_11 inv)
private theorem p317_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 317 512 :=
  halves 317 512 (p317_10 inv) (p829_10 inv)
private theorem p61_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61 256 :=
  halves 61 256 (p61_9 inv) (p317_9 inv)
private def b189_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 189 14 w1 w184) (Row314RegisteredPathCover.Tree.branch (leaf 8381 15 w50 w76) (Row314RegisteredPathCover.Tree.branch (leaf 24765 16 w1 w283) (leaf 57533 16 w78 w51))))
private theorem p189_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189 8192 :=
  cover inv provides shifted (by decide +kernel) b189_13 189 8192 (by decide +kernel)
private def b4285_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 4285 15 w1 w103) (leaf 20669 15 w1 w184))
private theorem p4285_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4285 16384 :=
  cover inv provides shifted (by decide +kernel) b4285_14 4285 16384 (by decide +kernel)
private def b12477_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12477 16 w1 w184) (leaf 45245 16 w1 w15)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 28861 17 w1 w184) (leaf 94397 17 w1 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 61629 17 w133 w51) (Row314RegisteredPathCover.Tree.branch (leaf 127165 18 w1 w15) (leaf 258237 18 w1 w184)))))
private theorem p12477_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12477 16384 :=
  cover inv provides shifted (by decide +kernel) b12477_14 12477 16384 (by decide +kernel)
private theorem p4285_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4285 8192 :=
  halves 4285 8192 (p4285_14 inv) (p12477_14 inv)
private theorem p189_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189 4096 :=
  halves 189 4096 (p189_13 inv) (p4285_13 inv)
private def b2237_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 2237 13 w1 w59) (Row314RegisteredPathCover.Tree.branch (leaf 6333 14 w1 w107) (leaf 14525 14 w1 w183)))
private theorem p2237_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2237 4096 :=
  cover inv provides shifted (by decide +kernel) b2237_12 2237 4096 (by decide +kernel)
private theorem p189_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189 2048 :=
  halves 189 2048 (p189_12 inv) (p2237_12 inv)
private def b1213_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1213 12 w1 w130) (Row314RegisteredPathCover.Tree.branch (leaf 3261 13 w1 w103) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7357 15 w1 w154) (Row314RegisteredPathCover.Tree.branch (leaf 23741 16 w1 w181) (Row314RegisteredPathCover.Tree.branch (leaf 56509 17 w1 w107) (leaf 122045 17 w1 w183)))) (leaf 15549 14 w1 w167))))
private theorem p1213_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1213 2048 :=
  cover inv provides shifted (by decide +kernel) b1213_11 1213 2048 (by decide +kernel)
private theorem p189_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189 1024 :=
  halves 189 1024 (p189_11 inv) (p1213_11 inv)
private def b701_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 701 15 w1 w217) (Row314RegisteredPathCover.Tree.branch (leaf 17085 16 w1 w258) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 49853 18 w1 w118) (leaf 180925 18 w1 w358)) (leaf 115389 17 w1 w267)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8893 16 w1 w272) (leaf 41661 16 w1 w118)) (leaf 25277 15 w1 w258)))
private theorem p701_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 701 8192 :=
  cover inv provides shifted (by decide +kernel) b701_13 701 8192 (by decide +kernel)
private def b4797_14 : Row314RegisteredPathCover.Tree Slot := (leaf 4797 14 w1 w174)
private theorem p4797_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4797 16384 :=
  cover inv provides shifted (by decide +kernel) b4797_14 4797 16384 (by decide +kernel)
private def b12989_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12989 17 w260 w255) (Row314RegisteredPathCover.Tree.branch (leaf 78525 18 w260 w227) (leaf 209597 18 w78 w76))) (leaf 45757 16 w260 w195))
private theorem p12989_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12989 32768 :=
  cover inv provides shifted (by decide +kernel) b12989_15 12989 32768 (by decide +kernel)
private def b29373_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 29373 20 w1 w159) (leaf 553661 20 w1 w207)) (leaf 291517 19 w260 w37)) (leaf 160445 18 w78 w195)) (Row314RegisteredPathCover.Tree.branch (leaf 94909 18 w1 w255) (leaf 225981 18 w1 w207))) (leaf 62141 16 w260 w255))
private theorem p29373_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29373 32768 :=
  cover inv provides shifted (by decide +kernel) b29373_15 29373 32768 (by decide +kernel)
private theorem p12989_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12989 16384 :=
  halves 12989 16384 (p12989_15 inv) (p29373_15 inv)
private theorem p4797_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4797 8192 :=
  halves 4797 8192 (p4797_14 inv) (p12989_14 inv)
private theorem p701_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 701 4096 :=
  halves 701 4096 (p701_13 inv) (p4797_13 inv)
private def b2749_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2749 14 w1 w118) (leaf 10941 14 w1 w209)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6845 15 w1 w118) (leaf 23229 15 w1 w255)) (Row314RegisteredPathCover.Tree.branch (leaf 15037 15 w78 w186) (Row314RegisteredPathCover.Tree.branch (leaf 31421 16 w1 w118) (leaf 64189 16 w1 w255)))))
private theorem p2749_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2749 4096 :=
  cover inv provides shifted (by decide +kernel) b2749_12 2749 4096 (by decide +kernel)
private theorem p701_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 701 2048 :=
  halves 701 2048 (p701_12 inv) (p2749_12 inv)
private def b1725_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1725 16 w1 w267) (Row314RegisteredPathCover.Tree.branch (leaf 34493 17 w1 w41) (leaf 100029 17 w1 w305))) (leaf 18109 15 w1 w143)) (leaf 9917 14 w1 w177))
private theorem p1725_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1725 8192 :=
  cover inv provides shifted (by decide +kernel) b1725_13 1725 8192 (by decide +kernel)
private def b5821_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5821 15 w1 w177) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 22205 17 w1 w204) (leaf 87741 17 w1 w258)) (leaf 54973 16 w1 w145))) (leaf 14013 14 w1 w165))
private theorem p5821_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5821 8192 :=
  cover inv provides shifted (by decide +kernel) b5821_13 5821 8192 (by decide +kernel)
private theorem p1725_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1725 4096 :=
  halves 1725 4096 (p1725_13 inv) (p5821_13 inv)
private def b3773_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3773 12 w1 w154)
private theorem p3773_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3773 4096 :=
  cover inv provides shifted (by decide +kernel) b3773_12 3773 4096 (by decide +kernel)
private theorem p1725_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1725 2048 :=
  halves 1725 2048 (p1725_12 inv) (p3773_12 inv)
private theorem p701_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 701 1024 :=
  halves 701 1024 (p701_11 inv) (p1725_11 inv)
private theorem p189_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189 512 :=
  halves 189 512 (p189_10 inv) (p701_10 inv)
private def b445_11 : Row314RegisteredPathCover.Tree Slot := (leaf 445 11 w1 w103)
private theorem p445_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445 2048 :=
  cover inv provides shifted (by decide +kernel) b445_11 445 2048 (by decide +kernel)
private def b1469_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1469 17 w1 w305) (leaf 67005 17 w1 w323)) (leaf 34237 16 w1 w283))
private theorem p1469_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1469 32768 :=
  cover inv provides shifted (by decide +kernel) b1469_15 1469 32768 (by decide +kernel)
private def b17853_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 17853 16 w1 w280) (Row314RegisteredPathCover.Tree.branch (leaf 50621 17 w1 w283) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 116157 19 w141 w134) (leaf 378301 19 w141 w294)) (Row314RegisteredPathCover.Tree.branch (leaf 247229 19 w1 w317) (leaf 509373 19 w1 w258)))))
private theorem p17853_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17853 32768 :=
  cover inv provides shifted (by decide +kernel) b17853_15 17853 32768 (by decide +kernel)
private theorem p1469_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1469 16384 :=
  halves 1469 16384 (p1469_15 inv) (p17853_15 inv)
private def b9661_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9661 17 w1 w246) (leaf 75197 17 w1 w159)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 42429 18 w1 w246) (leaf 173501 18 w1 w159)) (leaf 107965 17 w141 w307)))
private theorem p9661_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9661 32768 :=
  cover inv provides shifted (by decide +kernel) b9661_15 9661 32768 (by decide +kernel)
private def b26045_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 26045 16 w1 w246) (Row314RegisteredPathCover.Tree.branch (leaf 58813 17 w1 w177) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 124349 19 w1 w207) (Row314RegisteredPathCover.Tree.branch (leaf 386493 20 w1 w428) (leaf 910781 20 w1 w258))) (leaf 255421 18 w1 w34))))
private theorem p26045_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 26045 32768 :=
  cover inv provides shifted (by decide +kernel) b26045_15 26045 32768 (by decide +kernel)
private theorem p9661_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9661 16384 :=
  halves 9661 16384 (p9661_15 inv) (p26045_15 inv)
private theorem p1469_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1469 8192 :=
  halves 1469 8192 (p1469_14 inv) (p9661_14 inv)
private def b5565_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 5565 15 w78 w186) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 21949 17 w141 w15) (leaf 87485 17 w1 w15)) (Row314RegisteredPathCover.Tree.branch (leaf 54717 17 w141 w321) (leaf 120253 17 w78 w307))))
private theorem p5565_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5565 16384 :=
  cover inv provides shifted (by decide +kernel) b5565_14 5565 16384 (by decide +kernel)
private def b13757_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13757 15 w141 w227) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30141 17 w141 w159) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 95677 19 w72 w195) (leaf 357821 19 w1 w143)) (leaf 226749 18 w1 w155))) (Row314RegisteredPathCover.Tree.branch (leaf 62909 17 w1 w134) (leaf 128445 17 w1 w155))))
private theorem p13757_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13757 16384 :=
  cover inv provides shifted (by decide +kernel) b13757_14 13757 16384 (by decide +kernel)
private theorem p5565_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5565 8192 :=
  halves 5565 8192 (p5565_14 inv) (p13757_14 inv)
private theorem p1469_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1469 4096 :=
  halves 1469 4096 (p1469_13 inv) (p5565_13 inv)
private def b3517_16 : Row314RegisteredPathCover.Tree Slot := (leaf 3517 16 w78 w51)
private theorem p3517_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3517 65536 :=
  cover inv provides shifted (by decide +kernel) b3517_16 3517 65536 (by decide +kernel)
private def b36285_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 36285 20 w70 w173) (leaf 560573 20 w1 w266)) (leaf 298429 19 w1 w248)) (leaf 167357 18 w1 w167))
private theorem p36285_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36285 131072 :=
  cover inv provides shifted (by decide +kernel) b36285_17 36285 131072 (by decide +kernel)
private def b101821_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 101821 19 w1 w381) (Row314RegisteredPathCover.Tree.branch (leaf 363965 20 w1 w154) (Row314RegisteredPathCover.Tree.branch (leaf 888253 21 w70 w308) (Row314RegisteredPathCover.Tree.branch (leaf 1936829 22 w383 w76) (leaf 4033981 22 w70 w159)))))
private theorem p101821_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 101821 262144 :=
  cover inv provides shifted (by decide +kernel) b101821_18 101821 262144 (by decide +kernel)
private def b232893_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 232893 20 w78 w18) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 757181 23 w1 w499) (leaf 4951485 23 w1 w482)) (Row314RegisteredPathCover.Tree.branch (leaf 2854333 23 w1 w416) (Row314RegisteredPathCover.Tree.branch (leaf 7048637 24 w1 w499) (leaf 15437245 24 w1 w482)))) (Row314RegisteredPathCover.Tree.branch (leaf 1805757 22 w1 w482) (leaf 3902909 22 w1 w113))))
private theorem p232893_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 232893 524288 :=
  cover inv provides shifted (by decide +kernel) b232893_19 232893 524288 (by decide +kernel)
private def b495037_19 : Row314RegisteredPathCover.Tree Slot := (leaf 495037 19 w1 w154)
private theorem p495037_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 495037 524288 :=
  cover inv provides shifted (by decide +kernel) b495037_19 495037 524288 (by decide +kernel)
private theorem p232893_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 232893 262144 :=
  halves 232893 262144 (p232893_19 inv) (p495037_19 inv)
private theorem p101821_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 101821 131072 :=
  halves 101821 131072 (p101821_18 inv) (p232893_18 inv)
private theorem p36285_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 36285 65536 :=
  halves 36285 65536 (p36285_17 inv) (p101821_17 inv)
private theorem p3517_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3517 32768 :=
  halves 3517 32768 (p3517_16 inv) (p36285_16 inv)
private def b19901_15 : Row314RegisteredPathCover.Tree Slot := (leaf 19901 15 w1 w113)
private theorem p19901_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19901 32768 :=
  cover inv provides shifted (by decide +kernel) b19901_15 19901 32768 (by decide +kernel)
private theorem p3517_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3517 16384 :=
  halves 3517 16384 (p3517_15 inv) (p19901_15 inv)
private def b11709_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 11709 16 w141 w18) (leaf 44477 16 w1 w113)) (leaf 28093 15 w141 w51))
private theorem p11709_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11709 16384 :=
  cover inv provides shifted (by decide +kernel) b11709_14 11709 16384 (by decide +kernel)
private theorem p3517_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3517 8192 :=
  halves 3517 8192 (p3517_14 inv) (p11709_14 inv)
private def b7613_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7613 20 w1 w280) (leaf 531901 20 w1 w433)) (leaf 269757 19 w1 w283)) (leaf 138685 18 w1 w246)) (leaf 73149 17 w1 w59)) (leaf 40381 16 w1 w289)) (leaf 23997 15 w1 w257))
private theorem p7613_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7613 16384 :=
  cover inv provides shifted (by decide +kernel) b7613_14 7613 16384 (by decide +kernel)
private def b15805_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15805 18 w141 w18) (leaf 146877 18 w1 w154)) (leaf 81341 17 w141 w51)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 48573 19 w1 w177) (leaf 310717 19 w70 w395)) (leaf 179645 18 w141 w51)) (leaf 114109 17 w1 w154)))
private theorem p15805_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15805 32768 :=
  cover inv provides shifted (by decide +kernel) b15805_15 15805 32768 (by decide +kernel)
private def b32189_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 32189 18 w341 w342) (leaf 163261 18 w70 w186)) (Row314RegisteredPathCover.Tree.branch (leaf 97725 18 w1 w107) (leaf 228797 18 w1 w173))) (leaf 64957 16 w1 w154))
private theorem p32189_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 32189 32768 :=
  cover inv provides shifted (by decide +kernel) b32189_15 32189 32768 (by decide +kernel)
private theorem p15805_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15805 16384 :=
  halves 15805 16384 (p15805_15 inv) (p32189_15 inv)
private theorem p7613_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7613 8192 :=
  halves 7613 8192 (p7613_14 inv) (p15805_14 inv)
private theorem p3517_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3517 4096 :=
  halves 3517 4096 (p3517_13 inv) (p7613_13 inv)
private theorem p1469_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1469 2048 :=
  halves 1469 2048 (p1469_12 inv) (p3517_12 inv)
private theorem p445_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445 1024 :=
  halves 445 1024 (p445_11 inv) (p1469_11 inv)
private def b957_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 957 17 w1 w167) (Row314RegisteredPathCover.Tree.branch (leaf 66493 18 w1 w154) (Row314RegisteredPathCover.Tree.branch (leaf 197565 19 w78 w18) (Row314RegisteredPathCover.Tree.branch (leaf 459709 20 w78 w398) (Row314RegisteredPathCover.Tree.branch (leaf 983997 21 w1 w155) (leaf 2032573 21 w1 w173)))))) (Row314RegisteredPathCover.Tree.branch (leaf 33725 17 w1 w154) (leaf 99261 17 w141 w76)))
private theorem p957_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 957 32768 :=
  cover inv provides shifted (by decide +kernel) b957_15 957 32768 (by decide +kernel)
private def b17341_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17341 18 w1 w339) (Row314RegisteredPathCover.Tree.branch (leaf 148413 19 w78 w155) (leaf 410557 19 w1 w357))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 82877 19 w1 w184) (leaf 345021 19 w78 w387)) (leaf 213949 18 w78 w155))) (leaf 50109 16 w1 w300))
private theorem p17341_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17341 32768 :=
  cover inv provides shifted (by decide +kernel) b17341_15 17341 32768 (by decide +kernel)
private theorem p957_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 957 16384 :=
  halves 957 16384 (p957_15 inv) (p17341_15 inv)
private def b9149_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9149 16 w141 w274) (leaf 41917 16 w78 w294)) (Row314RegisteredPathCover.Tree.branch (leaf 25533 16 w1 w286) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 58301 18 w1 w56) (leaf 189373 18 w1 w204)) (leaf 123837 17 w141 w274))))
private theorem p9149_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9149 16384 :=
  cover inv provides shifted (by decide +kernel) b9149_14 9149 16384 (by decide +kernel)
private theorem p957_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 957 8192 :=
  halves 957 8192 (p957_14 inv) (p9149_14 inv)
private def b5053_16 : Row314RegisteredPathCover.Tree Slot := (leaf 5053 16 w1 w80)
private theorem p5053_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5053 65536 :=
  cover inv provides shifted (by decide +kernel) b5053_16 5053 65536 (by decide +kernel)
private def b37821_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 37821 19 w374 w183) (leaf 299965 19 w1 w257)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 168893 21 w383 w449) (Row314RegisteredPathCover.Tree.branch (leaf 1217469 22 w1 w80) (leaf 3314621 22 w1 w449))) (leaf 693181 20 w1 w364)) (leaf 431037 19 w78 w7)))
private theorem p37821_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37821 131072 :=
  cover inv provides shifted (by decide +kernel) b37821_17 37821 131072 (by decide +kernel)
private def b103357_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 103357 18 w78 w7) (Row314RegisteredPathCover.Tree.branch (leaf 234429 19 w78 w391) (leaf 496573 19 w78 w80)))
private theorem p103357_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 103357 131072 :=
  cover inv provides shifted (by decide +kernel) b103357_17 103357 131072 (by decide +kernel)
private theorem p37821_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 37821 65536 :=
  halves 37821 65536 (p37821_17 inv) (p103357_17 inv)
private theorem p5053_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5053 32768 :=
  halves 5053 32768 (p5053_16 inv) (p37821_16 inv)
private def b21437_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 21437 17 w78 w173) (leaf 86973 17 w1 w80))
private theorem p21437_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21437 65536 :=
  cover inv provides shifted (by decide +kernel) b21437_16 21437 65536 (by decide +kernel)
private def b54205_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 54205 18 w78 w173) (leaf 185277 18 w1 w80)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 119741 19 w78 w316) (Row314RegisteredPathCover.Tree.branch (leaf 381885 20 w1 w80) (leaf 906173 20 w78 w173))) (Row314RegisteredPathCover.Tree.branch (leaf 250813 19 w163 w195) (leaf 512957 19 w1 w80))))
private theorem p54205_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 54205 65536 :=
  cover inv provides shifted (by decide +kernel) b54205_16 54205 65536 (by decide +kernel)
private theorem p21437_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 21437 32768 :=
  halves 21437 32768 (p21437_16 inv) (p54205_16 inv)
private theorem p5053_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5053 16384 :=
  halves 5053 16384 (p5053_15 inv) (p21437_15 inv)
private def b13245_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 13245 17 w1 w167) (leaf 78781 17 w175 w18))
private theorem p13245_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13245 65536 :=
  cover inv provides shifted (by decide +kernel) b13245_16 13245 65536 (by decide +kernel)
private def b46013_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 46013 20 w1 w165) (leaf 570301 20 w141 w159)) (Row314RegisteredPathCover.Tree.branch (leaf 308157 20 w141 w294) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 832445 22 w68 w51) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2929597 24 w1 w160) (leaf 11318205 24 w68 w421)) (leaf 7123901 23 w1 w510))) (leaf 1881021 21 w1 w165))))
private theorem p46013_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 46013 262144 :=
  cover inv provides shifted (by decide +kernel) b46013_18 46013 262144 (by decide +kernel)
private def b177085_18 : Row314RegisteredPathCover.Tree Slot := (leaf 177085 18 w1 w167)
private theorem p177085_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 177085 262144 :=
  cover inv provides shifted (by decide +kernel) b177085_18 177085 262144 (by decide +kernel)
private theorem p46013_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 46013 131072 :=
  halves 46013 131072 (p46013_18 inv) (p177085_18 inv)
private def b111549_17 : Row314RegisteredPathCover.Tree Slot := (leaf 111549 17 w141 w183)
private theorem p111549_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 111549 131072 :=
  cover inv provides shifted (by decide +kernel) b111549_17 111549 131072 (by decide +kernel)
private theorem p46013_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 46013 65536 :=
  halves 46013 65536 (p46013_17 inv) (p111549_17 inv)
private theorem p13245_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13245 32768 :=
  halves 13245 32768 (p13245_16 inv) (p46013_16 inv)
private def b29629_16 : Row314RegisteredPathCover.Tree Slot := (leaf 29629 16 w141 w173)
private theorem p29629_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29629 65536 :=
  cover inv provides shifted (by decide +kernel) b29629_16 29629 65536 (by decide +kernel)
private def b62397_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 62397 19 w141 w113) (leaf 324541 19 w260 w51)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 193469 20 w260 w51) (Row314RegisteredPathCover.Tree.branch (leaf 717757 21 w1 w134) (leaf 1766333 21 w1 w442))) (leaf 455613 19 w1 w364)))
private theorem p62397_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62397 131072 :=
  cover inv provides shifted (by decide +kernel) b62397_17 62397 131072 (by decide +kernel)
private def b127933_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 127933 20 w141 w321) (Row314RegisteredPathCover.Tree.branch (leaf 652221 21 w141 w80) (leaf 1700797 21 w1 w80))) (Row314RegisteredPathCover.Tree.branch (leaf 390077 20 w1 w80) (leaf 914365 20 w141 w80)))
private theorem p127933_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127933 262144 :=
  cover inv provides shifted (by decide +kernel) b127933_18 127933 262144 (by decide +kernel)
private def b259005_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 259005 22 w141 w227) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2356157 24 w1 w364) (leaf 10744765 24 w1 w134)) (leaf 6550461 23 w1 w314))) (leaf 1307581 21 w1 w59)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 783293 22 w1 w59) (leaf 2880445 22 w1 w80)) (leaf 1831869 21 w141 w227)))
private theorem p259005_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 259005 524288 :=
  cover inv provides shifted (by decide +kernel) b259005_19 259005 524288 (by decide +kernel)
private def b521149_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 521149 21 w1 w134) (leaf 1569725 21 w1 w364)) (leaf 1045437 20 w1 w59))
private theorem p521149_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 521149 524288 :=
  cover inv provides shifted (by decide +kernel) b521149_19 521149 524288 (by decide +kernel)
private theorem p259005_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 259005 262144 :=
  halves 259005 262144 (p259005_19 inv) (p521149_19 inv)
private theorem p127933_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127933 131072 :=
  halves 127933 131072 (p127933_18 inv) (p259005_18 inv)
private theorem p62397_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 62397 65536 :=
  halves 62397 65536 (p62397_17 inv) (p127933_17 inv)
private theorem p29629_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29629 32768 :=
  halves 29629 32768 (p29629_16 inv) (p62397_16 inv)
private theorem p13245_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13245 16384 :=
  halves 13245 16384 (p13245_15 inv) (p29629_15 inv)
private theorem p5053_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5053 8192 :=
  halves 5053 8192 (p5053_14 inv) (p13245_14 inv)
private theorem p957_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 957 4096 :=
  halves 957 4096 (p957_13 inv) (p5053_13 inv)
private def b3005_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3005 12 w1 w103)
private theorem p3005_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3005 4096 :=
  cover inv provides shifted (by decide +kernel) b3005_12 3005 4096 (by decide +kernel)
private theorem p957_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 957 2048 :=
  halves 957 2048 (p957_12 inv) (p3005_12 inv)
private def b1981_13 : Row314RegisteredPathCover.Tree Slot := (leaf 1981 13 w1 w103)
private theorem p1981_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1981 8192 :=
  cover inv provides shifted (by decide +kernel) b1981_13 1981 8192 (by decide +kernel)
private def b6077_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6077 16 w78 w56) (leaf 38845 16 w78 w255)) (Row314RegisteredPathCover.Tree.branch (leaf 22461 16 w1 w113) (leaf 55229 16 w70 w255)))
private theorem p6077_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6077 16384 :=
  cover inv provides shifted (by decide +kernel) b6077_14 6077 16384 (by decide +kernel)
private def b14269_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 14269 17 w1 w130) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 79805 19 w68 w183) (leaf 341949 19 w1 w255)) (leaf 210877 18 w1 w364)))
private theorem p14269_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14269 65536 :=
  cover inv provides shifted (by decide +kernel) b14269_16 14269 65536 (by decide +kernel)
private def b47037_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 47037 23 w1 w15) (leaf 4241341 23 w1 w130)) (leaf 2144189 22 w68 w486)) (Row314RegisteredPathCover.Tree.branch (leaf 1095613 22 w1 w15) (leaf 3192765 22 w1 w130))) (Row314RegisteredPathCover.Tree.branch (leaf 571325 21 w1 w15) (leaf 1619901 21 w1 w130)))
private theorem p47037_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47037 524288 :=
  cover inv provides shifted (by decide +kernel) b47037_19 47037 524288 (by decide +kernel)
private def b309181_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 309181 20 w1 w130) (leaf 833469 20 w1 w15))
private theorem p309181_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 309181 524288 :=
  cover inv provides shifted (by decide +kernel) b309181_19 309181 524288 (by decide +kernel)
private theorem p47037_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47037 262144 :=
  halves 47037 262144 (p47037_19 inv) (p309181_19 inv)
private def b178109_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 178109 19 w1 w15) (leaf 440253 19 w1 w130))
private theorem p178109_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 178109 262144 :=
  cover inv provides shifted (by decide +kernel) b178109_18 178109 262144 (by decide +kernel)
private theorem p47037_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47037 131072 :=
  halves 47037 131072 (p47037_18 inv) (p178109_18 inv)
private def b112573_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 112573 18 w1 w130) (leaf 243645 18 w1 w113))
private theorem p112573_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 112573 131072 :=
  cover inv provides shifted (by decide +kernel) b112573_17 112573 131072 (by decide +kernel)
private theorem p47037_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 47037 65536 :=
  halves 47037 65536 (p47037_17 inv) (p112573_17 inv)
private theorem p14269_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14269 32768 :=
  halves 14269 32768 (p14269_16 inv) (p47037_16 inv)
private def b30653_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 30653 18 w78 w59) (leaf 161725 18 w141 w76)) (Row314RegisteredPathCover.Tree.branch (leaf 96189 18 w1 w229) (Row314RegisteredPathCover.Tree.branch (leaf 227261 19 w1 w184) (leaf 489405 19 w1 w405)))) (leaf 63421 16 w1 w130))
private theorem p30653_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 30653 32768 :=
  cover inv provides shifted (by decide +kernel) b30653_15 30653 32768 (by decide +kernel)
private theorem p14269_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 14269 16384 :=
  halves 14269 16384 (p14269_15 inv) (p30653_15 inv)
private theorem p6077_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6077 8192 :=
  halves 6077 8192 (p6077_14 inv) (p14269_14 inv)
private theorem p1981_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1981 4096 :=
  halves 1981 4096 (p1981_13 inv) (p6077_13 inv)
private def b4029_12 : Row314RegisteredPathCover.Tree Slot := (leaf 4029 12 w78 w106)
private theorem p4029_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4029 4096 :=
  cover inv provides shifted (by decide +kernel) b4029_12 4029 4096 (by decide +kernel)
private theorem p1981_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1981 2048 :=
  halves 1981 2048 (p1981_12 inv) (p4029_12 inv)
private theorem p957_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 957 1024 :=
  halves 957 1024 (p957_11 inv) (p1981_11 inv)
private theorem p445_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 445 512 :=
  halves 445 512 (p445_10 inv) (p957_10 inv)
private theorem p189_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 189 256 :=
  halves 189 256 (p189_9 inv) (p445_9 inv)
private theorem p61_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61 128 :=
  halves 61 128 (p61_8 inv) (p189_8 inv)
private def b125_8 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 125 10 w1 w79) (leaf 637 10 w1 w41)) (leaf 381 9 w70 w56))
private theorem p125_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125 256 :=
  cover inv provides shifted (by decide +kernel) b125_8 125 256 (by decide +kernel)
private def b253_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 253 18 w1 w107) (leaf 131325 18 w1 w253)) (Row314RegisteredPathCover.Tree.branch (leaf 65789 18 w141 w18) (leaf 196861 18 w1 w361))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 33021 19 w1 w143) (leaf 295165 19 w1 w173)) (leaf 164093 18 w1 w338)) (leaf 98557 17 w1 w253)))
private theorem p253_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 32768 :=
  cover inv provides shifted (by decide +kernel) b253_15 253 32768 (by decide +kernel)
private def b16637_15 : Row314RegisteredPathCover.Tree Slot := (leaf 16637 15 w1 w7)
private theorem p16637_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 16637 32768 :=
  cover inv provides shifted (by decide +kernel) b16637_15 16637 32768 (by decide +kernel)
private theorem p253_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 16384 :=
  halves 253 16384 (p253_15 inv) (p16637_15 inv)
private def b8445_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 8445 15 w1 w233) (leaf 24829 15 w141 w18))
private theorem p8445_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 8445 16384 :=
  cover inv provides shifted (by decide +kernel) b8445_14 8445 16384 (by decide +kernel)
private theorem p253_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 8192 :=
  halves 253 8192 (p253_14 inv) (p8445_14 inv)
private def b4349_14 : Row314RegisteredPathCover.Tree Slot := (leaf 4349 14 w1 w7)
private theorem p4349_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4349 16384 :=
  cover inv provides shifted (by decide +kernel) b4349_14 4349 16384 (by decide +kernel)
private def b12541_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 12541 18 w1 w75) (leaf 143613 18 w1 w173)) (leaf 78077 17 w1 w145)) (leaf 45309 16 w1 w174))
private theorem p12541_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12541 32768 :=
  cover inv provides shifted (by decide +kernel) b12541_15 12541 32768 (by decide +kernel)
private def b28925_17 : Row314RegisteredPathCover.Tree Slot := (leaf 28925 17 w1 w174)
private theorem p28925_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28925 131072 :=
  cover inv provides shifted (by decide +kernel) b28925_17 28925 131072 (by decide +kernel)
private def b94461_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 94461 19 w50 w186) (Row314RegisteredPathCover.Tree.branch (leaf 356605 20 w70 w426) (Row314RegisteredPathCover.Tree.branch (leaf 880893 21 w1 w387) (leaf 1929469 21 w1 w107)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 225533 20 w1 w207) (Row314RegisteredPathCover.Tree.branch (leaf 749821 21 w1 w204) (leaf 1798397 21 w1 w433))) (leaf 487677 19 w1 w387)))
private theorem p94461_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 94461 131072 :=
  cover inv provides shifted (by decide +kernel) b94461_17 94461 131072 (by decide +kernel)
private theorem p28925_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28925 65536 :=
  halves 28925 65536 (p28925_17 inv) (p94461_17 inv)
private def b61693_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 61693 18 w1 w174) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 192765 20 w1 w416) (leaf 717053 20 w70 w173)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 454909 21 w70 w173) (Row314RegisteredPathCover.Tree.branch (leaf 1503485 22 w1 w207) (leaf 3600637 22 w1 w491))) (leaf 979197 20 w1 w145))))
private theorem p61693_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61693 131072 :=
  cover inv provides shifted (by decide +kernel) b61693_17 61693 131072 (by decide +kernel)
private def b127229_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 127229 18 w70 w173) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 258301 20 w260 w183) (leaf 782589 20 w1 w347)) (leaf 520445 19 w1 w174)))
private theorem p127229_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 127229 131072 :=
  cover inv provides shifted (by decide +kernel) b127229_17 127229 131072 (by decide +kernel)
private theorem p61693_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61693 65536 :=
  halves 61693 65536 (p61693_17 inv) (p127229_17 inv)
private theorem p28925_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 28925 32768 :=
  halves 28925 32768 (p28925_16 inv) (p61693_16 inv)
private theorem p12541_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 12541 16384 :=
  halves 12541 16384 (p12541_15 inv) (p28925_15 inv)
private theorem p4349_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 4349 8192 :=
  halves 4349 8192 (p4349_14 inv) (p12541_14 inv)
private theorem p253_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 4096 :=
  halves 253 4096 (p253_13 inv) (p4349_13 inv)
private def b2301_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2301 12 w141 w56)
private theorem p2301_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2301 4096 :=
  cover inv provides shifted (by decide +kernel) b2301_12 2301 4096 (by decide +kernel)
private theorem p253_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 2048 :=
  halves 253 2048 (p253_12 inv) (p2301_12 inv)
private def b1277_14 : Row314RegisteredPathCover.Tree Slot := (leaf 1277 14 w1 w56)
private theorem p1277_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1277 16384 :=
  cover inv provides shifted (by decide +kernel) b1277_14 1277 16384 (by decide +kernel)
private def b9469_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 9469 17 w141 w307) (Row314RegisteredPathCover.Tree.branch (leaf 75005 18 w1 w160) (leaf 206077 18 w1 w362)))
private theorem p9469_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9469 65536 :=
  cover inv provides shifted (by decide +kernel) b9469_16 9469 65536 (by decide +kernel)
private def b42237_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 42237 20 w141 w398) (leaf 566525 20 w70 w18)) (Row314RegisteredPathCover.Tree.branch (leaf 304381 20 w370 w371) (leaf 828669 20 w141 w294))) (Row314RegisteredPathCover.Tree.branch (leaf 173309 19 w370 w371) (Row314RegisteredPathCover.Tree.branch (leaf 435453 20 w1 w428) (leaf 959741 20 w1 w160))))
private theorem p42237_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42237 131072 :=
  cover inv provides shifted (by decide +kernel) b42237_17 42237 131072 (by decide +kernel)
private def b107773_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 107773 19 w141 w159) (leaf 369917 19 w141 w362)) (leaf 238845 18 w370 w371))
private theorem p107773_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 107773 131072 :=
  cover inv provides shifted (by decide +kernel) b107773_17 107773 131072 (by decide +kernel)
private theorem p42237_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 42237 65536 :=
  halves 42237 65536 (p42237_17 inv) (p107773_17 inv)
private theorem p9469_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9469 32768 :=
  halves 9469 32768 (p9469_16 inv) (p42237_16 inv)
private def b25853_15 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 25853 17 w141 w173) (Row314RegisteredPathCover.Tree.branch (leaf 91389 18 w1 w177) (Row314RegisteredPathCover.Tree.branch (leaf 222461 19 w141 w154) (Row314RegisteredPathCover.Tree.branch (leaf 484605 20 w141 w371) (Row314RegisteredPathCover.Tree.branch (leaf 1008893 21 w1 w75) (leaf 2057469 21 w141 w474)))))) (leaf 58621 16 w78 w274))
private theorem p25853_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 25853 32768 :=
  cover inv provides shifted (by decide +kernel) b25853_15 25853 32768 (by decide +kernel)
private theorem p9469_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9469 16384 :=
  halves 9469 16384 (p9469_15 inv) (p25853_15 inv)
private theorem p1277_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1277 8192 :=
  halves 1277 8192 (p1277_14 inv) (p9469_14 inv)
private def b5373_13 : Row314RegisteredPathCover.Tree Slot := (leaf 5373 13 w1 w174)
private theorem p5373_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5373 8192 :=
  cover inv provides shifted (by decide +kernel) b5373_13 5373 8192 (by decide +kernel)
private theorem p1277_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1277 4096 :=
  halves 1277 4096 (p1277_13 inv) (p5373_13 inv)
private def b3325_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 3325 15 w1 w41) (leaf 19709 15 w1 w196)) (leaf 11517 14 w1 w207))
private theorem p3325_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3325 8192 :=
  cover inv provides shifted (by decide +kernel) b3325_13 3325 8192 (by decide +kernel)
private def b7421_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 7421 15 w1 w232) (Row314RegisteredPathCover.Tree.branch (leaf 23805 16 w1 w56) (leaf 56573 16 w1 w207)))
private theorem p7421_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7421 16384 :=
  cover inv provides shifted (by decide +kernel) b7421_14 7421 16384 (by decide +kernel)
private def b15613_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15613 21 w141 w227) (Row314RegisteredPathCover.Tree.branch (leaf 1064189 22 w141 w479) (Row314RegisteredPathCover.Tree.branch (leaf 3161341 23 w1 w365) (leaf 7355645 23 w1 w41)))) (leaf 539901 20 w133 w18)) (leaf 277757 19 w141 w91)) (Row314RegisteredPathCover.Tree.branch (leaf 146685 19 w1 w365) (leaf 408829 19 w1 w41)))
private theorem p15613_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15613 131072 :=
  cover inv provides shifted (by decide +kernel) b15613_17 15613 131072 (by decide +kernel)
private def b81149_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 81149 18 w1 w41) (leaf 212221 18 w1 w365))
private theorem p81149_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 81149 131072 :=
  cover inv provides shifted (by decide +kernel) b81149_17 81149 131072 (by decide +kernel)
private theorem p15613_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15613 65536 :=
  halves 15613 65536 (p15613_17 inv) (p81149_17 inv)
private def b48381_16 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 48381 17 w1 w317) (leaf 113917 17 w1 w41))
private theorem p48381_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 48381 65536 :=
  cover inv provides shifted (by decide +kernel) b48381_16 48381 65536 (by decide +kernel)
private theorem p15613_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15613 32768 :=
  halves 15613 32768 (p15613_16 inv) (p48381_16 inv)
private def b31997_15 : Row314RegisteredPathCover.Tree Slot := (leaf 31997 15 w1 w207)
private theorem p31997_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31997 32768 :=
  cover inv provides shifted (by decide +kernel) b31997_15 31997 32768 (by decide +kernel)
private theorem p15613_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15613 16384 :=
  halves 15613 16384 (p15613_15 inv) (p31997_15 inv)
private theorem p7421_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7421 8192 :=
  halves 7421 8192 (p7421_14 inv) (p15613_14 inv)
private theorem p3325_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3325 4096 :=
  halves 3325 4096 (p3325_13 inv) (p7421_13 inv)
private theorem p1277_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1277 2048 :=
  halves 1277 2048 (p1277_12 inv) (p3325_12 inv)
private theorem p253_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 1024 :=
  halves 253 1024 (p253_11 inv) (p1277_11 inv)
private def b765_10 : Row314RegisteredPathCover.Tree Slot := (leaf 765 10 w70 w56)
private theorem p765_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 765 1024 :=
  cover inv provides shifted (by decide +kernel) b765_10 765 1024 (by decide +kernel)
private theorem p253_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 512 :=
  halves 253 512 (p253_10 inv) (p765_10 inv)
private def b509_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 509 12 w78 w76) (leaf 2557 12 w1 w82)) (Row314RegisteredPathCover.Tree.branch (leaf 1533 12 w133 w18) (leaf 3581 12 w68 w56))) (Row314RegisteredPathCover.Tree.branch (leaf 1021 11 w1 w82) (leaf 2045 11 w68 w56)))
private theorem p509_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 509 512 :=
  cover inv provides shifted (by decide +kernel) b509_9 509 512 (by decide +kernel)
private theorem p253_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 253 256 :=
  halves 253 256 (p253_9 inv) (p509_9 inv)
private theorem p125_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 125 128 :=
  halves 125 128 (p125_8 inv) (p253_8 inv)
private theorem p61_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 61 64 :=
  halves 61 64 (p61_7 inv) (p125_7 inv)
private theorem p29_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 29 32 :=
  halves 29 32 (p29_6 inv) (p61_6 inv)
private theorem p13_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 13 16 :=
  halves 13 16 (p13_5 inv) (p29_5 inv)
private theorem p5_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5 8 :=
  halves 5 8 (p5_4 inv) (p13_4 inv)
private theorem p1_2 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1 4 :=
  halves 1 4 (p1_3 inv) (p5_3 inv)
private def b3_5 : Row314RegisteredPathCover.Tree Slot := (leaf 3 5 w5 w6)
private theorem p3_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 32 :=
  cover inv provides shifted (by decide +kernel) b3_5 3 32 (by decide +kernel)
private def b19_6 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 19 7 w1 w7) (Row314RegisteredPathCover.Tree.branch (leaf 83 8 w1 w40) (leaf 211 8 w1 w16)))
private theorem p19_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19 64 :=
  cover inv provides shifted (by decide +kernel) b19_6 19 64 (by decide +kernel)
private def b51_8 : Row314RegisteredPathCover.Tree Slot := (leaf 51 8 w5 w36)
private theorem p51_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 256 :=
  cover inv provides shifted (by decide +kernel) b51_8 51 256 (by decide +kernel)
private def b179_9 : Row314RegisteredPathCover.Tree Slot := (leaf 179 9 w1 w7)
private theorem p179_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 179 512 :=
  cover inv provides shifted (by decide +kernel) b179_9 179 512 (by decide +kernel)
private def b435_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 435 13 w1 w158) (leaf 4531 13 w1 w170)) (leaf 2483 12 w1 w143))
private theorem p435_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 435 2048 :=
  cover inv provides shifted (by decide +kernel) b435_11 435 2048 (by decide +kernel)
private def b1459_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1459 15 w1 w220) (leaf 17843 15 w1 w242))
private theorem p1459_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1459 16384 :=
  cover inv provides shifted (by decide +kernel) b1459_14 1459 16384 (by decide +kernel)
private def b9651_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9651 16 w1 w275) (leaf 42419 16 w1 w220)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 26035 17 w1 w275) (leaf 91571 17 w1 w220)) (Row314RegisteredPathCover.Tree.branch (leaf 58803 17 w70 w6) (Row314RegisteredPathCover.Tree.branch (leaf 124339 18 w1 w220) (leaf 255411 18 w1 w275)))))
private theorem p9651_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9651 16384 :=
  cover inv provides shifted (by decide +kernel) b9651_14 9651 16384 (by decide +kernel)
private theorem p1459_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1459 8192 :=
  halves 1459 8192 (p1459_14 inv) (p9651_14 inv)
private def b5555_13 : Row314RegisteredPathCover.Tree Slot := (leaf 5555 13 w1 w143)
private theorem p5555_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5555 8192 :=
  cover inv provides shifted (by decide +kernel) b5555_13 5555 8192 (by decide +kernel)
private theorem p1459_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1459 4096 :=
  halves 1459 4096 (p1459_13 inv) (p5555_13 inv)
private def b3507_12 : Row314RegisteredPathCover.Tree Slot := (leaf 3507 12 w1 w152)
private theorem p3507_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3507 4096 :=
  cover inv provides shifted (by decide +kernel) b3507_12 3507 4096 (by decide +kernel)
private theorem p1459_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1459 2048 :=
  halves 1459 2048 (p1459_12 inv) (p3507_12 inv)
private theorem p435_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 435 1024 :=
  halves 435 1024 (p435_11 inv) (p1459_11 inv)
private def b947_17 : Row314RegisteredPathCover.Tree Slot := (leaf 947 17 w1 w64)
private theorem p947_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 131072 :=
  cover inv provides shifted (by decide +kernel) b947_17 947 131072 (by decide +kernel)
private def b66483_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 66483 19 w1 w273) (Row314RegisteredPathCover.Tree.branch (leaf 328627 20 w423 w424) (Row314RegisteredPathCover.Tree.branch (leaf 852915 21 w1 w420) (leaf 1901491 21 w1 w471))))
private theorem p66483_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66483 262144 :=
  cover inv provides shifted (by decide +kernel) b66483_18 66483 262144 (by decide +kernel)
private def b197555_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 197555 21 w1 w152) (leaf 1246131 21 w1 w273)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 721843 22 w1 w273) (leaf 2818995 22 w1 w152)) (Row314RegisteredPathCover.Tree.branch (leaf 1770419 22 w104 w367) (Row314RegisteredPathCover.Tree.branch (leaf 3867571 23 w104 w414) (leaf 8061875 23 w477 w238)))))
private theorem p197555_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197555 524288 :=
  cover inv provides shifted (by decide +kernel) b197555_19 197555 524288 (by decide +kernel)
private def b459699_19 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 459699 20 w1 w152) (leaf 983987 20 w1 w273))
private theorem p459699_19 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 459699 524288 :=
  cover inv provides shifted (by decide +kernel) b459699_19 459699 524288 (by decide +kernel)
private theorem p197555_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 197555 262144 :=
  halves 197555 262144 (p197555_19 inv) (p459699_19 inv)
private theorem p66483_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 66483 131072 :=
  halves 66483 131072 (p66483_18 inv) (p197555_18 inv)
private theorem p947_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 65536 :=
  halves 947 65536 (p947_17 inv) (p66483_17 inv)
private def b33715_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 33715 21 w1 w64) (leaf 1082291 21 w1 w460)) (leaf 558003 20 w1 w435)) (leaf 295859 19 w133 w367))
private theorem p33715_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33715 262144 :=
  cover inv provides shifted (by decide +kernel) b33715_18 33715 262144 (by decide +kernel)
private def b164787_18 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 164787 20 w141 w414) (Row314RegisteredPathCover.Tree.branch (leaf 689075 21 w141 w456) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1737651 23 w141 w503) (leaf 5931955 23 w141 w508)) (leaf 3834803 22 w141 w492)))) (leaf 426931 19 w1 w64))
private theorem p164787_18 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 164787 262144 :=
  cover inv provides shifted (by decide +kernel) b164787_18 164787 262144 (by decide +kernel)
private theorem p33715_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33715 131072 :=
  halves 33715 131072 (p33715_18 inv) (p164787_18 inv)
private def b99251_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 99251 18 w1 w64) (leaf 230323 18 w133 w367))
private theorem p99251_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 99251 131072 :=
  cover inv provides shifted (by decide +kernel) b99251_17 99251 131072 (by decide +kernel)
private theorem p33715_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 33715 65536 :=
  halves 33715 65536 (p33715_17 inv) (p99251_17 inv)
private theorem p947_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 32768 :=
  halves 947 32768 (p947_16 inv) (p33715_16 inv)
private def b17331_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 17331 20 w1 w401) (leaf 541619 20 w1 w265)) (Row314RegisteredPathCover.Tree.branch (leaf 279475 20 w237 w420) (Row314RegisteredPathCover.Tree.branch (leaf 803763 21 w1 w401) (leaf 1852339 21 w1 w265)))) (Row314RegisteredPathCover.Tree.branch (leaf 148403 19 w1 w265) (leaf 410547 19 w1 w401)))
private theorem p17331_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17331 131072 :=
  cover inv provides shifted (by decide +kernel) b17331_17 17331 131072 (by decide +kernel)
private def b82867_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 82867 18 w1 w265) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 213939 22 w1 w431) (leaf 2311091 22 w1 w122)) (leaf 1262515 21 w464 w465)) (Row314RegisteredPathCover.Tree.branch (leaf 738227 21 w1 w431) (leaf 1786803 21 w1 w275))) (Row314RegisteredPathCover.Tree.branch (leaf 476083 20 w1 w431) (leaf 1000371 20 w1 w275))))
private theorem p82867_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 82867 131072 :=
  cover inv provides shifted (by decide +kernel) b82867_17 82867 131072 (by decide +kernel)
private theorem p17331_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17331 65536 :=
  halves 17331 65536 (p17331_17 inv) (p82867_17 inv)
private def b50099_16 : Row314RegisteredPathCover.Tree Slot := (leaf 50099 16 w1 w64)
private theorem p50099_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 50099 65536 :=
  cover inv provides shifted (by decide +kernel) b50099_16 50099 65536 (by decide +kernel)
private theorem p17331_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 17331 32768 :=
  halves 17331 32768 (p17331_16 inv) (p50099_16 inv)
private theorem p947_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 16384 :=
  halves 947 16384 (p947_15 inv) (p17331_15 inv)
private def b9139_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 9139 16 w1 w273) (leaf 41907 16 w104 w293)) (leaf 25523 15 w1 w259))
private theorem p9139_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 9139 16384 :=
  cover inv provides shifted (by decide +kernel) b9139_14 9139 16384 (by decide +kernel)
private theorem p947_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 8192 :=
  halves 947 8192 (p947_14 inv) (p9139_14 inv)
private def b5043_13 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 5043 16 w1 w269) (leaf 37811 16 w1 w158)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 21427 17 w1 w158) (leaf 86963 17 w1 w269)) (leaf 54195 16 w237 w238))) (Row314RegisteredPathCover.Tree.branch (leaf 13235 15 w237 w238) (leaf 29619 15 w1 w265)))
private theorem p5043_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 5043 8192 :=
  cover inv provides shifted (by decide +kernel) b5043_13 5043 8192 (by decide +kernel)
private theorem p947_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 4096 :=
  halves 947 4096 (p947_13 inv) (p5043_13 inv)
private def b2995_12 : Row314RegisteredPathCover.Tree Slot := (leaf 2995 12 w1 w149)
private theorem p2995_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2995 4096 :=
  cover inv provides shifted (by decide +kernel) b2995_12 2995 4096 (by decide +kernel)
private theorem p947_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 2048 :=
  halves 947 2048 (p947_12 inv) (p2995_12 inv)
private def b1971_11 : Row314RegisteredPathCover.Tree Slot := (leaf 1971 11 w1 w122)
private theorem p1971_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1971 2048 :=
  cover inv provides shifted (by decide +kernel) b1971_11 1971 2048 (by decide +kernel)
private theorem p947_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 947 1024 :=
  halves 947 1024 (p947_11 inv) (p1971_11 inv)
private theorem p435_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 435 512 :=
  halves 435 512 (p435_10 inv) (p947_10 inv)
private theorem p179_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 179 256 :=
  halves 179 256 (p179_9 inv) (p435_9 inv)
private theorem p51_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 128 :=
  halves 51 128 (p51_8 inv) (p179_8 inv)
private def b115_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 115 8 w1 w7) (Row314RegisteredPathCover.Tree.branch (leaf 243 9 w1 w64) (Row314RegisteredPathCover.Tree.branch (leaf 499 10 w1 w89) (leaf 1011 10 w1 w100))))
private theorem p115_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 115 128 :=
  cover inv provides shifted (by decide +kernel) b115_7 115 128 (by decide +kernel)
private theorem p51_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 51 64 :=
  halves 51 64 (p51_7 inv) (p115_7 inv)
private theorem p19_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 19 32 :=
  halves 19 32 (p19_6 inv) (p51_6 inv)
private theorem p3_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 16 :=
  halves 3 16 (p3_5 inv) (p19_5 inv)
private def b11_4 : Row314RegisteredPathCover.Tree Slot := (leaf 11 4 w4 w1)
private theorem p11_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 11 16 :=
  cover inv provides shifted (by decide +kernel) b11_4 11 16 (by decide +kernel)
private theorem p3_3 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 3 8 :=
  halves 3 8 (p3_4 inv) (p11_4 inv)
private def b7_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 7 13 w46 w67) (leaf 4103 13 w1 w168)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2055 14 w1 w168) (Row314RegisteredPathCover.Tree.branch (leaf 10247 15 w46 w213) (leaf 26631 15 w46 w67))) (Row314RegisteredPathCover.Tree.branch (leaf 6151 14 w46 w67) (leaf 14343 14 w46 w213)))) (leaf 1031 11 w26 w67))
private theorem p7_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 1024 :=
  cover inv provides shifted (by decide +kernel) b7_10 7 1024 (by decide +kernel)
private def b519_10 : Row314RegisteredPathCover.Tree Slot := (leaf 519 10 w1 w18)
private theorem p519_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 519 1024 :=
  cover inv provides shifted (by decide +kernel) b519_10 519 1024 (by decide +kernel)
private theorem p7_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 512 :=
  halves 7 512 (p7_10 inv) (p519_10 inv)
private def b263_10 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 263 11 w1 w18) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 1287 14 w1 w191) (leaf 9479 14 w1 w90)) (leaf 5383 13 w175 w176)) (Row314RegisteredPathCover.Tree.branch (leaf 3335 13 w26 w67) (leaf 7431 13 w1 w90))))
private theorem p263_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 263 1024 :=
  cover inv provides shifted (by decide +kernel) b263_10 263 1024 (by decide +kernel)
private def b775_12 : Row314RegisteredPathCover.Tree Slot := (leaf 775 12 w1 w18)
private theorem p775_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 775 4096 :=
  cover inv provides shifted (by decide +kernel) b775_12 775 4096 (by decide +kernel)
private def b2823_13 : Row314RegisteredPathCover.Tree Slot := (leaf 2823 13 w163 w91)
private theorem p2823_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2823 8192 :=
  cover inv provides shifted (by decide +kernel) b2823_13 2823 8192 (by decide +kernel)
private def b6919_14 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 6919 16 w1 w271) (Row314RegisteredPathCover.Tree.branch (leaf 39687 17 w26 w176) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 105223 19 w26 w262) (leaf 367367 19 w331 w386)) (leaf 236295 18 w26 w369)))) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 23303 17 w26 w121) (leaf 88839 17 w1 w182)) (leaf 56071 16 w26 w176)))
private theorem p6919_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6919 16384 :=
  cover inv provides shifted (by decide +kernel) b6919_14 6919 16384 (by decide +kernel)
private def b15111_15 : Row314RegisteredPathCover.Tree Slot := (leaf 15111 15 w1 w166)
private theorem p15111_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15111 32768 :=
  cover inv provides shifted (by decide +kernel) b15111_15 15111 32768 (by decide +kernel)
private def b31495_17 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 31495 20 w1 w411) (leaf 555783 20 w304 w434)) (leaf 293639 19 w304 w394)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 162567 21 w304 w191) (Row314RegisteredPathCover.Tree.branch (leaf 1211143 22 w304 w271) (leaf 3308295 22 w304 w262))) (leaf 686855 20 w304 w394)) (leaf 424711 19 w1 w271)))
private theorem p31495_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31495 131072 :=
  cover inv provides shifted (by decide +kernel) b31495_17 31495 131072 (by decide +kernel)
private def b97031_17 : Row314RegisteredPathCover.Tree Slot := (leaf 97031 17 w50 w51)
private theorem p97031_17 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 97031 131072 :=
  cover inv provides shifted (by decide +kernel) b97031_17 97031 131072 (by decide +kernel)
private theorem p31495_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31495 65536 :=
  halves 31495 65536 (p31495_17 inv) (p97031_17 inv)
private def b64263_16 : Row314RegisteredPathCover.Tree Slot := (leaf 64263 16 w304 w67)
private theorem p64263_16 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 64263 65536 :=
  cover inv provides shifted (by decide +kernel) b64263_16 64263 65536 (by decide +kernel)
private theorem p31495_15 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31495 32768 :=
  halves 31495 32768 (p31495_16 inv) (p64263_16 inv)
private theorem p15111_14 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15111 16384 :=
  halves 15111 16384 (p15111_15 inv) (p31495_15 inv)
private theorem p6919_13 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 6919 8192 :=
  halves 6919 8192 (p6919_14 inv) (p15111_14 inv)
private theorem p2823_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2823 4096 :=
  halves 2823 4096 (p2823_13 inv) (p6919_13 inv)
private theorem p775_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 775 2048 :=
  halves 775 2048 (p775_12 inv) (p2823_12 inv)
private def b1799_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1799 12 w26 w137) (Row314RegisteredPathCover.Tree.branch (leaf 3847 13 w1 w166) (leaf 7943 13 w1 w182)))
private theorem p1799_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1799 2048 :=
  cover inv provides shifted (by decide +kernel) b1799_11 1799 2048 (by decide +kernel)
private theorem p775_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 775 1024 :=
  halves 775 1024 (p775_11 inv) (p1799_11 inv)
private theorem p263_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 263 512 :=
  halves 263 512 (p263_10 inv) (p775_10 inv)
private theorem p7_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 256 :=
  halves 7 256 (p7_9 inv) (p263_9 inv)
private def b135_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 135 15 w1 w129) (leaf 16519 15 w1 w240)) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 8327 16 w98 w67) (leaf 41095 16 w26 w291)) (leaf 24711 15 w50 w51))) (Row314RegisteredPathCover.Tree.branch (leaf 4231 14 w1 w18) (leaf 12423 14 w1 w129)))
private theorem p135_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 4096 :=
  cover inv provides shifted (by decide +kernel) b135_12 135 4096 (by decide +kernel)
private def b2183_12 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 2183 16 w1 w110) (leaf 34951 16 w1 w164)) (leaf 18567 15 w1 w245)) (Row314RegisteredPathCover.Tree.branch (leaf 10375 15 w1 w110) (leaf 26759 15 w1 w262))) (leaf 6279 13 w1 w129))
private theorem p2183_12 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 2183 4096 :=
  cover inv provides shifted (by decide +kernel) b2183_12 2183 4096 (by decide +kernel)
private theorem p135_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 2048 :=
  halves 135 2048 (p135_12 inv) (p2183_12 inv)
private def b1159_11 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 1159 12 w1 w129) (Row314RegisteredPathCover.Tree.branch (leaf 3207 13 w1 w164) (leaf 7303 13 w1 w110)))
private theorem p1159_11 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 1159 2048 :=
  cover inv provides shifted (by decide +kernel) b1159_11 1159 2048 (by decide +kernel)
private theorem p135_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 1024 :=
  halves 135 1024 (p135_11 inv) (p1159_11 inv)
private def b647_10 : Row314RegisteredPathCover.Tree Slot := (leaf 647 10 w1 w90)
private theorem p647_10 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 647 1024 :=
  cover inv provides shifted (by decide +kernel) b647_10 647 1024 (by decide +kernel)
private theorem p135_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 512 :=
  halves 135 512 (p135_10 inv) (p647_10 inv)
private def b391_9 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 391 12 w1 w125) (leaf 2439 12 w1 w110)) (Row314RegisteredPathCover.Tree.branch (leaf 1415 12 w1 w132) (Row314RegisteredPathCover.Tree.branch (leaf 3463 13 w1 w110) (leaf 7559 13 w1 w125)))) (Row314RegisteredPathCover.Tree.branch (leaf 903 11 w1 w110) (leaf 1927 11 w1 w121)))
private theorem p391_9 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 391 512 :=
  cover inv provides shifted (by decide +kernel) b391_9 391 512 (by decide +kernel)
private theorem p135_8 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 135 256 :=
  halves 135 256 (p135_9 inv) (p391_9 inv)
private theorem p7_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 128 :=
  halves 7 128 (p7_8 inv) (p135_8 inv)
private def b71_7 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 71 10 w30 w67) (Row314RegisteredPathCover.Tree.branch (leaf 583 11 w104 w67) (leaf 1607 11 w1 w116))) (leaf 327 9 w26 w67)) (Row314RegisteredPathCover.Tree.branch (leaf 199 9 w1 w62) (Row314RegisteredPathCover.Tree.branch (leaf 455 10 w87 w88) (leaf 967 10 w98 w67))))
private theorem p71_7 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 71 128 :=
  cover inv provides shifted (by decide +kernel) b71_7 71 128 (by decide +kernel)
private theorem p7_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 64 :=
  halves 7 64 (p7_7 inv) (p71_7 inv)
private def b39_6 : Row314RegisteredPathCover.Tree Slot := (leaf 39 6 w1 w22)
private theorem p39_6 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 39 64 :=
  cover inv provides shifted (by decide +kernel) b39_6 39 64 (by decide +kernel)
private theorem p7_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 32 :=
  halves 7 32 (p7_6 inv) (p39_6 inv)
private def b23_5 : Row314RegisteredPathCover.Tree Slot := (leaf 23 5 w11 w13)
private theorem p23_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 23 32 :=
  cover inv provides shifted (by decide +kernel) b23_5 23 32 (by decide +kernel)
private theorem p7_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 7 16 :=
  halves 7 16 (p7_5 inv) (p23_5 inv)
private def b15_5 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 15 8 w26 w27) (Row314RegisteredPathCover.Tree.branch (Row314RegisteredPathCover.Tree.branch (leaf 143 10 w30 w27) (leaf 655 10 w50 w91)) (leaf 399 9 w72 w73))) (leaf 79 7 w11 w20)) (Row314RegisteredPathCover.Tree.branch (leaf 47 7 w26 w27) (Row314RegisteredPathCover.Tree.branch (leaf 111 8 w11 w20) (leaf 239 8 w50 w51))))
private theorem p15_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15 32 :=
  cover inv provides shifted (by decide +kernel) b15_5 15 32 (by decide +kernel)
private def b31_5 : Row314RegisteredPathCover.Tree Slot := (Row314RegisteredPathCover.Tree.branch (leaf 31 6 w11 w20) (Row314RegisteredPathCover.Tree.branch (leaf 63 7 w30 w27) (Row314RegisteredPathCover.Tree.branch (leaf 127 8 w46 w47) (Row314RegisteredPathCover.Tree.branch (leaf 255 9 w1 w65) (leaf 511 9 w1 w77)))))
private theorem p31_5 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 31 32 :=
  cover inv provides shifted (by decide +kernel) b31_5 31 32 (by decide +kernel)
private theorem p15_4 {P : ℕ → Prop} (inv : Inv P) : Covers (Required P shifted) 15 16 :=
  halves 15 16 (p15_5 inv) (p31_5 inv)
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
  scalar inv _ 250 299 (by decide +kernel) (by decide +kernel)
private theorem first1 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 1) :=
  scalar inv _ 397 210 (by decide +kernel) (by decide +kernel)
private theorem first2 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 2) :=
  scalar inv _ 268 268 (by decide +kernel) (by decide +kernel)
private theorem first3 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 3) :=
  scalar inv _ 270 305 (by decide +kernel) (by decide +kernel)
private theorem first4 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 4) :=
  scalar inv _ 421 294 (by decide +kernel) (by decide +kernel)
private theorem first5 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 5) :=
  scalar inv _ 277 277 (by decide +kernel) (by decide +kernel)
private theorem first6 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 6) :=
  scalar inv _ 466 317 (by decide +kernel) (by decide +kernel)
private theorem first7 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 7) :=
  scalar inv _ 295 284 (by decide +kernel) (by decide +kernel)
private theorem first8 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 8) :=
  scalar inv _ 235 235 (by decide +kernel) (by decide +kernel)
private theorem first9 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 9) :=
  scalar inv _ 354 354 (by decide +kernel) (by decide +kernel)
private theorem first10 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 10) :=
  scalar inv _ 294 294 (by decide +kernel) (by decide +kernel)
private theorem first11 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 11) :=
  scalar inv _ 283 302 (by decide +kernel) (by decide +kernel)
private theorem first12 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 12) :=
  scalar inv _ 248 248 (by decide +kernel) (by decide +kernel)
private theorem first13 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 13) :=
  scalar inv _ 269 234 (by decide +kernel) (by decide +kernel)
private theorem first14 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 14) :=
  scalar inv _ 361 250 (by decide +kernel) (by decide +kernel)
private theorem first15 {P : ℕ → Prop} (inv : Inv P) : Q P (value buyer 15) :=
  scalar inv _ 345 361 (by decide +kernel) (by decide +kernel)
theorem at_price (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (room : Room P buyer j) : Q P (value buyer j) := by
  by_cases small : j < 16
  · have vals : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
    rcases vals with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · subst j; exact first0 inv
    · subst j; exact first1 inv
    · subst j; exact first2 inv
    · subst j; exact first3 inv
    · subst j; exact first4 inv
    · subst j; exact first5 inv
    · subst j; exact first6 inv
    · subst j; exact first7 inv
    · subst j; exact first8 inv
    · subst j; exact first9 inv
    · subst j; exact first10 inv
    · subst j; exact first11 inv
    · subst j; exact first12 inv
    · subst j; exact first13 inv
    · subst j; exact first14 inv
    · subst j; exact first15 inv
  · obtain ⟨t,rfl⟩ : ∃ t, j=16+t := ⟨j-16,by omega⟩
    have eq : value buyer (16+t) = value shifted t := by unfold value buyer shifted; omega
    rcases room with ⟨price,below⟩
    rw [eq] at price below ⊢
    have full := p0_0 inv t
    simp only [Nat.one_mul,Nat.zero_add] at full
    exact full ⟨price,below⟩
#print axioms at_price
end CollatzConjecture.Row314B02H11Incidence0
