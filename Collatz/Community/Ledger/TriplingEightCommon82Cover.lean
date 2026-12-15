import Mathlib
import Collatz.Community.Ledger.TriplingEightCommon82CoverA
import Collatz.Community.Ledger.TriplingEightCommon82CoverB
import Collatz.Community.Ledger.TriplingEightCommon82CoverC
import Collatz.Community.Ledger.TriplingEightCommon82CoverD
import Collatz.Community.Ledger.TriplingEightCommon82CoverE
import Collatz.Community.Ledger.TriplingEightCommon82CoverF
import Collatz.Community.Ledger.TriplingEightCommon82CoverG
import Collatz.Community.Ledger.TriplingEightCommon82CoverH
import Collatz.Community.Ledger.TriplingEightCommon82CoverI
import Collatz.Community.Ledger.TriplingEightCommon82CoverJ
import Collatz.Community.Ledger.TriplingEightCommon82CoverK
import Collatz.Community.Ledger.TriplingEightCommon82CoverL
import Collatz.Community.Ledger.TriplingEightCommon82CoverM
import Collatz.Community.Ledger.TriplingEightCommon82CoverN
import Collatz.Community.Ledger.TriplingEightCommon82CoverO
import Collatz.Community.Ledger.TriplingEightCommon82CoverP
import Collatz.Community.Ledger.TriplingEightCommon82CoverQ
import Collatz.Community.Ledger.TriplingEightCommon82CoverR
import Collatz.Community.Ledger.TriplingEightCommon82CoverS
import Collatz.Community.Ledger.TriplingEightCommon82CoverT
import Collatz.Community.Ledger.TriplingEightCommon82CoverU
import Collatz.Community.Ledger.TriplingEightCommon82CoverV
import Collatz.Community.Ledger.TriplingEightCommon82CoverW
import Collatz.Community.Ledger.TriplingEightCommon82CoverX
import Collatz.Community.Ledger.TriplingEightCommon82CoverY
import Collatz.Community.Ledger.TriplingEightCommon82CoverZ
import Collatz.Community.Ledger.TriplingRow314ChargedLists
import Collatz.Community.Ledger.TriplingDyadic6847Receiver

/-! # The 38-interval at M9 with 460 mod 576 and 82 mod 288: the cover and the seven rows

`certificate` is an accepted cover of every integer from 2 on whose gates avoid all classes of
`TriplingRow314ChargedLists.eightCommon82 = TriplingClockTwoNine.marks ++ [(576,460),(288,82)]`:
the list of `TriplingEightCommonVerified` followed by the class of the profile (3;1,4).  The tree
has 29,705 leaves (24,282 words, 5,423 fork leaves): 18 levels of splits by 2 and 3 in turn, then
splits by 2 only, down to a stride of 106 bits.  Its 375 chunks are checked by kernel evaluation
in the files `TriplingEightCommon82CoverA` to `Z`; this file joins them with
`TriplingChargedClassRank.two` and `three`.

At the one rank `TriplingChargedClassRank.rank eightCommon82` (`n` off the classes, `152 n` on
them):

* `interval`: the 38-interval below the rank of any parent with the induction hypothesis;
* `row_314`, `row_325`: the rows (3;1,4) and (3;2,5) hold for every predicate;
* `agreement`, `collatz`: the comparisons at the free admitted parents, that is the seven rows
  (2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (3;0,3), (3;1,3), each with the induction
  hypothesis below its own rank, give every comparison and `ReachesOne n` for all positive `n`.

The seven rows are hypotheses.  A charged parent `c` is available to the callback at `b` only
when `152 c < rank b`. -/

namespace CollatzConjecture.TriplingEightCommon82Cover
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

def n9 : NCover := .three q6 q7 q8
theorem m9 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n9 795 1728=true := three c6 c7 c8
def n11 : NCover := .two n9 q10
theorem m11 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n11 795 864=true := two m9 c10
def n12 : NCover := .two q5 n11
theorem m12 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n12 363 432=true := two c5 m11
def n13 : NCover := .three q3 q4 n12
theorem m13 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n13 75 144=true := three c3 c4 m12
def n14 : NCover := .two q2 n13
theorem m14 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n14 3 72=true := two c2 m13
def n25 : NCover := .three q22 q23 q24
theorem m25 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n25 101403 124416=true := three c22 c23 c24
def n26 : NCover := .two q21 n25
theorem m26 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n26 39195 62208=true := two c21 m25
def n27 : NCover := .two q20 n26
theorem m27 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n27 8091 31104=true := two c20 m26
def n30 : NCover := .three n27 q28 q29
theorem m30 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n30 8091 10368=true := three m27 c28 c29
def n31 : NCover := .two q19 n30
theorem m31 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n31 2907 5184=true := two c19 m30
def n36 : NCover := .three q33 q34 q35
theorem m36 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n36 66843 124416=true := three c33 c34 c35
def n37 : NCover := .two q32 n36
theorem m37 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n37 4635 62208=true := two c32 m36
def n39 : NCover := .two n37 q38
theorem m39 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n39 4635 31104=true := two m37 c38
def n42 : NCover := .three n39 q40 q41
theorem m42 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n42 4635 10368=true := three m39 c40 c41
def n44 : NCover := .two n42 q43
theorem m44 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n44 4635 5184=true := two m42 c43
def n45 : NCover := .three q18 n31 n44
theorem m45 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n45 1179 1728=true := three c18 m31 m44
def n46 : NCover := .two q17 n45
theorem m46 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n46 315 864=true := two c17 m45
def n48 : NCover := .two n46 q47
theorem m48 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n48 315 432=true := two m46 c47
def n49 : NCover := .three q15 q16 n48
theorem m49 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n49 27 144=true := three c15 c16 m48
def n51 : NCover := .two n49 q50
theorem m51 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n51 27 72=true := two m49 c50
def n67 : NCover := .two q65 q66
theorem m67 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n67 197339458587 293534171136=true := two c65 c66
def n68 : NCover := .two q64 n67
theorem m68 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n68 50572373019 146767085568=true := two c64 m67
def n70 : NCover := .two n68 q69
theorem m70 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n70 50572373019 73383542784=true := two m68 c69
def n71 : NCover := .two q63 n70
theorem m71 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n71 13880601627 36691771392=true := two c63 m70
def n73 : NCover := .two n71 q72
theorem m73 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n73 13880601627 18345885696=true := two m71 c72
def n74 : NCover := .two q62 n73
theorem m74 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n74 4707658779 9172942848=true := two c62 m73
def n75 : NCover := .two q61 n74
theorem m75 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n75 121187355 4586471424=true := two c61 m74
def n93 : NCover := .two q91 q92
theorem m93 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n93 895994791891381275 2462343096264818688=true := two c91 c92
def n95 : NCover := .two n93 q94
theorem m95 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n95 895994791891381275 1231171548132409344=true := two m93 c94
def n96 : NCover := .two q90 n95
theorem m96 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n96 280409017825176603 615585774066204672=true := two c90 m95
def n98 : NCover := .two n96 q97
theorem m98 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n98 280409017825176603 307792887033102336=true := two m96 c97
def n99 : NCover := .two q89 n98
theorem m99 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n99 126512574308625435 153896443516551168=true := two c89 m98
def n100 : NCover := .two q88 n99
theorem m100 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n100 49564352550349851 76948221758275584=true := two c88 m99
def n101 : NCover := .two q87 n100
theorem m101 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n101 11090241671212059 38474110879137792=true := two c87 m100
def n111 : NCover := .two q109 q110
theorem m111 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n111 4513659119194039987227 5042878661150348673024=true := two c109 c110
def n112 : NCover := .two q108 n111
theorem m112 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n112 1992219788618865650715 2521439330575174336512=true := two c108 m111
def n113 : NCover := .two q107 n112
theorem m113 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n113 731500123331278482459 1260719665287587168256=true := two c107 m112
def n114 : NCover := .two q106 n113
theorem m114 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n114 101140290687484898331 630359832643793584128=true := two c106 m113
def n116 : NCover := .two n114 q115
theorem m116 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n116 101140290687484898331 315179916321896792064=true := two m114 c115
def n118 : NCover := .two n116 q117
theorem m118 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n118 101140290687484898331 157589958160948396032=true := two m116 c117
def n119 : NCover := .two q105 n118
theorem m119 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n119 22345311607010700315 78794979080474198016=true := two c105 m118
def n121 : NCover := .two n119 q120
theorem m121 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n121 22345311607010700315 39397489540237099008=true := two m119 c120
def n122 : NCover := .two q104 n121
theorem m122 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n122 2646566836892150811 19698744770118549504=true := two c104 m121
def n124 : NCover := .two n122 q123
theorem m124 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n124 2646566836892150811 9849372385059274752=true := two m122 c123
def n126 : NCover := .two n124 q125
theorem m126 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n126 2646566836892150811 4924686192529637376=true := two m124 c125
def n127 : NCover := .two q103 n126
theorem m127 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n127 184223740627332123 2462343096264818688=true := two c103 m126
def n129 : NCover := .two n127 q128
theorem m129 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n129 184223740627332123 1231171548132409344=true := two m127 c128
def n131 : NCover := .two n129 q130
theorem m131 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n131 184223740627332123 615585774066204672=true := two m129 c130
def n133 : NCover := .two n131 q132
theorem m133 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n133 184223740627332123 307792887033102336=true := two m131 c132
def n134 : NCover := .two q102 n133
theorem m134 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n134 30327297110780955 153896443516551168=true := two c102 m133
def n136 : NCover := .two n134 q135
theorem m136 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n136 30327297110780955 76948221758275584=true := two m134 c135
def n138 : NCover := .two n136 q137
theorem m138 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n138 30327297110780955 38474110879137792=true := two m136 c137
def n139 : NCover := .two n101 n138
theorem m139 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n139 11090241671212059 19237055439568896=true := two m101 m138
def n140 : NCover := .two q86 n139
theorem m140 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n140 1471713951427611 9618527719784448=true := two c86 m139
def n142 : NCover := .two n140 q141
theorem m142 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n142 1471713951427611 4809263859892224=true := two m140 c141
def n144 : NCover := .two n142 q143
theorem m144 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n144 1471713951427611 2404631929946112=true := two m142 c143
def n145 : NCover := .two q85 n144
theorem m145 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n145 269397986454555 1202315964973056=true := two c85 m144
def n147 : NCover := .two n145 q146
theorem m147 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n147 269397986454555 601157982486528=true := two m145 c146
def n149 : NCover := .two n147 q148
theorem m149 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n149 269397986454555 300578991243264=true := two m147 c148
def n150 : NCover := .two q84 n149
theorem m150 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n150 119108490832923 150289495621632=true := two c84 m149
def n151 : NCover := .two q83 n150
theorem m151 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n151 43963743022107 75144747810816=true := two c83 m150
def n152 : NCover := .two q82 n151
theorem m152 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n152 6391369116699 37572373905408=true := two c82 m151
def n154 : NCover := .two n152 q153
theorem m154 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n154 6391369116699 18786186952704=true := two m152 c153
def n156 : NCover := .two n154 q155
theorem m156 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n156 6391369116699 9393093476352=true := two m154 c155
def n157 : NCover := .two q81 n156
theorem m157 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n157 1694822378523 4696546738176=true := two c81 m156
def n159 : NCover := .two n157 q158
theorem m159 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n159 1694822378523 2348273369088=true := two m157 c158
def n160 : NCover := .two q80 n159
theorem m160 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n160 520685693979 1174136684544=true := two c80 m159
def n162 : NCover := .two n160 q161
theorem m162 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n162 520685693979 587068342272=true := two m160 c161
def n163 : NCover := .two q79 n162
theorem m163 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n163 227151522843 293534171136=true := two c79 m162
def n164 : NCover := .two q78 n163
theorem m164 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n164 80384437275 146767085568=true := two c78 m163
def n165 : NCover := .two q77 n164
theorem m165 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n165 7000894491 73383542784=true := two c77 m164
def n167 : NCover := .two n165 q166
theorem m167 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n167 7000894491 36691771392=true := two m165 c166
def n169 : NCover := .two n167 q168
theorem m169 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n169 7000894491 18345885696=true := two m167 c168
def n171 : NCover := .two n169 q170
theorem m171 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n171 7000894491 9172942848=true := two m169 c170
def n172 : NCover := .two q76 n171
theorem m172 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n172 2414423067 4586471424=true := two c76 m171
def n173 : NCover := .two n75 n172
theorem m173 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n173 121187355 2293235712=true := two m75 m172
def n175 : NCover := .two n173 q174
theorem m175 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n175 121187355 1146617856=true := two m173 c174
def n177 : NCover := .two n175 q176
theorem m177 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n177 121187355 573308928=true := two m175 c176
def n179 : NCover := .two n177 q178
theorem m179 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n179 121187355 286654464=true := two m177 c178
def n181 : NCover := .two n179 q180
theorem m181 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n181 121187355 143327232=true := two m179 c180
def n182 : NCover := .two q60 n181
theorem m182 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n182 49523739 71663616=true := two c60 m181
def n183 : NCover := .two q59 n182
theorem m183 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n183 13691931 35831808=true := two c59 m182
def n185 : NCover := .two n183 q184
theorem m185 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n185 13691931 17915904=true := two m183 c184
def n186 : NCover := .two q58 n185
theorem m186 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n186 4733979 8957952=true := two c58 m185
def n187 : NCover := .two q57 n186
theorem m187 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n187 255003 4478976=true := two c57 m186
def n190 : NCover := .three n187 q188 q189
theorem m190 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n190 255003 1492992=true := three m187 c188 c189
def n192 : NCover := .two n190 q191
theorem m192 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n192 255003 746496=true := two m190 c191
def n194 : NCover := .two n192 q193
theorem m194 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n194 255003 373248=true := two m192 c193
def n195 : NCover := .three q55 q56 n194
theorem m195 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n195 6171 124416=true := three c55 c56 m194
def n206 : NCover := .two q204 q205
theorem m206 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n206 96507071259 587068342272=true := two c204 c205
def n208 : NCover := .two n206 q207
theorem m208 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n208 96507071259 293534171136=true := two m206 c207
def n210 : NCover := .two n208 q209
theorem m210 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n210 96507071259 146767085568=true := two m208 c209
def n211 : NCover := .two q203 n210
theorem m211 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n211 23123528475 73383542784=true := two c203 m210
def n213 : NCover := .two n211 q212
theorem m213 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n213 23123528475 36691771392=true := two m211 c212
def n214 : NCover := .two q202 n213
theorem m214 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n214 4777642779 18345885696=true := two c202 m213
def n216 : NCover := .two n214 q215
theorem m216 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n216 4777642779 9172942848=true := two m214 c215
def n217 : NCover := .two q201 n216
theorem m217 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n217 191171355 4586471424=true := two c201 m216
def n219 : NCover := .two n217 q218
theorem m219 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n219 191171355 2293235712=true := two m217 c218
def n221 : NCover := .two n219 q220
theorem m221 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n221 191171355 1146617856=true := two m219 c220
def n223 : NCover := .two n221 q222
theorem m223 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n223 191171355 573308928=true := two m221 c222
def n225 : NCover := .two n223 q224
theorem m225 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n225 191171355 286654464=true := two m223 c224
def n226 : NCover := .two q200 n225
theorem m226 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n226 47844123 143327232=true := two c200 m225
def n228 : NCover := .two n226 q227
theorem m228 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n228 47844123 71663616=true := two m226 c227
def n229 : NCover := .two q199 n228
theorem m229 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n229 12012315 35831808=true := two c199 m228
def n231 : NCover := .two n229 q230
theorem m231 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n231 12012315 17915904=true := two m229 c230
def n232 : NCover := .two q198 n231
theorem m232 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n232 3054363 8957952=true := two c198 m231
def n234 : NCover := .two n232 q233
theorem m234 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n234 3054363 4478976=true := two m232 c233
def n235 : NCover := .three q196 q197 n234
theorem m235 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n235 68379 1492992=true := three c196 c197 m234
def n237 : NCover := .two n235 q236
theorem m237 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n237 68379 746496=true := two m235 c236
def n241 : NCover := .two q239 q240
theorem m241 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n241 1934619 35831808=true := two c239 c240
def n243 : NCover := .two n241 q242
theorem m243 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n243 1934619 17915904=true := two m241 c242
def n245 : NCover := .two n243 q244
theorem m245 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n245 1934619 8957952=true := two m243 c244
def n256 : NCover := .two q254 q255
theorem m256 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n256 1342185319707 9393093476352=true := two c254 c255
def n258 : NCover := .two n256 q257
theorem m258 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n258 1342185319707 4696546738176=true := two m256 c257
def n260 : NCover := .two n258 q259
theorem m260 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n260 1342185319707 2348273369088=true := two m258 c259
def n261 : NCover := .two q253 n260
theorem m261 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n261 168048635163 1174136684544=true := two c253 m260
def n263 : NCover := .two n261 q262
theorem m263 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n263 168048635163 587068342272=true := two m261 c262
def n265 : NCover := .two n263 q264
theorem m265 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n265 168048635163 293534171136=true := two m263 c264
def n266 : NCover := .two q252 n265
theorem m266 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n266 21281549595 146767085568=true := two c252 m265
def n268 : NCover := .two n266 q267
theorem m268 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n268 21281549595 73383542784=true := two m266 c267
def n270 : NCover := .two n268 q269
theorem m270 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n270 21281549595 36691771392=true := two m268 c269
def n271 : NCover := .two q251 n270
theorem m271 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n271 2935663899 18345885696=true := two c251 m270
def n273 : NCover := .two n271 q272
theorem m273 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n273 2935663899 9172942848=true := two m271 c272
def n275 : NCover := .two n273 q274
theorem m275 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n275 2935663899 4586471424=true := two m273 c274
def n276 : NCover := .two q250 n275
theorem m276 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n276 642428187 2293235712=true := two c250 m275
def n278 : NCover := .two n276 q277
theorem m278 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n278 642428187 1146617856=true := two m276 c277
def n279 : NCover := .two q249 n278
theorem m279 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n279 69119259 573308928=true := two c249 m278
def n281 : NCover := .two n279 q280
theorem m281 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n281 69119259 286654464=true := two m279 c280
def n283 : NCover := .two n281 q282
theorem m283 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n283 69119259 143327232=true := two m281 c282
def n285 : NCover := .two n283 q284
theorem m285 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n285 69119259 71663616=true := two m283 c284
def n286 : NCover := .two q248 n285
theorem m286 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n286 33287451 35831808=true := two c248 m285
def n287 : NCover := .two q247 n286
theorem m287 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n287 15371547 17915904=true := two c247 m286
def n288 : NCover := .two q246 n287
theorem m288 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n288 6413595 8957952=true := two c246 m287
def n289 : NCover := .two n245 n288
theorem m289 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n289 1934619 4478976=true := two m245 m288
def n291 : NCover := .three q238 n289 q290
theorem m291 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n291 441627 1492992=true := three c238 m289 c290
def n293 : NCover := .two n291 q292
theorem m293 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n293 441627 746496=true := two m291 c292
def n294 : NCover := .two n237 n293
theorem m294 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n294 68379 373248=true := two m237 m293
def n297 : NCover := .three n294 q295 q296
theorem m297 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n297 68379 124416=true := three m294 c295 c296
def n298 : NCover := .two n195 n297
theorem m298 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n298 6171 62208=true := two m195 m297
def n300 : NCover := .two n298 q299
theorem m300 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n300 6171 31104=true := two m298 c299
def n303 : NCover := .three n300 q301 q302
theorem m303 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n303 6171 10368=true := three m300 c301 c302
def n304 : NCover := .two q54 n303
theorem m304 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n304 987 5184=true := two c54 m303
def n310 : NCover := .three q307 q308 q309
theorem m310 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n310 75291 124416=true := three c307 c308 c309
def n311 : NCover := .two q306 n310
theorem m311 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n311 13083 62208=true := two c306 m310
def n313 : NCover := .two n311 q312
theorem m313 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n313 13083 31104=true := two m311 c312
def n315 : NCover := .three q305 n313 q314
theorem m315 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n315 2715 10368=true := three c305 m313 c314
def n317 : NCover := .two n315 q316
theorem m317 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n317 2715 5184=true := two m315 c316
def n325 : NCover := .three q322 q323 q324
theorem m325 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n325 1139739 1492992=true := three c322 c323 c324
def n326 : NCover := .two q321 n325
theorem m326 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n326 393243 746496=true := two c321 m325
def n327 : NCover := .two q320 n326
theorem m327 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n327 19995 373248=true := two c320 m326
def n330 : NCover := .three n327 q328 q329
theorem m330 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n330 19995 124416=true := three m327 c328 c329
def n332 : NCover := .two n330 q331
theorem m332 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n332 19995 62208=true := two m330 c331
def n334 : NCover := .two n332 q333
theorem m334 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n334 19995 31104=true := two m332 c333
def n338 : NCover := .two q336 q337
theorem m338 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n338 61467 62208=true := two c336 c337
def n339 : NCover := .two q335 n338
theorem m339 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n339 30363 31104=true := two c335 m338
def n340 : NCover := .three q319 n334 n339
theorem m340 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n340 9627 10368=true := three c319 m334 m339
def n341 : NCover := .two q318 n340
theorem m341 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n341 4443 5184=true := two c318 m340
def n342 : NCover := .three n304 n317 n341
theorem m342 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n342 987 1728=true := three m304 m317 m341
def n343 : NCover := .two q53 n342
theorem m343 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n343 123 864=true := two c53 m342
def n345 : NCover := .two n343 q344
theorem m345 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n345 123 432=true := two m343 c344
def n353 : NCover := .three q350 q351 q352
theorem m353 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n353 43035 124416=true := three c350 c351 c352
def n363 : NCover := .two q361 q362
theorem m363 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n363 308171943195 1174136684544=true := two c361 c362
def n365 : NCover := .two n363 q364
theorem m365 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n365 308171943195 587068342272=true := two m363 c364
def n366 : NCover := .two q360 n365
theorem m366 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n366 14637772059 293534171136=true := two c360 m365
def n368 : NCover := .two n366 q367
theorem m368 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n368 14637772059 146767085568=true := two m366 c367
def n370 : NCover := .two n368 q369
theorem m370 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n370 14637772059 73383542784=true := two m368 c369
def n372 : NCover := .two n370 q371
theorem m372 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n372 14637772059 36691771392=true := two m370 c371
def n374 : NCover := .two n372 q373
theorem m374 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n374 14637772059 18345885696=true := two m372 c373
def n375 : NCover := .two q359 n374
theorem m375 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n375 5464829211 9172942848=true := two c359 m374
def n376 : NCover := .two q358 n375
theorem m376 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n376 878357787 4586471424=true := two c358 m375
def n378 : NCover := .two n376 q377
theorem m378 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n378 878357787 2293235712=true := two m376 c377
def n380 : NCover := .two n378 q379
theorem m380 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n380 878357787 1146617856=true := two m378 c379
def n381 : NCover := .two q357 n380
theorem m381 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n381 305048859 573308928=true := two c357 m380
def n382 : NCover := .two q356 n381
theorem m382 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n382 18394395 286654464=true := two c356 m381
def n384 : NCover := .two n382 q383
theorem m384 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n384 18394395 143327232=true := two m382 c383
def n386 : NCover := .two n384 q385
theorem m386 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n386 18394395 71663616=true := two m384 c385
def n388 : NCover := .two n386 q387
theorem m388 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n388 18394395 35831808=true := two m386 c387
def n389 : NCover := .two q355 n388
theorem m389 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n389 478491 17915904=true := two c355 m388
def n391 : NCover := .two n389 q390
theorem m391 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n391 478491 8957952=true := two m389 c390
def n393 : NCover := .two n391 q392
theorem m393 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n393 478491 4478976=true := two m391 c392
def n396 : NCover := .two q394 q395
theorem m396 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n396 1971483 4478976=true := two c394 c395
def n398 : NCover := .three n393 n396 q397
theorem m398 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n398 478491 1492992=true := three m393 m396 c397
def n400 : NCover := .two n398 q399
theorem m400 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n400 478491 746496=true := two m398 c399
def n401 : NCover := .two q354 n400
theorem m401 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n401 105243 373248=true := two c354 m400
def n410 : NCover := .two q408 q409
theorem m410 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n410 102499611 143327232=true := two c408 c409
def n411 : NCover := .two q407 n410
theorem m411 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n411 30835995 71663616=true := two c407 m410
def n413 : NCover := .two n411 q412
theorem m413 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n413 30835995 35831808=true := two m411 c412
def n414 : NCover := .two q406 n413
theorem m414 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n414 12920091 17915904=true := two c406 m413
def n415 : NCover := .two q405 n414
theorem m415 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n415 3962139 8957952=true := two c405 m414
def n424 : NCover := .two q422 q423
theorem m424 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n424 47252679963 1174136684544=true := two c422 c423
def n426 : NCover := .two n424 q425
theorem m426 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n426 47252679963 587068342272=true := two m424 c425
def n428 : NCover := .two n426 q427
theorem m428 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n428 47252679963 293534171136=true := two m426 c427
def n430 : NCover := .two n428 q429
theorem m430 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n430 47252679963 146767085568=true := two m428 c429
def n432 : NCover := .two n430 q431
theorem m432 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n432 47252679963 73383542784=true := two m430 c431
def n433 : NCover := .two q421 n432
theorem m433 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n433 10560908571 36691771392=true := two c421 m432
def n435 : NCover := .two n433 q434
theorem m435 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n435 10560908571 18345885696=true := two m433 c434
def n436 : NCover := .two q420 n435
theorem m436 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n436 1387965723 9172942848=true := two c420 m435
def n438 : NCover := .two n436 q437
theorem m438 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n438 1387965723 4586471424=true := two m436 c437
def n440 : NCover := .two n438 q439
theorem m440 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n440 1387965723 2293235712=true := two m438 c439
def n441 : NCover := .two q419 n440
theorem m441 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n441 241347867 1146617856=true := two c419 m440
def n443 : NCover := .two n441 q442
theorem m443 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n443 241347867 573308928=true := two m441 c442
def n445 : NCover := .two n443 q444
theorem m445 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n445 241347867 286654464=true := two m443 c444
def n446 : NCover := .two q418 n445
theorem m446 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n446 98020635 143327232=true := two c418 m445
def n447 : NCover := .two q417 n446
theorem m447 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n447 26357019 71663616=true := two c417 m446
def n449 : NCover := .two n447 q448
theorem m449 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n449 26357019 35831808=true := two m447 c448
def n450 : NCover := .two q416 n449
theorem m450 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n450 8441115 17915904=true := two c416 m449
def n452 : NCover := .two n450 q451
theorem m452 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n452 8441115 8957952=true := two m450 c451
def n453 : NCover := .two n415 n452
theorem m453 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n453 3962139 4478976=true := two m415 m452
def n454 : NCover := .three q403 q404 n453
theorem m454 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n454 976155 1492992=true := three c403 c404 m453
def n455 : NCover := .two q402 n454
theorem m455 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n455 229659 746496=true := two c402 m454
def n457 : NCover := .two n455 q456
theorem m457 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n457 229659 373248=true := two m455 c456
def n459 : NCover := .three n401 n457 q458
theorem m459 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n459 105243 124416=true := three m401 m457 c458
def n460 : NCover := .two n353 n459
theorem m460 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n460 43035 62208=true := two m353 m459
def n461 : NCover := .two q349 n460
theorem m461 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n461 11931 31104=true := two c349 m460
def n463 : NCover := .three q348 n461 q462
theorem m463 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n463 1563 10368=true := three c348 m461 c462
def n465 : NCover := .two n463 q464
theorem m465 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n465 1563 5184=true := two m463 c464
def n468 : NCover := .three n465 q466 q467
theorem m468 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n468 1563 1728=true := three m465 c466 c467
def n469 : NCover := .two q347 n468
theorem m469 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n469 699 864=true := two c347 m468
def n470 : NCover := .two q346 n469
theorem m470 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n470 267 432=true := two c346 m469
def n472 : NCover := .three n345 n470 q471
theorem m472 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n472 123 144=true := three m345 m470 c471
def n473 : NCover := .two q52 n472
theorem m473 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n473 51 72=true := two c52 m472
def n474 : NCover := .three n14 n51 n473
theorem m474 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n474 3 24=true := three m14 m51 m473
def n477 : NCover := .two q475 q476
theorem m477 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n477 15 432=true := two c475 c476
def n480 : NCover := .three n477 q478 q479
theorem m480 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n480 15 144=true := three m477 c478 c479
def n482 : NCover := .two n480 q481
theorem m482 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n482 15 72=true := two m480 c481
def n488 : NCover := .three q485 q486 q487
theorem m488 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n488 255 1728=true := three c485 c486 c487
def n490 : NCover := .two n488 q489
theorem m490 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n490 255 864=true := two m488 c489
def n492 : NCover := .two n490 q491
theorem m492 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n492 255 432=true := two m490 c491
def n498 : NCover := .two q496 q497
theorem m498 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n498 12927 31104=true := two c496 c497
def n500 : NCover := .three q495 n498 q499
theorem m500 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n500 2559 10368=true := three c495 m498 c499
def n502 : NCover := .two n500 q501
theorem m502 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n502 2559 5184=true := two m500 c501
def n505 : NCover := .two q503 q504
theorem m505 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n505 4287 5184=true := two c503 c504
def n506 : NCover := .three q494 n502 n505
theorem m506 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n506 831 1728=true := three c494 m502 m505
def n510 : NCover := .three q507 q508 q509
theorem m510 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n510 1695 1728=true := three c507 c508 c509
def n511 : NCover := .two n506 n510
theorem m511 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n511 831 864=true := two m506 m510
def n512 : NCover := .two q493 n511
theorem m512 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n512 399 432=true := two c493 m511
def n513 : NCover := .three q484 n492 n512
theorem m513 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n513 111 144=true := three c484 m492 m512
def n514 : NCover := .two q483 n513
theorem m514 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n514 39 72=true := two c483 m513
def n519 : NCover := .two q517 q518
theorem m519 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n519 3519 5184=true := two c517 c518
def n520 : NCover := .three q515 q516 n519
theorem m520 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n520 63 1728=true := three c515 c516 m519
def n522 : NCover := .two n520 q521
theorem m522 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n522 63 864=true := two m520 c521
def n524 : NCover := .two n522 q523
theorem m524 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n524 63 432=true := two m522 c523
def n530 : NCover := .three q527 q528 q529
theorem m530 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n530 1503 1728=true := three c527 c528 c529
def n531 : NCover := .two q526 n530
theorem m531 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n531 639 864=true := two c526 m530
def n532 : NCover := .two q525 n531
theorem m532 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n532 207 432=true := two c525 m531
def n535 : NCover := .two q533 q534
theorem m535 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n535 351 864=true := two c533 c534
def n537 : NCover := .two n535 q536
theorem m537 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n537 351 432=true := two m535 c536
def n538 : NCover := .three n524 n532 n537
theorem m538 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n538 63 144=true := three m524 m532 m537
def n540 : NCover := .two n538 q539
theorem m540 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n540 63 72=true := two m538 c539
def n541 : NCover := .three n482 n514 n540
theorem m541 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n541 15 24=true := three m482 m514 m540
def n542 : NCover := .two n474 n541
theorem m542 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n542 3 12=true := two m474 m541
def n544 : NCover := .two n542 q543
theorem m544 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n544 3 6=true := two m542 c543
def n555 : NCover := .three q552 q553 q554
theorem m555 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n555 10015 10368=true := three c552 c553 c554
def n556 : NCover := .two q551 n555
theorem m556 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n556 4831 5184=true := two c551 m555
def n557 : NCover := .three q549 q550 n556
theorem m557 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n557 1375 1728=true := three c549 c550 m556
def n558 : NCover := .two q548 n557
theorem m558 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n558 511 864=true := two c548 m557
def n559 : NCover := .two q547 n558
theorem m559 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n559 79 432=true := two c547 m558
def n563 : NCover := .three q560 q561 q562
theorem m563 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n563 223 1728=true := three c560 c561 c562
def n567 : NCover := .three q564 q565 q566
theorem m567 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n567 1087 1728=true := three c564 c565 c566
def n568 : NCover := .two n563 n567
theorem m568 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n568 223 864=true := two m563 m567
def n570 : NCover := .two n568 q569
theorem m570 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n570 223 432=true := two m568 c569
def n577 : NCover := .two q575 q576
theorem m577 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n577 18079 62208=true := two c575 c576
def n579 : NCover := .two n577 q578
theorem m579 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n579 18079 31104=true := two m577 c578
def n581 : NCover := .three q574 n579 q580
theorem m581 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n581 7711 10368=true := three c574 m579 c580
def n582 : NCover := .two q573 n581
theorem m582 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n582 2527 5184=true := two c573 m581
def n584 : NCover := .three q572 n582 q583
theorem m584 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n584 799 1728=true := three c572 m582 c583
def n590 : NCover := .three q587 q588 q589
theorem m590 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n590 13759 124416=true := three c587 c588 c589
def n592 : NCover := .two n590 q591
theorem m592 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n592 13759 62208=true := two m590 c591
def n594 : NCover := .two n592 q593
theorem m594 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n594 13759 31104=true := two m592 c593
def n596 : NCover := .three q586 n594 q595
theorem m596 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n596 3391 10368=true := three c586 m594 c595
def n598 : NCover := .two n596 q597
theorem m598 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n598 3391 5184=true := two m596 c597
def n605 : NCover := .two q603 q604
theorem m605 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n605 2280895 4478976=true := two c603 c604
def n607 : NCover := .three q602 n605 q606
theorem m607 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n607 787903 1492992=true := three c602 m605 c606
def n608 : NCover := .two q601 n607
theorem m608 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n608 41407 746496=true := two c601 m607
def n610 : NCover := .two n608 q609
theorem m610 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n610 41407 373248=true := two m608 c609
def n613 : NCover := .three n610 q611 q612
theorem m613 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n613 41407 124416=true := three m610 c611 c612
def n615 : NCover := .two n613 q614
theorem m615 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n615 41407 62208=true := two m613 c614
def n616 : NCover := .two q600 n615
theorem m616 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n616 10303 31104=true := two c600 m615
def n627 : NCover := .two q625 q626
theorem m627 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n627 4105663 8957952=true := two c625 c626
def n629 : NCover := .two n627 q628
theorem m629 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n629 4105663 4478976=true := two m627 c628
def n630 : NCover := .three q623 q624 n629
theorem m630 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n630 1119679 1492992=true := three c623 c624 m629
def n631 : NCover := .two q622 n630
theorem m631 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n631 373183 746496=true := two c622 m630
def n633 : NCover := .two n631 q632
theorem m633 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n633 373183 373248=true := two m631 c632
def n634 : NCover := .three q620 q621 n633
theorem m634 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n634 124351 124416=true := three c620 c621 m633
def n635 : NCover := .two q619 n634
theorem m635 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n635 62143 62208=true := two c619 m634
def n636 : NCover := .two q618 n635
theorem m636 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n636 31039 31104=true := two c618 m635
def n637 : NCover := .three n616 q617 n636
theorem m637 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n637 10303 10368=true := three m616 c617 m636
def n638 : NCover := .two q599 n637
theorem m638 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n638 5119 5184=true := two c599 m637
def n639 : NCover := .three q585 n598 n638
theorem m639 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n639 1663 1728=true := three c585 m598 m638
def n640 : NCover := .two n584 n639
theorem m640 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n640 799 864=true := two m584 m639
def n641 : NCover := .two q571 n640
theorem m641 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n641 367 432=true := two c571 m640
def n642 : NCover := .three n559 n570 n641
theorem m642 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n642 79 144=true := three m559 m570 m641
def n643 : NCover := .two q546 n642
theorem m643 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n643 7 72=true := two c546 m642
def n651 : NCover := .three q648 q649 q650
theorem m651 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n651 12223 124416=true := three c648 c649 c650
def n653 : NCover := .two n651 q652
theorem m653 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n653 12223 62208=true := two m651 c652
def n655 : NCover := .two n653 q654
theorem m655 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n655 12223 31104=true := two m653 c654
def n657 : NCover := .three q647 n655 q656
theorem m657 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n657 1855 10368=true := three c647 m655 c656
def n659 : NCover := .two n657 q658
theorem m659 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n659 1855 5184=true := two m657 c658
def n661 : NCover := .three q646 n659 q660
theorem m661 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n661 127 1728=true := three c646 m659 c660
def n663 : NCover := .two n661 q662
theorem m663 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n663 127 864=true := two m661 c662
def n665 : NCover := .two n663 q664
theorem m665 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n665 127 432=true := two m663 c664
def n674 : NCover := .three q671 q672 q673
theorem m674 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n674 9919 10368=true := three c671 c672 c673
def n675 : NCover := .two q670 n674
theorem m675 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n675 4735 5184=true := two c670 m674
def n676 : NCover := .three q668 q669 n675
theorem m676 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n676 1279 1728=true := three c668 c669 m675
def n677 : NCover := .two q667 n676
theorem m677 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n677 415 864=true := two c667 m676
def n679 : NCover := .two n677 q678
theorem m679 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n679 415 432=true := two m677 c678
def n680 : NCover := .three n665 q666 n679
theorem m680 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n680 127 144=true := three m665 c666 m679
def n681 : NCover := .two q645 n680
theorem m681 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n681 55 72=true := two c645 m680
def n682 : NCover := .three n643 q644 n681
theorem m682 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n682 7 24=true := three m643 c644 m681
def n684 : NCover := .two n682 q683
theorem m684 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n684 7 12=true := two m682 c683
def n686 : NCover := .two n684 q685
theorem m686 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n686 7 6=true := two m684 c685
def n687 : NCover := .three n544 q545 n686
theorem m687 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n687 3 2=true := three m544 c545 m686
def n688 : NCover := .two q1 n687
theorem m688 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n688 2 1=true := two c1 m687

/-- The cover of every integer from 2 on, with gates only at forms that avoid the classes of
`TriplingRow314ChargedLists.eightCommon82` (M9, 460 mod 576, 82 mod 288). -/
theorem certificate : gSafe TriplingRow314ChargedLists.eightCommon82 38 38 n688 2 1=true := m688

theorem certified : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 2 1=true :=
  ⟨n688,certificate⟩

/-- The class list is the list of `TriplingEightCommonVerified` (its `marks` abbreviates
`TriplingDyadic6847Receiver.marks`) followed by the class 82 mod 288. -/
theorem list_eq : TriplingRow314ChargedLists.eightCommon82 =
    TriplingDyadic6847Receiver.marks ++ [(288,82)] := rfl

/-- The 38-interval at any rank with the free prices of this list. -/
theorem interval {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices TriplingRow314ChargedLists.eightCommon82 V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n ↔ P 1 :=
  interval_of certificate hp price below pos fee

/-- The comparisons at the free parents, each under induction below its own rank, give the
comparison at every admitted parent. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0<b → b%9=1 → Free TriplingRow314ChargedLists.eightCommon82 b →
      TriplingAgreementBelowWith (rank TriplingRow314ChargedLists.eightCommon82) P b →
        (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) :=
  agreement_of certificate hp callback pos adm

/-- The rows (3;1,4) and (3;2,5) at this rank, for every predicate: their parents are charged. -/
theorem row_314 (P : ℕ → Prop) :
    TriplingProfileRowForm.Row P TriplingRow314ChargedLists.eightCommon82 1 4 3 :=
  TriplingRow314ChargedLists.row_314 (List.mem_append_right _ (by decide)) P

theorem row_325 (P : ℕ → Prop) :
    TriplingProfileRowForm.Row P TriplingRow314ChargedLists.eightCommon82 2 5 3 :=
  TriplingRow314ChargedLists.row_325 (List.mem_append_right _ (by decide)) P

/-- `ReachesOne n` for all positive `n` from the seven rows (2;1,3), (2;1,4), (2;2,4), (2;2,5),
(2;3,5), (3;0,3), (3;1,3) in cofactor form, each at the one rank
`rank TriplingRow314ChargedLists.eightCommon82` with the induction hypothesis below the rank of
its own parent. -/
theorem collatz
    (h213 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 1 3 2)
    (h214 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 1 4 2)
    (h224 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 2 4 2)
    (h225 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 2 5 2)
    (h235 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 3 5 2)
    (h303 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 0 3 3)
    (h313 : TriplingProfileRowForm.Row ReachesOne TriplingRow314ChargedLists.eightCommon82 1 3 3)
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  TriplingRow314ChargedLists.collatz_eightCommon82 certified h213 h214 h224 h225 h235 h303 h313 n pos

#print axioms certificate
#print axioms certified
#print axioms list_eq
#print axioms interval
#print axioms agreement
#print axioms row_314
#print axioms row_325
#print axioms collatz

end CollatzConjecture.TriplingEightCommon82Cover
