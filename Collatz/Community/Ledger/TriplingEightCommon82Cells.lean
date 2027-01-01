import Mathlib
import Collatz.Community.Ledger.TriplingEightCommon82CellsA
import Collatz.Community.Ledger.TriplingEightCommon82CellsB
import Collatz.Community.Ledger.TriplingEightCommon82CellsC
import Collatz.Community.Ledger.TriplingEightCommon82CellsD
import Collatz.Community.Ledger.TriplingEightCommon82CellsE
import Collatz.Community.Ledger.TriplingEightCommon82CellsF
import Collatz.Community.Ledger.TriplingEightCommon82CellsG
import Collatz.Community.Ledger.TriplingEightCommon82CellsH
import Collatz.Community.Ledger.TriplingRow314ChargedLists

/-! # Eight cells of the cover question at M9 with 460 mod 576 and 82 mod 288

At the class list `TriplingRow314ChargedLists.eightCommon82`, that is
`TriplingClockTwoNine.marks ++ [(576,460),(288,82)]`, each of the eight cells

  393243 mod 559872, 478491 mod 1492992, 255003 mod 2239488, 814875 mod 2239488,
  1934619 mod 4478976, 2280895 mod 4478976, 2115007 mod 15925248, 286281151 mod 286654464

has an accepted cover: `cell_a : ∃ t, gSafe eightCommon82 38 38 t a s = true`.  These are the
cells reported as persistent for the repair of the landed cover of
`TriplingEightProfilesTree` (list M9 with 82 mod 288) when 460 mod 576 is charged as well.

The trees split by 2 only, down to 84 splits; 6,520 leaves in all, 1,036 of them fork leaves.
The chunks `c_i` of the files `TriplingEightCommon82CellsA` to `H` are checked by kernel
evaluation; this file joins them with `TriplingChargedClassRank.two`.

This is not a cover of the integers from 2 on at this list: only these eight cells are covered
here. -/

namespace CollatzConjecture.TriplingEightCommon82Cells
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

def n6 : NCover := .two q4 q5
theorem m6 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n6 432614427 1146617856=true := two c4 c5
def n8 : NCover := .two n6 q7
theorem m8 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n8 432614427 573308928=true := two m6 c7
def n9 : NCover := .two q3 n8
theorem m9 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n9 145959963 286654464=true := two c3 m8
def n10 : NCover := .two q2 n9
theorem m10 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n10 2632731 143327232=true := two c2 m9
def n12 : NCover := .two n10 q11
theorem m12 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n12 2632731 71663616=true := two m10 c11
def n14 : NCover := .two n12 q13
theorem m14 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n14 2632731 35831808=true := two m12 c13
def n16 : NCover := .two n14 q15
theorem m16 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n16 2632731 17915904=true := two m14 c15
def n18 : NCover := .two n16 q17
theorem m18 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n18 2632731 8957952=true := two m16 c17
def n21 : NCover := .two q19 q20
theorem m21 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n21 7111707 17915904=true := two c19 c20
def n23 : NCover := .two n21 q22
theorem m23 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n23 7111707 8957952=true := two m21 c22
def n24 : NCover := .two n18 n23
theorem m24 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n24 2632731 4478976=true := two m18 m23
def n25 : NCover := .two q1 n24
theorem m25 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n25 393243 2239488=true := two c1 m24
def n27 : NCover := .two n25 q26
theorem m27 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n27 393243 1119744=true := two m25 c26
def n29 : NCover := .two n27 q28
theorem m29 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n29 393243 559872=true := two m27 c28
def n46 : NCover := .two q44 q45
theorem m46 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n46 124766660504859 400771988324352=true := two c44 c45
def n48 : NCover := .two n46 q47
theorem m48 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n48 124766660504859 200385994162176=true := two m46 c47
def n49 : NCover := .two q43 n48
theorem m49 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n49 24573663423771 100192997081088=true := two c43 m48
def n51 : NCover := .two n49 q50
theorem m51 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n51 24573663423771 50096498540544=true := two m49 c50
def n59 : NCover := .two q57 q58
theorem m59 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n59 3005315326586139 3206175906594816=true := two c57 c58
def n60 : NCover := .two q56 n59
theorem m60 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n60 1402227373288731 1603087953297408=true := two c56 m59
def n61 : NCover := .two q55 n60
theorem m61 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n61 600683396640027 801543976648704=true := two c55 m60
def n62 : NCover := .two q54 n61
theorem m62 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n62 199911408315675 400771988324352=true := two c54 m61
def n64 : NCover := .two n62 q63
theorem m64 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n64 199911408315675 200385994162176=true := two m62 c63
def n65 : NCover := .two q53 n64
theorem m65 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n65 99718411234587 100192997081088=true := two c53 m64
def n66 : NCover := .two q52 n65
theorem m66 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n66 49621912694043 50096498540544=true := two c52 m65
def n67 : NCover := .two n51 n66
theorem m67 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n67 24573663423771 25048249270272=true := two m51 m66
def n68 : NCover := .two q42 n67
theorem m68 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n68 12049538788635 12524124635136=true := two c42 m67
def n69 : NCover := .two q41 n68
theorem m69 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n69 5787476471067 6262062317568=true := two c41 m68
def n70 : NCover := .two q40 n69
theorem m70 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n70 2656445312283 3131031158784=true := two c40 m69
def n71 : NCover := .two q39 n70
theorem m71 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n71 1090929732891 1565515579392=true := two c39 m70
def n72 : NCover := .two q38 n71
theorem m72 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n72 308171943195 782757789696=true := two c38 m71
def n74 : NCover := .two n72 q73
theorem m74 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n74 308171943195 391378894848=true := two m72 c73
def n75 : NCover := .two q37 n74
theorem m75 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n75 112482495771 195689447424=true := two c37 m74
def n76 : NCover := .two q36 n75
theorem m76 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n76 14637772059 97844723712=true := two c36 m75
def n78 : NCover := .two n76 q77
theorem m78 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n78 14637772059 48922361856=true := two m76 c77
def n80 : NCover := .two n78 q79
theorem m80 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n80 14637772059 24461180928=true := two m78 c79
def n81 : NCover := .two q35 n80
theorem m81 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n81 2407181595 12230590464=true := two c35 m80
def n83 : NCover := .two n81 q82
theorem m83 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n83 2407181595 6115295232=true := two m81 c82
def n85 : NCover := .two n83 q84
theorem m85 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n85 2407181595 3057647616=true := two m83 c84
def n86 : NCover := .two q34 n85
theorem m86 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n86 878357787 1528823808=true := two c34 m85
def n87 : NCover := .two q33 n86
theorem m87 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n87 113945883 764411904=true := two c33 m86
def n89 : NCover := .two n87 q88
theorem m89 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n89 113945883 382205952=true := two m87 c88
def n91 : NCover := .two n89 q90
theorem m91 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n91 113945883 191102976=true := two m89 c90
def n92 : NCover := .two q32 n91
theorem m92 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n92 18394395 95551488=true := two c32 m91
def n94 : NCover := .two n92 q93
theorem m94 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n94 18394395 47775744=true := two m92 c93
def n96 : NCover := .two n94 q95
theorem m96 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n96 18394395 23887872=true := two m94 c95
def n97 : NCover := .two q31 n96
theorem m97 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n97 6450459 11943936=true := two c31 m96
def n98 : NCover := .two q30 n97
theorem m98 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n98 478491 5971968=true := two c30 m97
def n100 : NCover := .two n98 q99
theorem m100 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n100 478491 2985984=true := two m98 c99
def n110 : NCover := .two q108 q109
theorem m110 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n110 4322690331 6115295232=true := two c108 c109
def n111 : NCover := .two q107 n110
theorem m111 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n111 1265042715 3057647616=true := two c107 m110
def n113 : NCover := .two n111 q112
theorem m113 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n113 1265042715 1528823808=true := two m111 c112
def n114 : NCover := .two q106 n113
theorem m114 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n114 500630811 764411904=true := two c106 m113
def n115 : NCover := .two q105 n114
theorem m115 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n115 118424859 382205952=true := two c105 m114
def n117 : NCover := .two n115 q116
theorem m117 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n117 118424859 191102976=true := two m115 c116
def n118 : NCover := .two q104 n117
theorem m118 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n118 22873371 95551488=true := two c104 m117
def n129 : NCover := .two q127 q128
theorem m129 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n129 47368635675 48922361856=true := two c127 c128
def n130 : NCover := .two q126 n129
theorem m130 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n130 22907454747 24461180928=true := two c126 m129
def n131 : NCover := .two q125 n130
theorem m131 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n131 10676864283 12230590464=true := two c125 m130
def n132 : NCover := .two q124 n131
theorem m132 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n132 4561569051 6115295232=true := two c124 m131
def n133 : NCover := .two q123 n132
theorem m133 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n133 1503921435 3057647616=true := two c123 m132
def n135 : NCover := .two n133 q134
theorem m135 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n135 1503921435 1528823808=true := two m133 c134
def n136 : NCover := .two q122 n135
theorem m136 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n136 739509531 764411904=true := two c122 m135
def n137 : NCover := .two q121 n136
theorem m137 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n137 357303579 382205952=true := two c121 m136
def n138 : NCover := .two q120 n137
theorem m138 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n138 166200603 191102976=true := two c120 m137
def n139 : NCover := .two q119 n138
theorem m139 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n139 70649115 95551488=true := two c119 m138
def n140 : NCover := .two n118 n139
theorem m140 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n140 22873371 47775744=true := two m118 m139
def n143 : NCover := .two q141 q142
theorem m143 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n143 46761243 47775744=true := two c141 c142
def n144 : NCover := .two n140 n143
theorem m144 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n144 22873371 23887872=true := two m140 m143
def n145 : NCover := .two q103 n144
theorem m145 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n145 10929435 11943936=true := two c103 m144
def n146 : NCover := .two q102 n145
theorem m146 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n146 4957467 5971968=true := two c102 m145
def n147 : NCover := .two q101 n146
theorem m147 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n147 1971483 2985984=true := two c101 m146
def n148 : NCover := .two n100 n147
theorem m148 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n148 478491 1492992=true := two m100 m147
def n153 : NCover := .two q151 q152
theorem m153 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n153 107750427 286654464=true := two c151 c152
def n155 : NCover := .two n153 q154
theorem m155 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n155 107750427 143327232=true := two m153 c154
def n156 : NCover := .two q150 n155
theorem m156 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n156 36086811 71663616=true := two c150 m155
def n157 : NCover := .two q149 n156
theorem m157 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n157 255003 35831808=true := two c149 m156
def n159 : NCover := .two n157 q158
theorem m159 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n159 255003 17915904=true := two m157 c158
def n161 : NCover := .two n159 q160
theorem m161 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n161 255003 8957952=true := two m159 c160
def n172 : NCover := .two q170 q171
theorem m172 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n172 4893886196763 9393093476352=true := two c170 c171
def n173 : NCover := .two q169 n172
theorem m173 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n173 197339458587 4696546738176=true := two c169 m172
def n175 : NCover := .two n173 q174
theorem m175 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n175 197339458587 2348273369088=true := two m173 c174
def n181 : NCover := .two q179 q180
theorem m181 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n181 379443488566299 601157982486528=true := two c179 c180
def n182 : NCover := .two q178 n181
theorem m182 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n182 78864497323035 300578991243264=true := two c178 m181
def n184 : NCover := .two n182 q183
theorem m184 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n184 78864497323035 150289495621632=true := two m182 c183
def n185 : NCover := .two q177 n184
theorem m185 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n185 3719749512219 75144747810816=true := two c177 m184
def n187 : NCover := .two n185 q186
theorem m187 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n187 3719749512219 37572373905408=true := two m185 c186
def n189 : NCover := .two n187 q188
theorem m189 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n189 3719749512219 18786186952704=true := two m187 c188
def n191 : NCover := .two n189 q190
theorem m191 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n191 3719749512219 9393093476352=true := two m189 c190
def n193 : NCover := .two n191 q192
theorem m193 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n193 3719749512219 4696546738176=true := two m191 c192
def n194 : NCover := .two q176 n193
theorem m194 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n194 1371476143131 2348273369088=true := two c176 m193
def n195 : NCover := .two n175 n194
theorem m195 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n195 197339458587 1174136684544=true := two m175 m194
def n197 : NCover := .two n195 q196
theorem m197 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n197 197339458587 587068342272=true := two m195 c196
def n199 : NCover := .two n197 q198
theorem m199 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n199 197339458587 293534171136=true := two m197 c198
def n200 : NCover := .two q168 n199
theorem m200 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n200 50572373019 146767085568=true := two c168 m199
def n202 : NCover := .two n200 q201
theorem m202 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n202 50572373019 73383542784=true := two m200 c201
def n203 : NCover := .two q167 n202
theorem m203 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n203 13880601627 36691771392=true := two c167 m202
def n210 : NCover := .two q208 q209
theorem m210 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n210 1976890371099 4696546738176=true := two c208 c209
def n212 : NCover := .two n210 q211
theorem m212 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n212 1976890371099 2348273369088=true := two m210 c211
def n213 : NCover := .two q207 n212
theorem m213 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n213 802753686555 1174136684544=true := two c207 m212
def n214 : NCover := .two q206 n213
theorem m214 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n214 215685344283 587068342272=true := two c206 m213
def n216 : NCover := .two n214 q215
theorem m216 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n216 215685344283 293534171136=true := two m214 c215
def n217 : NCover := .two q205 n216
theorem m217 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n217 68918258715 146767085568=true := two c205 m216
def n219 : NCover := .two n217 q218
theorem m219 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n219 68918258715 73383542784=true := two m217 c218
def n220 : NCover := .two q204 n219
theorem m220 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n220 32226487323 36691771392=true := two c204 m219
def n221 : NCover := .two n203 n220
theorem m221 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n221 13880601627 18345885696=true := two m203 m220
def n222 : NCover := .two q166 n221
theorem m222 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n222 4707658779 9172942848=true := two c166 m221
def n223 : NCover := .two q165 n222
theorem m223 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n223 121187355 4586471424=true := two c165 m222
def n236 : NCover := .two q234 q235
theorem m236 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n236 2674029916400667 615585774066204672=true := two c234 c235
def n238 : NCover := .two n236 q237
theorem m238 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n238 2674029916400667 307792887033102336=true := two m236 c237
def n240 : NCover := .two n238 q239
theorem m240 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n240 2674029916400667 153896443516551168=true := two m238 c239
def n242 : NCover := .two n240 q241
theorem m242 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n242 2674029916400667 76948221758275584=true := two m240 c241
def n244 : NCover := .two n242 q243
theorem m244 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n244 2674029916400667 38474110879137792=true := two m242 c243
def n246 : NCover := .two n244 q245
theorem m246 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n246 2674029916400667 19237055439568896=true := two m244 c245
def n248 : NCover := .two n246 q247
theorem m248 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n248 2674029916400667 9618527719784448=true := two m246 c247
def n250 : NCover := .two n248 q249
theorem m250 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n250 2674029916400667 4809263859892224=true := two m248 c249
def n251 : NCover := .two q233 n250
theorem m251 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n251 269397986454555 2404631929946112=true := two c233 m250
def n268 : NCover := .two q266 q267
theorem m268 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n268 268246090558784974433307 2581953874508978520588288=true := two c266 c267
def n270 : NCover := .two n268 q269
theorem m270 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n270 268246090558784974433307 1290976937254489260294144=true := two m268 c269
def n272 : NCover := .two n270 q271
theorem m272 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n272 268246090558784974433307 645488468627244630147072=true := two m270 c271
def n274 : NCover := .two n272 q273
theorem m274 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n274 268246090558784974433307 322744234313622315073536=true := two m272 c273
def n275 : NCover := .two q265 n274
theorem m275 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n275 106873973401973816896539 161372117156811157536768=true := two c265 m274
def n276 : NCover := .two q264 n275
theorem m276 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n276 26187914823568238128155 80686058578405578768384=true := two c264 m275
def n278 : NCover := .two n276 q277
theorem m278 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n278 26187914823568238128155 40343029289202789384192=true := two m276 c277
def n279 : NCover := .two q263 n278
theorem m279 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n279 6016400178966843436059 20171514644601394692096=true := two c263 m278
def n281 : NCover := .two n279 q280
theorem m281 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n281 6016400178966843436059 10085757322300697346048=true := two m279 c280
def n282 : NCover := .two q262 n281
theorem m282 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n282 973521517816494763035 5042878661150348673024=true := two c262 m281
def n284 : NCover := .two n282 q283
theorem m284 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n284 973521517816494763035 2521439330575174336512=true := two m282 c283
def n286 : NCover := .two n284 q285
theorem m286 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n286 973521517816494763035 1260719665287587168256=true := two m284 c285
def n287 : NCover := .two q261 n286
theorem m287 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n287 343161685172701178907 630359832643793584128=true := two c261 m286
def n288 : NCover := .two q260 n287
theorem m288 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n288 27981768850804386843 315179916321896792064=true := two c260 m287
def n290 : NCover := .two n288 q289
theorem m290 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n290 27981768850804386843 157589958160948396032=true := two m288 c289
def n292 : NCover := .two n290 q291
theorem m292 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n292 27981768850804386843 78794979080474198016=true := two m290 c291
def n294 : NCover := .two n292 q293
theorem m294 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n294 27981768850804386843 39397489540237099008=true := two m292 c293
def n295 : NCover := .two q259 n294
theorem m295 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n295 8283024080685837339 19698744770118549504=true := two c259 m294
def n297 : NCover := .two n295 q296
theorem m297 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n297 8283024080685837339 9849372385059274752=true := two m295 c296
def n298 : NCover := .two q258 n297
theorem m298 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n298 3358337888156199963 4924686192529637376=true := two c258 m297
def n299 : NCover := .two q257 n298
theorem m299 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n299 895994791891381275 2462343096264818688=true := two c257 m298
def n301 : NCover := .two n299 q300
theorem m301 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n301 895994791891381275 1231171548132409344=true := two m299 c300
def n302 : NCover := .two q256 n301
theorem m302 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n302 280409017825176603 615585774066204672=true := two c256 m301
def n304 : NCover := .two n302 q303
theorem m304 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n304 280409017825176603 307792887033102336=true := two m302 c303
def n305 : NCover := .two q255 n304
theorem m305 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n305 126512574308625435 153896443516551168=true := two c255 m304
def n306 : NCover := .two q254 n305
theorem m306 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n306 49564352550349851 76948221758275584=true := two c254 m305
def n307 : NCover := .two q253 n306
theorem m307 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n307 11090241671212059 38474110879137792=true := two c253 m306
def n320 : NCover := .two q318 q319
theorem m320 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n320 75113960375298921409563 161372117156811157536768=true := two c318 c319
def n322 : NCover := .two n320 q321
theorem m322 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n322 75113960375298921409563 80686058578405578768384=true := two m320 c321
def n323 : NCover := .two q317 n322
theorem m323 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n323 34770931086096132025371 40343029289202789384192=true := two c317 m322
def n324 : NCover := .two q316 n323
theorem m324 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n324 14599416441494737333275 20171514644601394692096=true := two c316 m323
def n325 : NCover := .two q315 n324
theorem m325 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n325 4513659119194039987227 10085757322300697346048=true := two c315 m324
def n334 : NCover := .two q332 q333
theorem m334 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n334 517872852008631950318840859 660980191874298501270601728=true := two c332 c333
def n335 : NCover := .two q331 n334
theorem m335 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n335 187382756071482699683539995 330490095937149250635300864=true := two c331 m334
def n336 : NCover := .two q330 n335
theorem m336 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n336 22137708102908074365889563 165245047968574625317650432=true := two c330 m335
def n338 : NCover := .two n336 q337
theorem m338 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n338 22137708102908074365889563 82622523984287312658825216=true := two m336 c337
def n340 : NCover := .two n338 q339
theorem m340 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n340 22137708102908074365889563 41311261992143656329412608=true := two m338 c339
def n341 : NCover := .two q329 n340
theorem m341 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n341 1482077106836246201183259 20655630996071828164706304=true := two c329 m340
def n343 : NCover := .two n341 q342
theorem m343 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n343 1482077106836246201183259 10327815498035914082353152=true := two m341 c342
def n345 : NCover := .two n343 q344
theorem m345 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n345 1482077106836246201183259 5163907749017957041176576=true := two m343 c344
def n347 : NCover := .two n345 q346
theorem m347 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n347 1482077106836246201183259 2581953874508978520588288=true := two m345 c346
def n348 : NCover := .two q328 n347
theorem m348 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n348 191100169581756940889115 1290976937254489260294144=true := two c328 m347
def n350 : NCover := .two n348 q349
theorem m350 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n350 191100169581756940889115 645488468627244630147072=true := two m348 c349
def n352 : NCover := .two n350 q351
theorem m352 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n352 191100169581756940889115 322744234313622315073536=true := two m350 c351
def n353 : NCover := .two q327 n352
theorem m353 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n353 29728052424945783352347 161372117156811157536768=true := two c327 m352
def n355 : NCover := .two n353 q354
theorem m355 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n355 29728052424945783352347 80686058578405578768384=true := two m353 c354
def n357 : NCover := .two n355 q356
theorem m357 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n357 29728052424945783352347 40343029289202789384192=true := two m355 c356
def n358 : NCover := .two q326 n357
theorem m358 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n358 9556537780344388660251 20171514644601394692096=true := two c326 m357
def n360 : NCover := .two n358 q359
theorem m360 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n360 9556537780344388660251 10085757322300697346048=true := two m358 c359
def n361 : NCover := .two n325 n360
theorem m361 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n361 4513659119194039987227 5042878661150348673024=true := two m325 m360
def n362 : NCover := .two q314 n361
theorem m362 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n362 1992219788618865650715 2521439330575174336512=true := two c314 m361
def n363 : NCover := .two q313 n362
theorem m363 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n363 731500123331278482459 1260719665287587168256=true := two c313 m362
def n364 : NCover := .two q312 n363
theorem m364 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n364 101140290687484898331 630359832643793584128=true := two c312 m363
def n366 : NCover := .two n364 q365
theorem m366 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n366 101140290687484898331 315179916321896792064=true := two m364 c365
def n368 : NCover := .two n366 q367
theorem m368 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n368 101140290687484898331 157589958160948396032=true := two m366 c367
def n369 : NCover := .two q311 n368
theorem m369 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n369 22345311607010700315 78794979080474198016=true := two c311 m368
def n371 : NCover := .two n369 q370
theorem m371 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n371 22345311607010700315 39397489540237099008=true := two m369 c370
def n372 : NCover := .two q310 n371
theorem m372 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n372 2646566836892150811 19698744770118549504=true := two c310 m371
def n374 : NCover := .two n372 q373
theorem m374 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n374 2646566836892150811 9849372385059274752=true := two m372 c373
def n376 : NCover := .two n374 q375
theorem m376 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n376 2646566836892150811 4924686192529637376=true := two m374 c375
def n377 : NCover := .two q309 n376
theorem m377 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n377 184223740627332123 2462343096264818688=true := two c309 m376
def n379 : NCover := .two n377 q378
theorem m379 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n379 184223740627332123 1231171548132409344=true := two m377 c378
def n381 : NCover := .two n379 q380
theorem m381 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n381 184223740627332123 615585774066204672=true := two m379 c380
def n383 : NCover := .two n381 q382
theorem m383 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n383 184223740627332123 307792887033102336=true := two m381 c382
def n384 : NCover := .two q308 n383
theorem m384 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n384 30327297110780955 153896443516551168=true := two c308 m383
def n386 : NCover := .two n384 q385
theorem m386 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n386 30327297110780955 76948221758275584=true := two m384 c385
def n392 : NCover := .two q390 q391
theorem m392 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n392 1146076512605776923 1231171548132409344=true := two c390 c391
def n393 : NCover := .two q389 n392
theorem m393 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n393 530490738539572251 615585774066204672=true := two c389 m392
def n394 : NCover := .two q388 n393
theorem m394 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n394 222697851506469915 307792887033102336=true := two c388 m393
def n395 : NCover := .two q387 n394
theorem m395 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n395 68801407989918747 153896443516551168=true := two c387 m394
def n399 : NCover := .two q397 q398
theorem m399 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n399 299646073264745499 1231171548132409344=true := two c397 c398
def n401 : NCover := .two n399 q400
theorem m401 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n401 299646073264745499 615585774066204672=true := two m399 c400
def n403 : NCover := .two n401 q402
theorem m403 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n403 299646073264745499 307792887033102336=true := two m401 c402
def n404 : NCover := .two q396 n403
theorem m404 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n404 145749629748194331 153896443516551168=true := two c396 m403
def n405 : NCover := .two n395 n404
theorem m405 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n405 68801407989918747 76948221758275584=true := two m395 m404
def n406 : NCover := .two n386 n405
theorem m406 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n406 30327297110780955 38474110879137792=true := two m386 m405
def n407 : NCover := .two n307 n406
theorem m407 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n407 11090241671212059 19237055439568896=true := two m307 m406
def n408 : NCover := .two q252 n407
theorem m408 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n408 1471713951427611 9618527719784448=true := two c252 m407
def n410 : NCover := .two n408 q409
theorem m410 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n410 1471713951427611 4809263859892224=true := two m408 c409
def n412 : NCover := .two n410 q411
theorem m412 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n412 1471713951427611 2404631929946112=true := two m410 c411
def n413 : NCover := .two n251 n412
theorem m413 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n413 269397986454555 1202315964973056=true := two m251 m412
def n415 : NCover := .two n413 q414
theorem m415 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n415 269397986454555 601157982486528=true := two m413 c414
def n417 : NCover := .two n415 q416
theorem m417 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n417 269397986454555 300578991243264=true := two m415 c416
def n418 : NCover := .two q232 n417
theorem m418 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n418 119108490832923 150289495621632=true := two c232 m417
def n419 : NCover := .two q231 n418
theorem m419 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n419 43963743022107 75144747810816=true := two c231 m418
def n420 : NCover := .two q230 n419
theorem m420 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n420 6391369116699 37572373905408=true := two c230 m419
def n422 : NCover := .two n420 q421
theorem m422 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n422 6391369116699 18786186952704=true := two m420 c421
def n424 : NCover := .two n422 q423
theorem m424 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n424 6391369116699 9393093476352=true := two m422 c423
def n425 : NCover := .two q229 n424
theorem m425 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n425 1694822378523 4696546738176=true := two c229 m424
def n427 : NCover := .two n425 q426
theorem m427 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n427 1694822378523 2348273369088=true := two m425 c426
def n428 : NCover := .two q228 n427
theorem m428 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n428 520685693979 1174136684544=true := two c228 m427
def n430 : NCover := .two n428 q429
theorem m430 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n430 520685693979 587068342272=true := two m428 c429
def n431 : NCover := .two q227 n430
theorem m431 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n431 227151522843 293534171136=true := two c227 m430
def n432 : NCover := .two q226 n431
theorem m432 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n432 80384437275 146767085568=true := two c226 m431
def n433 : NCover := .two q225 n432
theorem m433 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n433 7000894491 73383542784=true := two c225 m432
def n435 : NCover := .two n433 q434
theorem m435 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n435 7000894491 36691771392=true := two m433 c434
def n437 : NCover := .two n435 q436
theorem m437 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n437 7000894491 18345885696=true := two m435 c436
def n439 : NCover := .two n437 q438
theorem m439 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n439 7000894491 9172942848=true := two m437 c438
def n440 : NCover := .two q224 n439
theorem m440 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n440 2414423067 4586471424=true := two c224 m439
def n441 : NCover := .two n223 n440
theorem m441 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n441 121187355 2293235712=true := two m223 m440
def n446 : NCover := .two q444 q445
theorem m446 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n446 21906926619 36691771392=true := two c444 c445
def n447 : NCover := .two q443 n446
theorem m447 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n447 3561040923 18345885696=true := two c443 m446
def n449 : NCover := .two n447 q448
theorem m449 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n449 3561040923 9172942848=true := two m447 c448
def n451 : NCover := .two n449 q450
theorem m451 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n451 3561040923 4586471424=true := two m449 c450
def n452 : NCover := .two q442 n451
theorem m452 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n452 1267805211 2293235712=true := two c442 m451
def n453 : NCover := .two n441 n452
theorem m453 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n453 121187355 1146617856=true := two m441 m452
def n455 : NCover := .two n453 q454
theorem m455 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n455 121187355 573308928=true := two m453 c454
def n457 : NCover := .two n455 q456
theorem m457 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n457 121187355 286654464=true := two m455 c456
def n459 : NCover := .two n457 q458
theorem m459 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n459 121187355 143327232=true := two m457 c458
def n460 : NCover := .two q164 n459
theorem m460 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n460 49523739 71663616=true := two c164 m459
def n461 : NCover := .two q163 n460
theorem m461 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n461 13691931 35831808=true := two c163 m460
def n463 : NCover := .two n461 q462
theorem m463 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n463 13691931 17915904=true := two m461 c462
def n464 : NCover := .two q162 n463
theorem m464 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n464 4733979 8957952=true := two c162 m463
def n465 : NCover := .two n161 n464
theorem m465 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n465 255003 4478976=true := two m161 m464
def n467 : NCover := .two n465 q466
theorem m467 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n467 255003 2239488=true := two m465 c466
def n482 : NCover := .two q480 q481
theorem m482 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n482 388735749655323 601157982486528=true := two c480 c481
def n483 : NCover := .two q479 n482
theorem m483 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n483 88156758412059 300578991243264=true := two c479 m482
def n485 : NCover := .two n483 q484
theorem m485 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n485 88156758412059 150289495621632=true := two m483 c484
def n486 : NCover := .two q478 n485
theorem m486 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n486 13012010601243 75144747810816=true := two c478 m485
def n488 : NCover := .two n486 q487
theorem m488 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n488 13012010601243 37572373905408=true := two m486 c487
def n490 : NCover := .two n488 q489
theorem m490 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n490 13012010601243 18786186952704=true := two m488 c489
def n491 : NCover := .two q477 n490
theorem m491 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n491 3618917124891 9393093476352=true := two c477 m490
def n503 : NCover := .two q501 q502
theorem m503 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n503 66417486341671707 307792887033102336=true := two c501 c502
def n505 : NCover := .two n503 q504
theorem m505 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n505 66417486341671707 153896443516551168=true := two m503 c504
def n507 : NCover := .two n505 q506
theorem m507 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n507 66417486341671707 76948221758275584=true := two m505 c506
def n508 : NCover := .two q500 n507
theorem m508 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n508 27943375462533915 38474110879137792=true := two c500 m507
def n509 : NCover := .two q499 n508
theorem m509 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n509 8706320022965019 19237055439568896=true := two c499 m508
def n511 : NCover := .two n509 q510
theorem m511 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n511 8706320022965019 9618527719784448=true := two m509 c510
def n512 : NCover := .two q498 n511
theorem m512 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n512 3897056163072795 4809263859892224=true := two c498 m511
def n513 : NCover := .two q497 n512
theorem m513 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n513 1492424233126683 2404631929946112=true := two c497 m512
def n514 : NCover := .two q496 n513
theorem m514 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n514 290108268153627 1202315964973056=true := two c496 m513
def n516 : NCover := .two n514 q515
theorem m516 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n516 290108268153627 601157982486528=true := two m514 c515
def n518 : NCover := .two n516 q517
theorem m518 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n518 290108268153627 300578991243264=true := two m516 c517
def n519 : NCover := .two q495 n518
theorem m519 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n519 139818772531995 150289495621632=true := two c495 m518
def n520 : NCover := .two q494 n519
theorem m520 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n520 64674024721179 75144747810816=true := two c494 m519
def n521 : NCover := .two q493 n520
theorem m521 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n521 27101650815771 37572373905408=true := two c493 m520
def n522 : NCover := .two q492 n521
theorem m522 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n522 8315463863067 18786186952704=true := two c492 m521
def n524 : NCover := .two n522 q523
theorem m524 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n524 8315463863067 9393093476352=true := two m522 c523
def n525 : NCover := .two n491 n524
theorem m525 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n525 3618917124891 4696546738176=true := two m491 m524
def n526 : NCover := .two q476 n525
theorem m526 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n526 1270643755803 2348273369088=true := two c476 m525
def n527 : NCover := .two q475 n526
theorem m527 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n527 96507071259 1174136684544=true := two c475 m526
def n532 : NCover := .two q530 q531
theorem m532 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n532 4205985467163 4696546738176=true := two c530 c531
def n533 : NCover := .two q529 n532
theorem m533 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n533 1857712098075 2348273369088=true := two c529 m532
def n534 : NCover := .two q528 n533
theorem m534 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n534 683575413531 1174136684544=true := two c528 m533
def n535 : NCover := .two n527 n534
theorem m535 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n535 96507071259 587068342272=true := two m527 m534
def n537 : NCover := .two n535 q536
theorem m537 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n537 96507071259 293534171136=true := two m535 c536
def n540 : NCover := .two q538 q539
theorem m540 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n540 243274156827 293534171136=true := two c538 c539
def n541 : NCover := .two n537 n540
theorem m541 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n541 96507071259 146767085568=true := two m537 m540
def n542 : NCover := .two q474 n541
theorem m542 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n542 23123528475 73383542784=true := two c474 m541
def n544 : NCover := .two n542 q543
theorem m544 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n544 23123528475 36691771392=true := two m542 c543
def n545 : NCover := .two q473 n544
theorem m545 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n545 4777642779 18345885696=true := two c473 m544
def n547 : NCover := .two n545 q546
theorem m547 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n547 4777642779 9172942848=true := two m545 c546
def n548 : NCover := .two q472 n547
theorem m548 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n548 191171355 4586471424=true := two c472 m547
def n556 : NCover := .two q554 q555
theorem m556 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n556 1965494176539 2348273369088=true := two c554 c555
def n557 : NCover := .two q553 n556
theorem m557 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n557 791357491995 1174136684544=true := two c553 m556
def n558 : NCover := .two q552 n557
theorem m558 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n558 204289149723 587068342272=true := two c552 m557
def n560 : NCover := .two n558 q559
theorem m560 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n560 204289149723 293534171136=true := two m558 c559
def n561 : NCover := .two q551 n560
theorem m561 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n561 57522064155 146767085568=true := two c551 m560
def n563 : NCover := .two n561 q562
theorem m563 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n563 57522064155 73383542784=true := two m561 c562
def n564 : NCover := .two q550 n563
theorem m564 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n564 20830292763 36691771392=true := two c550 m563
def n565 : NCover := .two q549 n564
theorem m565 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n565 2484407067 18345885696=true := two c549 m564
def n567 : NCover := .two n565 q566
theorem m567 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n567 2484407067 9172942848=true := two m565 c566
def n569 : NCover := .two n567 q568
theorem m569 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n569 2484407067 4586471424=true := two m567 c568
def n570 : NCover := .two n548 n569
theorem m570 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n570 191171355 2293235712=true := two m548 m569
def n572 : NCover := .two n570 q571
theorem m572 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n572 191171355 1146617856=true := two m570 c571
def n574 : NCover := .two n572 q573
theorem m574 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n574 191171355 573308928=true := two m572 c573
def n576 : NCover := .two n574 q575
theorem m576 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n576 191171355 286654464=true := two m574 c575
def n577 : NCover := .two q471 n576
theorem m577 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n577 47844123 143327232=true := two c471 m576
def n579 : NCover := .two n577 q578
theorem m579 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n579 47844123 71663616=true := two m577 c578
def n580 : NCover := .two q470 n579
theorem m580 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n580 12012315 35831808=true := two c470 m579
def n582 : NCover := .two n580 q581
theorem m582 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n582 12012315 17915904=true := two m580 c581
def n583 : NCover := .two q469 n582
theorem m583 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n583 3054363 8957952=true := two c469 m582
def n585 : NCover := .two n583 q584
theorem m585 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n585 3054363 4478976=true := two m583 c584
def n586 : NCover := .two q468 n585
theorem m586 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n586 814875 2239488=true := two c468 m585
def n592 : NCover := .two q590 q591
theorem m592 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n592 1793525019 4586471424=true := two c590 c591
def n594 : NCover := .two n592 q593
theorem m594 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n594 1793525019 2293235712=true := two m592 c593
def n595 : NCover := .two q589 n594
theorem m595 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n595 646907163 1146617856=true := two c589 m594
def n596 : NCover := .two q588 n595
theorem m596 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n596 73598235 573308928=true := two c588 m595
def n598 : NCover := .two n596 q597
theorem m598 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n598 73598235 286654464=true := two m596 c597
def n600 : NCover := .two n598 q599
theorem m600 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n600 73598235 143327232=true := two m598 c599
def n601 : NCover := .two q587 n600
theorem m601 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n601 1934619 71663616=true := two c587 m600
def n611 : NCover := .two q609 q610
theorem m611 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n611 17738679579 18345885696=true := two c609 c610
def n612 : NCover := .two q608 n611
theorem m612 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n612 8565736731 9172942848=true := two c608 m611
def n613 : NCover := .two q607 n612
theorem m613 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n613 3979265307 4586471424=true := two c607 m612
def n614 : NCover := .two q606 n613
theorem m614 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n614 1686029595 2293235712=true := two c606 m613
def n615 : NCover := .two q605 n614
theorem m615 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n615 539411739 1146617856=true := two c605 m614
def n618 : NCover := .two q616 q617
theorem m618 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n618 1112720667 1146617856=true := two c616 c617
def n619 : NCover := .two n615 n618
theorem m619 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n619 539411739 573308928=true := two m615 m618
def n620 : NCover := .two q604 n619
theorem m620 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n620 252757275 286654464=true := two c604 m619
def n621 : NCover := .two q603 n620
theorem m621 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n621 109430043 143327232=true := two c603 m620
def n622 : NCover := .two q602 n621
theorem m622 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n622 37766427 71663616=true := two c602 m621
def n623 : NCover := .two n601 n622
theorem m623 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n623 1934619 35831808=true := two m601 m622
def n625 : NCover := .two n623 q624
theorem m625 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n625 1934619 17915904=true := two m623 c624
def n635 : NCover := .two q633 q634
theorem m635 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n635 280000640283 2348273369088=true := two c633 c634
def n637 : NCover := .two n635 q636
theorem m637 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n637 280000640283 1174136684544=true := two m635 c636
def n639 : NCover := .two n637 q638
theorem m639 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n639 280000640283 587068342272=true := two m637 c638
def n641 : NCover := .two n639 q640
theorem m641 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n641 280000640283 293534171136=true := two m639 c640
def n642 : NCover := .two q632 n641
theorem m642 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n642 133233554715 146767085568=true := two c632 m641
def n643 : NCover := .two q631 n642
theorem m643 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n643 59850011931 73383542784=true := two c631 m642
def n644 : NCover := .two q630 n643
theorem m644 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n644 23158240539 36691771392=true := two c630 m643
def n645 : NCover := .two q629 n644
theorem m645 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n645 4812354843 18345885696=true := two c629 m644
def n647 : NCover := .two n645 q646
theorem m647 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n647 4812354843 9172942848=true := two m645 c646
def n648 : NCover := .two q628 n647
theorem m648 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n648 225883419 4586471424=true := two c628 m647
def n650 : NCover := .two n648 q649
theorem m650 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n650 225883419 2293235712=true := two m648 c649
def n652 : NCover := .two n650 q651
theorem m652 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n652 225883419 1146617856=true := two m650 c651
def n654 : NCover := .two n652 q653
theorem m654 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n654 225883419 573308928=true := two m652 c653
def n656 : NCover := .two n654 q655
theorem m656 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n656 225883419 286654464=true := two m654 c655
def n657 : NCover := .two q627 n656
theorem m657 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n657 82556187 143327232=true := two c627 m656
def n658 : NCover := .two q626 n657
theorem m658 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n658 10892571 71663616=true := two c626 m657
def n660 : NCover := .two n658 q659
theorem m660 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n660 10892571 35831808=true := two m658 c659
def n662 : NCover := .two n660 q661
theorem m662 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n662 10892571 17915904=true := two m660 c661
def n663 : NCover := .two n625 n662
theorem m663 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n663 1934619 8957952=true := two m625 m662
def n678 : NCover := .two q676 q677
theorem m678 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n678 931258439478555 1202315964973056=true := two c676 c677
def n679 : NCover := .two q675 n678
theorem m679 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n679 330100456992027 601157982486528=true := two c675 m678
def n680 : NCover := .two q674 n679
theorem m680 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n680 29521465748763 300578991243264=true := two c674 m679
def n682 : NCover := .two n680 q681
theorem m682 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n682 29521465748763 150289495621632=true := two m680 c681
def n688 : NCover := .two q686 q687
theorem m688 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n688 5815667047181595 9618527719784448=true := two c686 c687
def n689 : NCover := .two q685 n688
theorem m689 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n689 1006403187289371 4809263859892224=true := two c685 m688
def n691 : NCover := .two n689 q690
theorem m691 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n691 1006403187289371 2404631929946112=true := two m689 c690
def n693 : NCover := .two n691 q692
theorem m693 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n693 1006403187289371 1202315964973056=true := two m691 c692
def n694 : NCover := .two q684 n693
theorem m694 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n694 405245204802843 601157982486528=true := two c684 m693
def n695 : NCover := .two q683 n694
theorem m695 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n695 104666213559579 300578991243264=true := two c683 m694
def n697 : NCover := .two n695 q696
theorem m697 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n697 104666213559579 150289495621632=true := two m695 c696
def n698 : NCover := .two n682 n697
theorem m698 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n698 29521465748763 75144747810816=true := two m682 m697
def n700 : NCover := .two n698 q699
theorem m700 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n700 29521465748763 37572373905408=true := two m698 c699
def n701 : NCover := .two q673 n700
theorem m701 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n701 10735278796059 18786186952704=true := two c673 m700
def n702 : NCover := .two q672 n701
theorem m702 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n702 1342185319707 9393093476352=true := two c672 m701
def n704 : NCover := .two n702 q703
theorem m704 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n704 1342185319707 4696546738176=true := two m702 c703
def n706 : NCover := .two n704 q705
theorem m706 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n706 1342185319707 2348273369088=true := two m704 c705
def n707 : NCover := .two q671 n706
theorem m707 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n707 168048635163 1174136684544=true := two c671 m706
def n709 : NCover := .two n707 q708
theorem m709 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n709 168048635163 587068342272=true := two m707 c708
def n712 : NCover := .two q710 q711
theorem m712 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n712 461582806299 4696546738176=true := two c710 c711
def n714 : NCover := .two n712 q713
theorem m714 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n714 461582806299 2348273369088=true := two m712 c713
def n716 : NCover := .two n714 q715
theorem m716 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n716 461582806299 1174136684544=true := two m714 c715
def n718 : NCover := .two n716 q717
theorem m718 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n718 461582806299 587068342272=true := two m716 c717
def n719 : NCover := .two n709 n718
theorem m719 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n719 168048635163 293534171136=true := two m709 m718
def n720 : NCover := .two q670 n719
theorem m720 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n720 21281549595 146767085568=true := two c670 m719
def n722 : NCover := .two n720 q721
theorem m722 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n722 21281549595 73383542784=true := two m720 c721
def n724 : NCover := .two n722 q723
theorem m724 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n724 21281549595 36691771392=true := two m722 c723
def n725 : NCover := .two q669 n724
theorem m725 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n725 2935663899 18345885696=true := two c669 m724
def n727 : NCover := .two n725 q726
theorem m727 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n727 2935663899 9172942848=true := two m725 c726
def n729 : NCover := .two n727 q728
theorem m729 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n729 2935663899 4586471424=true := two m727 c728
def n730 : NCover := .two q668 n729
theorem m730 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n730 642428187 2293235712=true := two c668 m729
def n732 : NCover := .two n730 q731
theorem m732 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n732 642428187 1146617856=true := two m730 c731
def n733 : NCover := .two q667 n732
theorem m733 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n733 69119259 573308928=true := two c667 m732
def n735 : NCover := .two n733 q734
theorem m735 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n735 69119259 286654464=true := two m733 c734
def n737 : NCover := .two n735 q736
theorem m737 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n737 69119259 143327232=true := two m735 c736
def n739 : NCover := .two n737 q738
theorem m739 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n739 69119259 71663616=true := two m737 c738
def n740 : NCover := .two q666 n739
theorem m740 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n740 33287451 35831808=true := two c666 m739
def n741 : NCover := .two q665 n740
theorem m741 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n741 15371547 17915904=true := two c665 m740
def n742 : NCover := .two q664 n741
theorem m742 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n742 6413595 8957952=true := two c664 m741
def n743 : NCover := .two n663 n742
theorem m743 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n743 1934619 4478976=true := two m663 m742
def n748 : NCover := .two q746 q747
theorem m748 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n748 42591679 143327232=true := two c746 c747
def n750 : NCover := .two n748 q749
theorem m750 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n750 42591679 71663616=true := two m748 c749
def n751 : NCover := .two q745 n750
theorem m751 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n751 6759871 35831808=true := two c745 m750
def n753 : NCover := .two n751 q752
theorem m753 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n753 6759871 17915904=true := two m751 c752
def n756 : NCover := .two q754 q755
theorem m756 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n756 15717823 35831808=true := two c754 c755
def n758 : NCover := .two n756 q757
theorem m758 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n758 15717823 17915904=true := two m756 c757
def n759 : NCover := .two n753 n758
theorem m759 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n759 6759871 8957952=true := two m753 m758
def n760 : NCover := .two q744 n759
theorem m760 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n760 2280895 4478976=true := two c744 m759
def n764 : NCover := .two q762 q763
theorem m764 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n764 33965503 63700992=true := two c762 c763
def n765 : NCover := .two q761 n764
theorem m765 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n765 2115007 31850496=true := two c761 m764
def n767 : NCover := .two n765 q766
theorem m767 : gSafe (TriplingClockTwoNine.marks ++ [(576,460),(288,82)]) 38 38 n767 2115007 15925248=true := two m765 c766

/-- An accepted cover of the cell `393243 + 559872 k` (278 leaves). -/
theorem cell_393243 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 393243 559872=true := ⟨n29,m29⟩
/-- An accepted cover of the cell `478491 + 1492992 k` (1324 leaves). -/
theorem cell_478491 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 478491 1492992=true := ⟨n148,m148⟩
/-- An accepted cover of the cell `255003 + 2239488 k` (2172 leaves). -/
theorem cell_255003 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 255003 2239488=true := ⟨n467,m467⟩
/-- An accepted cover of the cell `814875 + 2239488 k` (1055 leaves). -/
theorem cell_814875 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 814875 2239488=true := ⟨n586,m586⟩
/-- An accepted cover of the cell `1934619 + 4478976 k` (1208 leaves). -/
theorem cell_1934619 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 1934619 4478976=true := ⟨n743,m743⟩
/-- An accepted cover of the cell `2280895 + 4478976 k` (377 leaves). -/
theorem cell_2280895 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 2280895 4478976=true := ⟨n760,m760⟩
/-- An accepted cover of the cell `2115007 + 15925248 k` (82 leaves). -/
theorem cell_2115007 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 2115007 15925248=true := ⟨n767,m767⟩
/-- An accepted cover of the cell `286281151 + 286654464 k` (24 leaves). -/
theorem cell_286281151 : ∃ t : NCover, gSafe TriplingRow314ChargedLists.eightCommon82 38 38 t 286281151 286654464=true := ⟨q768,c768⟩

end CollatzConjecture.TriplingEightCommon82Cells
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_393243
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_478491
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_255003
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_814875
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_1934619
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_2280895
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_2115007
#print axioms CollatzConjecture.TriplingEightCommon82Cells.cell_286281151
