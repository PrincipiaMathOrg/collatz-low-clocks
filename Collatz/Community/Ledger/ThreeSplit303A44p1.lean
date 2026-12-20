import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 height 44 by a cofactor split: part 1 of 3 (classes 1 to 31)

The 93 classes of `ThreeSplit303A44` are split across 3 files only for the server's file size
limit. Each part is self contained and proves `cls<j>`, the label link on one class;
the assembly file `ThreeSplit303A44` proves the row callback from them and contains the Lean proof
that the classes partition the odd cofactors. See `ThreeSplit303A44` for the construction. -/

namespace CollatzConjecture.ThreeSplit303A44p1
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000

/-! ## The forced words, checked by `decide`: `394` runs -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d1 : Rn 5 345191655700 32361717722 1 := by decide
theorem d2 : Rn 5 3106724901299 2621299135472 3 := by decide
theorem d3 : Rn 5 345191655701 32361717722 1 := by decide
theorem d4 : Rn 5 1035574967099 2621299135472 4 := by decide
theorem d5 : Rn 6 648541898587 2462432521202 5 := by decide
theorem d6 : Rn 6 5836877087282 2462432521198 3 := by decide
theorem d7 : Rn 36 145592948883700 30400401497 15 := by decide
theorem d8 : Rn 36 1310336539953299 2462432521198 17 := by decide
theorem d9 : Rn 35 72796474442251 7387297563637 20 := by decide
theorem d10 : Rn 35 655168269980258 30400401497 13 := by decide
theorem d11 : Rn 15 12298276002907 7387297563637 9 := by decide
theorem d12 : Rn 15 110684484026162 273603613468 4 := by decide
theorem d13 : Rn 42 115036404056155 66485678072285 26 := by decide
theorem d14 : Rn 42 1035327636505394 273603613468 19 := by decide
theorem d15 : Rn 8 23347508349115 22161892690763 5 := by decide
theorem d16 : Rn 8 210127575142034 66485678072285 4 := by decide
theorem d17 : Rn 15 110684484025435 22161892690762 8 := by decide
theorem d18 : Rn 15 996160356228914 22161892690763 6 := by decide
theorem d19 : Rn 26 103649667711058 22161892690762 15 := by decide
theorem d20 : Rn 26 932847009399521 199457034216851 15 := by decide
theorem d21 : Rn 23 116605876174939 199457034216851 15 := by decide
theorem d22 : Rn 23 1049452885574450 2462432521196 9 := by decide
theorem d23 : Rn 5 972812847881 2462432521202 4 := by decide
theorem d24 : Rn 5 2918438543639 2462432521196 3 := by decide
theorem d25 : Rn 6 10460353204 1470987170 2 := by decide
theorem d26 : Rn 6 94143178835 119149960715 4 := by decide
theorem d27 : Rn 44 2473901163028 54481007 18 := by decide
theorem d28 : Rn 44 22265110467251 1470987170 19 := by decide
theorem d29 : Rn 26 185752091179 54481007 9 := by decide
theorem d30 : Rn 26 1671768820610 490329053 9 := by decide
theorem d31 : Rn 36 28991029042 13238884523 22 := by decide
theorem d32 : Rn 36 260919261377 490329053 17 := by decide
theorem d33 : Rn 6 31381059611 119149960715 5 := by decide
theorem d34 : Rn 6 94143178829 13238884523 2 := by decide
theorem d35 : Rn 36 77493021179995 35387538328811 22 := by decide
theorem d36 : Rn 36 697437190619954 1310649567736 17 := by decide
theorem d37 : Rn 9 8284599736786 11795846109608 6 := by decide
theorem d38 : Rn 9 74561397631073 35387538328811 5 := by decide
theorem d39 : Rn 28 73557828698203 35387538328813 17 := by decide
theorem d40 : Rn 28 662020458283826 11795846109608 14 := by decide
theorem d41 : Rn 39 68882685493330 35387538328813 24 := by decide
theorem d42 : Rn 39 619944169439969 11795846109605 21 := by decide
theorem d43 : Rn 31 65384736620626 955463534878004 22 := by decide
theorem d44 : Rn 31 588462629585633 11795846109605 16 := by decide
theorem d45 : Rn 20 69822470209627 955463534878004 15 := by decide
theorem d46 : Rn 20 628402231886642 1310649567734 7 := by decide
theorem d47 : Rn 6 1035574967099 1310649567736 4 := by decide
theorem d48 : Rn 6 3106724901293 1310649567734 3 := by decide
theorem d49 : Rn 34 15850845241435 2345228676529451 26 := by decide
theorem d50 : Rn 34 142657607172914 39716653568 14 := by decide
theorem d51 : Rn 29 40122452017387 9651146816996 17 := by decide
theorem d52 : Rn 29 361102068156482 2345228676529451 20 := by decide
theorem d53 : Rn 37 14089640214610 86860321352972 25 := by decide
theorem d54 : Rn 37 126806761931489 9651146816996 21 := by decide
theorem d55 : Rn 21 38084983750891 357449882111 9 := by decide
theorem d56 : Rn 21 342764853758018 86860321352972 12 := by decide
theorem d57 : Rn 6 282429536483 39716653568 2 := by decide
theorem d58 : Rn 6 847288609445 357449882111 3 := by decide
theorem d59 : Rn 42 139156940390932 12258226412 18 := by decide
theorem d60 : Rn 42 1252412463518387 330972113065 19 := by decide
theorem d61 : Rn 29 1375941427444 454008386 11 := by decide
theorem d62 : Rn 29 12383472846995 12258226412 12 := by decide
theorem d63 : Rn 31 5503765707019 454008386 11 := by decide
theorem d64 : Rn 31 49533891363170 992916338876 16 := by decide
theorem d65 : Rn 39 1932735282580 2978749017575 25 := by decide
theorem d66 : Rn 39 17394617543219 992916338876 22 := by decide
theorem d67 : Rn 26 125382662553682 26808741158176 15 := by decide
theorem d68 : Rn 26 1128443962983137 2978749017575 11 := by decide
theorem d69 : Rn 45 123695058124882 723836011270763 30 := by decide
theorem d70 : Rn 45 1113255523123937 26808741158176 25 := by decide
theorem d71 : Rn 34 132090377011291 723836011270763 23 := by decide
theorem d72 : Rn 34 1188813393101618 110324037688 13 := by decide
theorem d73 : Rn 6 784526490227 330972113065 3 := by decide
theorem d74 : Rn 6 2353579470677 110324037688 1 := by decide
theorem d75 : Rn 34 100388686528603 4951038317093126 25 := by decide
theorem d76 : Rn 34 903498178757426 2263849253360 16 := by decide
theorem d77 : Rn 29 254108862775531 6791547760073 15 := by decide
theorem d78 : Rn 29 2286979764979778 4951038317093126 19 := by decide
theorem d79 : Rn 37 89234388025426 61123929840659 23 := by decide
theorem d80 : Rn 37 803109492228833 6791547760073 19 := by decide
theorem d81 : Rn 26 95290823540827 61123929840659 16 := by decide
theorem d82 : Rn 26 857617411867442 754616417786 10 := by decide
theorem d83 : Rn 6 1788720397715 2263849253360 4 := by decide
theorem d84 : Rn 6 5366161193141 754616417786 2 := by decide
theorem d85 : Rn 24 6269133127771 16085244695134 16 := by decide
theorem d86 : Rn 24 56422198149938 1787249410577 12 := by decide
theorem d87 : Rn 27 5572562780242 16085244695147 18 := by decide
theorem d88 : Rn 27 50153065022177 16085244695134 16 := by decide
theorem d89 : Rn 45 24739011625339 817215094 19 := by decide
theorem d90 : Rn 45 222651104628050 16085244695147 26 := by decide
theorem d91 : Rn 33 4403012565547 198583267841 18 := by decide
theorem d92 : Rn 33 39627113089922 817215094 11 := by decide
theorem d93 : Rn 9 3765727153108 198583267841 3 := by decide
theorem d94 : Rn 9 33891544377971 16085244695015 5 := by decide
theorem d95 : Rn 36 11741366845522 16085244695015 23 := by decide
theorem d96 : Rn 36 105672301609697 595749803519 18 := by decide
theorem d97 : Rn 6 156905298047 1787249410577 6 := by decide
theorem d98 : Rn 6 470715894137 595749803519 4 := by decide
theorem d99 : Rn 24 36360972140635 93294419230628 16 := by decide
theorem d100 : Rn 24 327248749265714 383927651155 9 := by decide
theorem d101 : Rn 27 32320864125010 3455348860394 15 := by decide
theorem d102 : Rn 27 290887777125089 93294419230628 16 := by decide
theorem d103 : Rn 29 43094485499995 279883257691772 20 := by decide
theorem d104 : Rn 29 387850369499954 3455348860394 14 := by decide
theorem d105 : Rn 40 40355512713298 279883257691772 27 := by decide
theorem d106 : Rn 40 363199614419681 1151782953464 20 := by decide
theorem d107 : Rn 9 21841217487892 1151782953464 3 := by decide
theorem d108 : Rn 9 196570957391027 31098139743503 4 := by decide
theorem d109 : Rn 36 68099927703634 31098139743503 22 := by decide
theorem d110 : Rn 36 612899349332705 1151782953463 17 := by decide
theorem d111 : Rn 6 910050728663 383927651155 3 := by decide
theorem d112 : Rn 6 2730152185985 1151782953463 3 := by decide
theorem d113 : Rn 45 133590662775316 119149960715 22 := by decide
theorem d114 : Rn 45 1202315964977843 357449882111 21 := by decide
theorem d115 : Rn 43 100192997081332 119149960715 21 := by decide
theorem d116 : Rn 43 901736973731987 28953440450885 24 := by decide
theorem d117 : Rn 13 36150980669659 28953440450885 8 := by decide
theorem d118 : Rn 13 325358826026930 1072349646329 3 := by decide
theorem d119 : Rn 33 71328803586139 7035686029556063 25 := by decide
theorem d120 : Rn 33 641959232275250 1072349646329 15 := by decide
theorem d121 : Rn 44 66795331387474 7035686029556063 32 := by decide
theorem d122 : Rn 44 601157982487265 3217048938983 23 := by decide
theorem d123 : Rn 6 2541865828331 3217048938983 4 := by decide
theorem d124 : Rn 24 8776786378843 67558027719275 17 := by decide
theorem d125 : Rn 24 78991077409586 30890730553 8 := by decide
theorem d126 : Rn 27 7801587892306 22519342573103 18 := by decide
theorem d127 : Rn 27 70214291030753 67558027719275 17 := by decide
theorem d128 : Rn 45 34634616275323 30890730554 22 := by decide
theorem d129 : Rn 45 311711546477906 22519342573103 26 := by decide
theorem d130 : Rn 45 34634616275035 22519342572914 28 := by decide
theorem d131 : Rn 45 311711546475314 30890730554 20 := by decide
theorem d132 : Rn 29 31206351568978 7506447524305 17 := by decide
theorem d133 : Rn 29 280857164120801 22519342572914 16 := by decide
theorem d134 : Rn 18 33324360781915 7506447524305 10 := by decide
theorem d135 : Rn 18 299919247037234 834049724923 6 := by decide
theorem d136 : Rn 26 35107145515099 2502149174768 14 := by decide
theorem d137 : Rn 26 315964309635890 834049724923 11 := by decide
theorem d138 : Rn 23 39495538704475 7506447524302 13 := by decide
theorem d139 : Rn 23 355459848340274 2502149174768 10 := by decide
theorem d140 : Rn 26 35107145515090 22519342572908 16 := by decide
theorem d141 : Rn 26 315964309635809 7506447524302 13 := by decide
theorem d142 : Rn 45 34634616275026 608022249468548 31 := by decide
theorem d143 : Rn 45 311711546475233 22519342572908 26 := by decide
theorem d144 : Rn 34 36985305563227 608022249468548 24 := by decide
theorem d145 : Rn 34 332867750069042 834049724924 16 := by decide
theorem d146 : Rn 6 219667417265 30890730553 2 := by decide
theorem d147 : Rn 6 659002251791 834049724924 4 := by decide
theorem d148 : Rn 31 77272870551796 57368499599 13 := by decide
theorem d149 : Rn 31 695455834966163 516316496381 13 := by decide
theorem d150 : Rn 41 108542413505908 708253082 15 := by decide
theorem d151 : Rn 41 976881721553171 57368499599 17 := by decide
theorem d152 : Rn 31 35332816852 1548949489139 23 := by decide
theorem d153 : Rn 31 317995351667 708253082 14 := by decide
theorem d154 : Rn 16 139248221838427 125464908620261 10 := by decide
theorem d155 : Rn 16 1253233996545842 1548949489139 4 := by decide
theorem d156 : Rn 27 130397969055826 125464908620261 17 := by decide
theorem d157 : Rn 27 1173581721502433 376394725860770 16 := by decide
theorem d158 : Rn 24 146697715187803 376394725860770 16 := by decide
theorem d159 : Rn 24 1320279436690226 13940545402253 11 := by decide
theorem d160 : Rn 6 1223861324753 516316496381 3 := by decide
theorem d161 : Rn 6 3671583974255 13940545402253 5 := by decide
theorem d162 : Rn 37 39920647274587 9114971993795 22 := by decide
theorem d163 : Rn 37 359285825471282 337591555327 17 := by decide
theorem d164 : Rn 31 50524569206875 27344915981372 19 := by decide
theorem d165 : Rn 31 454721122861874 9114971993795 16 := by decide
theorem d166 : Rn 34 44910728183890 27344915981374 21 := by decide
theorem d167 : Rn 34 404196553655009 27344915981372 19 := by decide
theorem d168 : Rn 26 42630105268306 82034747944130 17 := by decide
theorem d169 : Rn 26 383670947414753 27344915981374 14 := by decide
theorem d170 : Rn 45 42056319762514 27344915981378 28 := by decide
theorem d171 : Rn 45 378506877862625 82034747944130 27 := by decide
theorem d172 : Rn 34 44910728183899 27344915981378 21 := by decide
theorem d173 : Rn 34 404196553655090 27344915981405 19 := by decide
theorem d174 : Rn 29 37893426905179 3038323997932 16 := by decide
theorem d175 : Rn 29 341040842146610 27344915981405 16 := by decide
theorem d176 : Rn 40 35485019799634 3038323997932 23 := by decide
theorem d177 : Rn 40 319365178196705 3038323997933 21 := by decide
theorem d178 : Rn 7 533478013355 337591555327 4 := by decide
theorem d179 : Rn 7 1600434040061 3038323997933 5 := by decide
theorem d180 : Rn 37 190210142896219 130290482028710 23 := by decide
theorem d181 : Rn 37 1711891286065970 4825573408475 18 := by decide
theorem d182 : Rn 10 20334926626642 43430160676243 7 := by decide
theorem d183 : Rn 10 183014339639777 130290482028710 6 := by decide
theorem d184 : Rn 29 180551034077275 43430160676238 17 := by decide
theorem d185 : Rn 29 1624959306695474 43430160676243 15 := by decide
theorem d186 : Rn 40 169075682574418 43430160676238 24 := by decide
theorem d187 : Rn 40 1521681143169761 4825573408471 20 := by decide
theorem d188 : Rn 7 2541865828331 4825573408475 5 := by decide
theorem d189 : Rn 7 7625597484989 4825573408471 4 := by decide
theorem d190 : Rn 43 272747603165563 324352670803 21 := by decide
theorem d191 : Rn 43 2454728428490066 26272566335033 23 := by decide
theorem d192 : Rn 44 181831735443700 36039185648 20 := by decide
theorem d193 : Rn 44 1636485618993299 26272566335033 24 := by decide
theorem d194 : Rn 38 25570087798132 148309406 13 := by decide
theorem d195 : Rn 38 230130790183187 36039185648 16 := by decide
theorem d196 : Rn 27 12485394388 4004353961 16 := by decide
theorem d197 : Rn 27 112368549491 148309406 11 := by decide
theorem d198 : Rn 32 133177540564 973058012408 22 := by decide
theorem d199 : Rn 32 1198597865075 4004353961 15 := by decide
theorem d200 : Rn 7 1537671920843 324352670803 3 := by decide
theorem d201 : Rn 7 4613015762525 973058012408 3 := by decide
theorem d202 : Rn 38 530709781414420 83110775059 16 := by decide
theorem d203 : Rn 38 4776388032729779 2243990926574 17 := by decide
theorem d204 : Rn 42 314494685283691 249332325176 20 := by decide
theorem d205 : Rn 42 2830452167553218 83110775059 17 := by decide
theorem d206 : Rn 27 566729634742516 249332325176 10 := by decide
theorem d207 : Rn 27 5100566712682643 6731972779718 11 := by decide
theorem d208 : Rn 7 3546059735819 2243990926574 4 := by decide
theorem d209 : Rn 7 10638179207453 6731972779718 4 := by decide
theorem d210 : Rn 29 91390029594868 30155236969 11 := by decide
theorem d211 : Rn 29 822510266353811 271397132713 11 := by decide
theorem d212 : Rn 29 10154447732980 3350581886 11 := by decide
theorem d213 : Rn 29 91390029596819 30155236969 11 := by decide
theorem d214 : Rn 44 152144921493748 3350581886 18 := by decide
theorem d215 : Rn 44 1369304293443731 814191398138 21 := by decide
theorem d216 : Rn 7 1286623443971 271397132713 3 := by decide
theorem d217 : Rn 7 3859870331909 814191398138 3 := by decide
theorem d218 : Rn 35 184926527815924 2860252829 12 := by decide
theorem d219 : Rn 35 1664338750343315 2085124312304 16 := by decide
theorem d220 : Rn 33 190253629396 6255372936905 24 := by decide
theorem d221 : Rn 33 1712282664563 2860252829 15 := by decide
theorem d222 : Rn 10 79080270214699 6255372936905 4 := by decide
theorem d223 : Rn 10 711722431932290 168895069296434 5 := by decide
theorem d224 : Rn 28 351071455150162 168895069296434 17 := by decide
theorem d225 : Rn 28 3159643096351457 4560166871003654 18 := by decide
theorem d226 : Rn 25 394955387043931 4560166871003654 18 := by decide
theorem d227 : Rn 25 3554598483395378 695041437434 8 := by decide
theorem d228 : Rn 7 3295011258947 2085124312304 4 := by decide
theorem d229 : Rn 7 9885033776837 695041437434 2 := by decide
theorem d230 : Rn 25 46391585144923 178546216113688 17 := by decide
theorem d231 : Rn 25 417524266304306 6612822819029 12 := by decide
theorem d232 : Rn 28 41236964573266 59515405371236 18 := by decide
theorem d233 : Rn 28 371132681159393 178546216113688 17 := by decide
theorem d234 : Rn 46 183068686025083 27213262631 21 := by decide
theorem d235 : Rn 46 1647618174225746 59515405371236 26 := by decide
theorem d236 : Rn 40 25744033970731 2204274273005 23 := by decide
theorem d237 : Rn 40 231696305736578 27213262631 17 := by decide
theorem d238 : Rn 35 195493757976658 535638648340225 23 := by decide
theorem d239 : Rn 35 1759443821789921 2204274273005 16 := by decide
theorem d240 : Rn 24 208762133151835 535638648340225 16 := by decide
theorem d241 : Rn 24 1878859198366514 19838468457047 11 := by decide
theorem d242 : Rn 8 2322198411067 734758091002 4 := by decide
theorem d243 : Rn 8 20899785699602 19838468457047 5 := by decide
theorem d244 : Rn 7 1161099205535 6612822819029 6 := by decide
theorem d245 : Rn 7 3483297616601 734758091002 3 := by decide
theorem d246 : Rn 17 120205729963099 54153657139520 10 := by decide
theorem d247 : Rn 17 1081851569667890 6017073015503 6 := by decide
theorem d248 : Rn 39 316234147037419 54153657139520 23 := by decide
theorem d249 : Rn 39 2846107323336770 54153657139519 21 := by decide
theorem d250 : Rn 44 124932008706139 54153657139519 27 := by decide
theorem d251 : Rn 44 1124388078355250 668563668395 21 := by decide
theorem d252 : Rn 35 533645123125492 668563668395 16 := by decide
theorem d253 : Rn 35 4802806108129427 54153657139504 18 := by decide
theorem d254 : Rn 35 177881707708498 18051219046502 20 := by decide
theorem d255 : Rn 35 1600935369376481 54153657139504 19 := by decide
theorem d256 : Rn 24 189954733768795 18051219046502 13 := by decide
theorem d257 : Rn 24 1709592603919154 54153657139508 12 := by decide
theorem d258 : Rn 29 225131536318555 162460971418502 18 := by decide
theorem d259 : Rn 29 2026183826866994 54153657139508 15 := by decide
theorem d260 : Rn 40 210822764691538 162460971418502 25 := by decide
theorem d261 : Rn 40 1897404882223841 6017073015500 20 := by decide
theorem d262 : Rn 7 3169487020511 6017073015503 5 := by decide
theorem d263 : Rn 7 9508461061529 6017073015500 4 := by decide
theorem d264 : Rn 25 66452811153499 255755390649182 17 := by decide
theorem d265 : Rn 25 598075300381490 3157473958633 11 := by decide
theorem d266 : Rn 28 59069165469778 28417265627689 17 := by decide
theorem d267 : Rn 28 531622489228001 255755390649182 17 := by decide
theorem d268 : Rn 17 63078254337115 28417265627689 10 := by decide
theorem d269 : Rn 17 567704289034034 350830439848 4 := by decide
theorem d270 : Rn 10 39916707822676 350830439848 2 := by decide
theorem d271 : Rn 10 359250370404083 767266171947008 7 := by decide
theorem d272 : Rn 37 124458488561746 767266171947008 25 := by decide
theorem d273 : Rn 37 1120126397055713 9472421875889 19 := by decide
theorem d274 : Rn 7 1663196159279 3157473958633 5 := by decide
theorem d275 : Rn 7 4989588477833 9472421875889 5 := by decide
theorem d276 : Rn 45 289446436012267 188197362930428 28 := by decide
theorem d277 : Rn 45 2605017924110402 20910818103380 24 := by decide
theorem d278 : Rn 23 110023286390875 188197362930428 15 := by decide
theorem d279 : Rn 23 990209577517874 2323424233709 9 := by decide
theorem d280 : Rn 10 88118015382100 2323424233709 3 := by decide
theorem d281 : Rn 10 793062138438899 564592088790976 6 := by decide
theorem d282 : Rn 37 274747984183378 564592088790976 24 := by decide
theorem d283 : Rn 37 2472731857650401 62732454310109 20 := by decide
theorem d284 : Rn 31 347727917482075 188197362930316 19 := by decide
theorem d285 : Rn 31 3129551257338674 62732454310109 16 := by decide
theorem d286 : Rn 42 325627240513618 188197362930316 26 := by decide
theorem d287 : Rn 42 2930645164622561 62732454310106 23 := by decide
theorem d288 : Rn 28 391193907167323 188197362930310 17 := by decide
theorem d289 : Rn 28 3520745164505906 62732454310106 14 := by decide
theorem d290 : Rn 39 366330645577810 188197362930310 24 := by decide
theorem d291 : Rn 39 3296975810200289 62732454310103 21 := by decide
theorem d292 : Rn 20 371328591568978 62732454310103 11 := by decide
theorem d293 : Rn 20 3341957324120801 188197362930307 10 := by decide
theorem d294 : Rn 10 88118015382091 6970272701123 4 := by decide
theorem d295 : Rn 10 793062138438818 188197362930307 5 := by decide
theorem d296 : Rn 7 3671583974255 20910818103380 6 := by decide
theorem d297 : Rn 7 11014751922761 6970272701123 4 := by decide
theorem d298 : Rn 43 72361609003531 774474744575 23 := by decide
theorem d299 : Rn 43 651254481031778 86052749402 19 := by decide
theorem d300 : Rn 35 68686996046068 86052749402 16 := by decide
theorem d301 : Rn 35 618182964414611 62732454310322 20 := by decide
theorem d302 : Rn 35 22895665348690 62732454310331 23 := by decide
theorem d303 : Rn 35 206060988138209 62732454310322 21 := by decide
theorem d304 : Rn 11 58745343588274 774474744572 3 := by decide
theorem d305 : Rn 11 528708092294465 62732454310331 5 := by decide
theorem d306 : Rn 7 407953774919 774474744575 5 := by decide
theorem d307 : Rn 7 1223861324753 774474744572 4 := by decide
theorem d308 : Rn 43 428603376402811 1529091162356 22 := by decide
theorem d309 : Rn 43 3857430387625298 13761820461200 22 := by decide
theorem d310 : Rn 44 285735584268532 169899018047 21 := by decide
theorem d311 : Rn 44 2571620258416787 13761820461200 23 := by decide
theorem d312 : Rn 46 380980779024916 169899018047 22 := by decide
theorem d313 : Rn 46 3428827011224243 509697054119 21 := by decide
theorem d314 : Rn 36 271225574129755 123856384150730 22 := by decide
theorem d315 : Rn 36 2441030167167794 509697054119 15 := by decide
theorem d316 : Rn 17 274925976450139 1114707457356562 12 := by decide
theorem d317 : Rn 17 2474333788051250 123856384150730 8 := by decide
theorem d318 : Rn 28 257452400443474 1114707457356562 19 := by decide
theorem d319 : Rn 28 2317071603991265 1114707457356545 17 := by decide
theorem d320 : Rn 25 289633950498907 1114707457356545 17 := by decide
theorem d321 : Rn 25 2606705554490162 1529091162355 9 := by decide
theorem d322 : Rn 7 2416341589895 1529091162356 4 := by decide
theorem d323 : Rn 7 7249024769681 1529091162355 3 := by decide
theorem d324 : Rn 25 136667102183515 19481018574941 14 := by decide
theorem d325 : Rn 25 1230003919651634 6493672858315 11 := by decide
theorem d326 : Rn 28 121481868607570 175329167174477 18 := by decide
theorem d327 : Rn 28 1093336817468129 19481018574941 14 := by decide
theorem d328 : Rn 46 539310453424507 240506402161 22 := by decide
theorem d329 : Rn 46 4853794080820562 175329167174477 26 := by decide
theorem d330 : Rn 32 215967766411531 240506402161 14 := by decide
theorem d331 : Rn 32 1943709897703778 58443055724312 17 := by decide
theorem d332 : Rn 40 75840532512148 19481018574928 24 := by decide
theorem d333 : Rn 40 682564792609331 58443055724312 23 := by decide
theorem d334 : Rn 23 102500326637524 19481018574928 13 := by decide
theorem d335 : Rn 23 922502939737715 721519206479 8 := by decide
theorem d336 : Rn 7 3420535497383 6493672858315 5 := by decide
theorem d337 : Rn 7 10261606492145 721519206479 2 := by decide
theorem d338 : Rn 32 120862694965339 294359977916797 21 := by decide
theorem d339 : Rn 32 1087764254688050 1211357933815 14 := by decide
theorem d340 : Rn 43 113180978184274 294359977916797 28 := by decide
theorem d341 : Rn 43 1018628803658465 294359977916792 26 := by decide
theorem d342 : Rn 24 114725136236626 294359977916792 16 := by decide
theorem d343 : Rn 24 1032526226129633 98119992638927 13 := by decide
theorem d344 : Rn 43 339542934552811 98119992638927 26 := by decide
theorem d345 : Rn 43 3055886410975298 10902221404325 22 := by decide
theorem d346 : Rn 7 1914244636151 1211357933815 4 := by decide
theorem d347 : Rn 7 5742733908449 10902221404325 5 := by decide
theorem d348 : Rn 23 117546246144091 7446872543939 12 := by decide
theorem d349 : Rn 23 1057916215296818 67021852895450 12 := by decide
theorem d350 : Rn 35 660451885056523 67021852895450 20 := by decide
theorem d351 : Rn 35 5944066965508706 2482290847984 15 := by decide
theorem d352 : Rn 28 417942208512244 2482290847984 13 := by decide
theorem d353 : Rn 28 3761479876610195 2482290847979 11 := by decide
theorem d354 : Rn 10 31381059609010 2482290847979 4 := by decide
theorem d355 : Rn 10 282429536481089 7446872543935 3 := by decide
theorem d356 : Rn 7 3922632451127 7446872543939 5 := by decide
theorem d357 : Rn 7 11767897353377 7446872543935 4 := by decide
theorem d358 : Rn 25 252019151733106 147834210502 9 := by decide
theorem d359 : Rn 25 2268172365597953 107771139455953 13 := by decide
theorem d360 : Rn 43 372940600246795 107771139455953 26 := by decide
theorem d361 : Rn 43 3356465402221154 49278070169 17 := by decide
theorem d362 : Rn 35 354002210390260 49278070169 14 := by decide
theorem d363 : Rn 35 3186019893512339 35923713151958 18 := by decide
theorem d364 : Rn 24 126009575866459 35923713151958 14 := by decide
theorem d365 : Rn 24 1134086182798130 1330507894517 9 := by decide
theorem d366 : Rn 7 2102530993805 147834210502 2 := by decide
theorem d367 : Rn 7 6307592981411 1330507894517 3 := by decide
theorem d368 : Rn 21 24684711690331 506685207891086 16 := by decide
theorem d369 : Rn 21 222162405212978 695041437437 8 := by decide
theorem d370 : Rn 41 146114787410443 506685207891086 27 := by decide
theorem d371 : Rn 41 1315033086693986 2860252829 14 := by decide
theorem d372 : Rn 7 1098337086317 695041437437 4 := by decide
theorem d373 : Rn 32 101049138413803 3038323997933 17 := by decide
theorem d374 : Rn 32 909442245724226 9114971993795 16 := by decide
theorem d375 : Rn 27 255780631609867 1012774665977 12 := by decide
theorem d376 : Rn 27 2302025684488802 9114971993795 12 := by decide
theorem d377 : Rn 29 113680280715355 3038323997927 15 := by decide
theorem d378 : Rn 29 1023122526438194 1012774665977 12 := by decide
theorem d379 : Rn 7 4801302120179 3038323997927 4 := by decide
theorem d380 : Rn 34 324942327448075 814191398138 16 := by decide
theorem d381 : Rn 34 2924480947032674 90465710905 12 := by decide
theorem d382 : Rn 35 649884654895348 90465710905 14 := by decide
theorem d383 : Rn 35 5848961894058131 197848509747281 19 := by decide
theorem d384 : Rn 35 216628218298450 1780636587725537 24 := by decide
theorem d385 : Rn 35 1949653964686049 197848509747281 20 := by decide
theorem d386 : Rn 19 585556625166571 21983167749698 9 := by decide
theorem d387 : Rn 19 5270009626499138 1780636587725537 11 := by decide
theorem d388 : Rn 26 308441349881947 197848509747263 16 := by decide
theorem d389 : Rn 26 2775972148937522 21983167749698 12 := by decide
theorem d390 : Rn 29 274170088783954 593545529241794 19 := by decide
theorem d391 : Rn 29 2467530799055585 197848509747263 16 := by decide
theorem d392 : Rn 18 292778312583259 593545529241794 12 := by decide
theorem d393 : Rn 18 2635004813249330 7327722583232 6 := by decide
theorem d394 : Rn 7 11579610995723 7327722583232 4 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E m` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms: one `affine_run` each, no parity assumption on the class variable `m` -/

/-- `k` forced steps on `c + 2^k 3^E m` reach `T^k(c) + 3^(E+o) m`. -/
theorem arm {c k o v E D m : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*m) ↔ P (v + 3^D*m) := by
  have h1 : c + 2^k*3^E*m = c + 2^k*(3^E*m) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*m) = 3^(E+o)*m by ring, hD]

/-- The same for the upper arm `9b - 1` of `b = c + 2^k 3^E m`. -/
theorem up {c u k o v E D m : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*m) - 1) ↔ P (v + 3^D*m) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*m) = 2^k*3^(E+2)*m by ring,
    arm hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-! ## Labels, as orbit values (no parity assumption) -/

/-- Even grade: `X_(2g)(n) ↔ P(1 + 3^g n)`, which is `T^(2g)` of the label. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- Odd grade: `X_(2g+1)(n) ↔ P(2 + 3^(g+1) n)`, which is `T^(2g+1)` of the label. -/
theorem lab_odd (g n : ℕ) : P (1 + 2^(2*g+1)*n) ↔ P (2 + 3^(g+1)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  exact t1.symm.trans t2

/-! ## Buying one parent on the class -/

/-- A bottom parent `1 mod 9`, below the source at this height on the whole class: the callback
`below` pays for it. The price splits into the constant term `hQ` and the slope `hR`. -/
theorem buyC {i m c S E Q R : ℕ} (hsrc : 272 + 432*i = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 3*c ≤ Q) (hR : 3*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (91 + 144*i) (Or.inr (Or.inl (by omega)))]
  have h1 : 3*(2^S*3^E*m) ≤ R*m := by
    calc 3*(2^S*3^E*m) = (3*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-- **The folded helper step.** One parent `c + 2^S 3^E m` of the class, bought by `below` and
run on both arms in a single lemma: the whole `q` / `lo` / `up` block of one helper, with the
numeral side conditions bundled into `hn` so a call site is one line. `hlo` and `hup` are the
two `decide` facts of the helper's centre and of `9c - 1`. -/
theorem link {i m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 272 + 432*i = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 3*c ≤ Q ∧ 3*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (vl + 3^Dl*m) ↔ P (vu + 3^Du*m) := by
  obtain ⟨hS, hE, hc9, hc0, hQ, hR, hu, hDl, hDu⟩ := hn
  obtain ⟨m288, m144, m9⟩ := facts c S E m hS hE
  have hbot : Bottom (c + 2^S*3^E*m) := by
    rcases hb with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have q := buyC hp hsrc hbot (by omega) hc0 hQ hR below
  have hl2 : P (c + 2^S*3^E*m) ↔ P (vl + 3^Dl*m) := arm hp hlo.1 hlo.2 hDl
  have hu2 : P (9*(c + 2^S*3^E*m) - 1) ↔ P (vu + 3^Du*m) :=
    up hp (by omega) hu hup.1 hup.2 hDu
  exact hl2.symm.trans (q.trans hu2)

/-! ## The classes -/

/-- The class `n = 11 mod 32` of height 44: 1 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^44*(11 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(11 + 32*m)) ↔ P (1 + 2^45*(11 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^44*11 + 2^49*m := by rw [h]; ring
  have e1 : P (32361717722 + 3^23*m) ↔ P (2621299135472 + 3^27*m) :=
    link hp 345191655700 5 22 hsrc (Or.inl (by norm_num)) d1 d2 (by norm_num) below
  have L10 := lab_odd hp 21 (11 + 32*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(11 + 32*m)) ↔ P (32361717722 + 3^23*m) := by
    rw [L10, show 2 + 3^22*(11 + 32*m) = 345191655701 + 2^5*3^22*m by ring]
    exact arm hp d3.1 d3.2 (by norm_num)
  have L20 := lab_odd hp 22 (11 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(11 + 32*m)) ↔ P (2621299135472 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(11 + 32*m) = 1035574967099 + 2^5*3^23*m by ring]
    exact arm hp d4.1 d4.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 31 mod 32` of height 44: 9 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^44*(31 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(31 + 32*m)) ↔ P (1 + 2^45*(31 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^44*31 + 2^49*m := by rw [h]; ring
  have e1 : P (2462432521202 + 3^26*m) ↔ P (2462432521198 + 3^26*m) :=
    link hp 648541898587 6 21 hsrc (Or.inr (Or.inl (by norm_num))) d5 d6 (by norm_num) below
  have e2 : P (30400401497 + 3^22*m) ↔ P (2462432521198 + 3^26*m) :=
    link hp 145592948883700 36 7 hsrc (Or.inl (by norm_num)) d7 d8 (by norm_num) below
  have e3 : P (7387297563637 + 3^27*m) ↔ P (30400401497 + 3^22*m) :=
    link hp 72796474442251 35 7 hsrc (Or.inr (Or.inl (by norm_num))) d9 d10 (by norm_num) below
  have e4 : P (7387297563637 + 3^27*m) ↔ P (273603613468 + 3^24*m) :=
    link hp 12298276002907 15 18 hsrc (Or.inr (Or.inl (by norm_num))) d11 d12 (by norm_num) below
  have e5 : P (66485678072285 + 3^29*m) ↔ P (273603613468 + 3^24*m) :=
    link hp 115036404056155 42 3 hsrc (Or.inr (Or.inl (by norm_num))) d13 d14 (by norm_num) below
  have e6 : P (22161892690763 + 3^28*m) ↔ P (66485678072285 + 3^29*m) :=
    link hp 23347508349115 8 23 hsrc (Or.inr (Or.inl (by norm_num))) d15 d16 (by norm_num) below
  have e7 : P (22161892690762 + 3^28*m) ↔ P (22161892690763 + 3^28*m) :=
    link hp 110684484025435 15 20 hsrc (Or.inr (Or.inl (by norm_num))) d17 d18 (by norm_num) below
  have e8 : P (22161892690762 + 3^28*m) ↔ P (199457034216851 + 3^30*m) :=
    link hp 103649667711058 26 13 hsrc (Or.inr (Or.inr (by norm_num))) d19 d20 (by norm_num) below
  have e9 : P (199457034216851 + 3^30*m) ↔ P (2462432521196 + 3^26*m) :=
    link hp 116605876174939 23 15 hsrc (Or.inr (Or.inl (by norm_num))) d21 d22 (by norm_num) below
  have L10 := lab_odd hp 21 (31 + 32*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(31 + 32*m)) ↔ P (2462432521202 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(31 + 32*m) = 972812847881 + 2^5*3^22*m by ring]
    exact arm hp d23.1 d23.2 (by norm_num)
  have L20 := lab_odd hp 22 (31 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(31 + 32*m)) ↔ P (2462432521196 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(31 + 32*m) = 2918438543639 + 2^5*3^23*m by ring]
    exact arm hp d24.1 d24.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.trans
    (e9))))))))).trans L2.symm)

/-- The class `n = 1 mod 64` of height 44: 4 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^44*(1 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(1 + 64*m)) ↔ P (1 + 2^45*(1 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*1 + 2^50*m := by rw [h]; ring
  have e1 : P (1470987170 + 3^23*m) ↔ P (119149960715 + 3^27*m) :=
    link hp 10460353204 6 21 hsrc (Or.inl (by norm_num)) d25 d26 (by norm_num) below
  have e2 : P (54481007 + 3^20*m) ↔ P (1470987170 + 3^23*m) :=
    link hp 2473901163028 44 2 hsrc (Or.inl (by norm_num)) d27 d28 (by norm_num) below
  have e3 : P (54481007 + 3^20*m) ↔ P (490329053 + 3^22*m) :=
    link hp 185752091179 26 11 hsrc (Or.inr (Or.inl (by norm_num))) d29 d30 (by norm_num) below
  have e4 : P (13238884523 + 3^25*m) ↔ P (490329053 + 3^22*m) :=
    link hp 28991029042 36 3 hsrc (Or.inr (Or.inr (by norm_num))) d31 d32 (by norm_num) below
  have L10 := lab_odd hp 21 (1 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1 + 64*m)) ↔ P (119149960715 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(1 + 64*m) = 31381059611 + 2^6*3^22*m by ring]
    exact arm hp d33.1 d33.2 (by norm_num)
  have L20 := lab_odd hp 22 (1 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(1 + 64*m)) ↔ P (13238884523 + 3^25*m) := by
    rw [L20, show 2 + 3^23*(1 + 64*m) = 94143178829 + 2^6*3^23*m by ring]
    exact arm hp d34.1 d34.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 33 mod 64` of height 44: 6 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^44*(33 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(33 + 64*m)) ↔ P (1 + 2^45*(33 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*33 + 2^50*m := by rw [h]; ring
  have e1 : P (35387538328811 + 3^29*m) ↔ P (1310649567736 + 3^26*m) :=
    link hp 77493021179995 36 7 hsrc (Or.inr (Or.inl (by norm_num))) d35 d36 (by norm_num) below
  have e2 : P (11795846109608 + 3^28*m) ↔ P (35387538328811 + 3^29*m) :=
    link hp 8284599736786 9 22 hsrc (Or.inr (Or.inr (by norm_num))) d37 d38 (by norm_num) below
  have e3 : P (35387538328813 + 3^29*m) ↔ P (11795846109608 + 3^28*m) :=
    link hp 73557828698203 28 12 hsrc (Or.inr (Or.inl (by norm_num))) d39 d40 (by norm_num) below
  have e4 : P (35387538328813 + 3^29*m) ↔ P (11795846109605 + 3^28*m) :=
    link hp 68882685493330 39 5 hsrc (Or.inr (Or.inr (by norm_num))) d41 d42 (by norm_num) below
  have e5 : P (955463534878004 + 3^32*m) ↔ P (11795846109605 + 3^28*m) :=
    link hp 65384736620626 31 10 hsrc (Or.inr (Or.inr (by norm_num))) d43 d44 (by norm_num) below
  have e6 : P (955463534878004 + 3^32*m) ↔ P (1310649567734 + 3^26*m) :=
    link hp 69822470209627 20 17 hsrc (Or.inr (Or.inl (by norm_num))) d45 d46 (by norm_num) below
  have L10 := lab_odd hp 21 (33 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(33 + 64*m)) ↔ P (1310649567736 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(33 + 64*m) = 1035574967099 + 2^6*3^22*m by ring]
    exact arm hp d47.1 d47.2 (by norm_num)
  have L20 := lab_odd hp 22 (33 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(33 + 64*m)) ↔ P (1310649567734 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(33 + 64*m) = 3106724901293 + 2^6*3^23*m by ring]
    exact arm hp d48.1 d48.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 9 mod 64` of height 44: 4 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^44*(9 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(9 + 64*m)) ↔ P (1 + 2^45*(9 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*9 + 2^50*m := by rw [h]; ring
  have e1 : P (2345228676529451 + 3^34*m) ↔ P (39716653568 + 3^24*m) :=
    link hp 15850845241435 34 8 hsrc (Or.inr (Or.inl (by norm_num))) d49 d50 (by norm_num) below
  have e2 : P (9651146816996 + 3^29*m) ↔ P (2345228676529451 + 3^34*m) :=
    link hp 40122452017387 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d51 d52 (by norm_num) below
  have e3 : P (86860321352972 + 3^31*m) ↔ P (9651146816996 + 3^29*m) :=
    link hp 14089640214610 37 6 hsrc (Or.inr (Or.inr (by norm_num))) d53 d54 (by norm_num) below
  have e4 : P (357449882111 + 3^26*m) ↔ P (86860321352972 + 3^31*m) :=
    link hp 38084983750891 21 17 hsrc (Or.inr (Or.inl (by norm_num))) d55 d56 (by norm_num) below
  have L10 := lab_odd hp 21 (9 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(9 + 64*m)) ↔ P (39716653568 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(9 + 64*m) = 282429536483 + 2^6*3^22*m by ring]
    exact arm hp d57.1 d57.2 (by norm_num)
  have L20 := lab_odd hp 22 (9 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(9 + 64*m)) ↔ P (357449882111 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(9 + 64*m) = 847288609445 + 2^6*3^23*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 25 mod 64` of height 44: 7 parents link the two labels. -/
theorem cls6 (i m : ℕ) (h : 272 + 432*i = 2^44*(25 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(25 + 64*m)) ↔ P (1 + 2^45*(25 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*25 + 2^50*m := by rw [h]; ring
  have e1 : P (12258226412 + 3^22*m) ↔ P (330972113065 + 3^25*m) :=
    link hp 139156940390932 42 4 hsrc (Or.inl (by norm_num)) d59 d60 (by norm_num) below
  have e2 : P (454008386 + 3^19*m) ↔ P (12258226412 + 3^22*m) :=
    link hp 1375941427444 29 8 hsrc (Or.inl (by norm_num)) d61 d62 (by norm_num) below
  have e3 : P (454008386 + 3^19*m) ↔ P (992916338876 + 3^26*m) :=
    link hp 5503765707019 31 8 hsrc (Or.inr (Or.inl (by norm_num))) d63 d64 (by norm_num) below
  have e4 : P (2978749017575 + 3^27*m) ↔ P (992916338876 + 3^26*m) :=
    link hp 1932735282580 39 2 hsrc (Or.inl (by norm_num)) d65 d66 (by norm_num) below
  have e5 : P (26808741158176 + 3^29*m) ↔ P (2978749017575 + 3^27*m) :=
    link hp 125382662553682 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d67 d68 (by norm_num) below
  have e6 : P (723836011270763 + 3^32*m) ↔ P (26808741158176 + 3^29*m) :=
    link hp 123695058124882 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d69 d70 (by norm_num) below
  have e7 : P (723836011270763 + 3^32*m) ↔ P (110324037688 + 3^24*m) :=
    link hp 132090377011291 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d71 d72 (by norm_num) below
  have L10 := lab_odd hp 21 (25 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(25 + 64*m)) ↔ P (330972113065 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(25 + 64*m) = 784526490227 + 2^6*3^22*m by ring]
    exact arm hp d73.1 d73.2 (by norm_num)
  have L20 := lab_odd hp 22 (25 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(25 + 64*m)) ↔ P (110324037688 + 3^24*m) := by
    rw [L20, show 2 + 3^23*(25 + 64*m) = 2353579470677 + 2^6*3^23*m by ring]
    exact arm hp d74.1 d74.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 57 mod 64` of height 44: 4 parents link the two labels. -/
theorem cls7 (i m : ℕ) (h : 272 + 432*i = 2^44*(57 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(57 + 64*m)) ↔ P (1 + 2^45*(57 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*57 + 2^50*m := by rw [h]; ring
  have e1 : P (4951038317093126 + 3^33*m) ↔ P (2263849253360 + 3^26*m) :=
    link hp 100388686528603 34 8 hsrc (Or.inr (Or.inl (by norm_num))) d75 d76 (by norm_num) below
  have e2 : P (6791547760073 + 3^27*m) ↔ P (4951038317093126 + 3^33*m) :=
    link hp 254108862775531 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d77 d78 (by norm_num) below
  have e3 : P (61123929840659 + 3^29*m) ↔ P (6791547760073 + 3^27*m) :=
    link hp 89234388025426 37 6 hsrc (Or.inr (Or.inr (by norm_num))) d79 d80 (by norm_num) below
  have e4 : P (61123929840659 + 3^29*m) ↔ P (754616417786 + 3^25*m) :=
    link hp 95290823540827 26 13 hsrc (Or.inr (Or.inl (by norm_num))) d81 d82 (by norm_num) below
  have L10 := lab_odd hp 21 (57 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(57 + 64*m)) ↔ P (2263849253360 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(57 + 64*m) = 1788720397715 + 2^6*3^22*m by ring]
    exact arm hp d83.1 d83.2 (by norm_num)
  have L20 := lab_odd hp 22 (57 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(57 + 64*m)) ↔ P (754616417786 + 3^25*m) := by
    rw [L20, show 2 + 3^23*(57 + 64*m) = 5366161193141 + 2^6*3^23*m by ring]
    exact arm hp d84.1 d84.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 5 mod 64` of height 44: 6 parents link the two labels. -/
theorem cls8 (i m : ℕ) (h : 272 + 432*i = 2^44*(5 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(5 + 64*m)) ↔ P (1 + 2^45*(5 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*5 + 2^50*m := by rw [h]; ring
  have e1 : P (16085244695134 + 3^30*m) ↔ P (1787249410577 + 3^28*m) :=
    link hp 6269133127771 24 14 hsrc (Or.inr (Or.inl (by norm_num))) d85 d86 (by norm_num) below
  have e2 : P (16085244695147 + 3^30*m) ↔ P (16085244695134 + 3^30*m) :=
    link hp 5572562780242 27 12 hsrc (Or.inr (Or.inr (by norm_num))) d87 d88 (by norm_num) below
  have e3 : P (817215094 + 3^21*m) ↔ P (16085244695147 + 3^30*m) :=
    link hp 24739011625339 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d89 d90 (by norm_num) below
  have e4 : P (198583267841 + 3^26*m) ↔ P (817215094 + 3^21*m) :=
    link hp 4403012565547 33 8 hsrc (Or.inr (Or.inl (by norm_num))) d91 d92 (by norm_num) below
  have e5 : P (198583267841 + 3^26*m) ↔ P (16085244695015 + 3^30*m) :=
    link hp 3765727153108 9 23 hsrc (Or.inl (by norm_num)) d93 d94 (by norm_num) below
  have e6 : P (16085244695015 + 3^30*m) ↔ P (595749803519 + 3^27*m) :=
    link hp 11741366845522 36 7 hsrc (Or.inr (Or.inr (by norm_num))) d95 d96 (by norm_num) below
  have L10 := lab_odd hp 21 (5 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(5 + 64*m)) ↔ P (1787249410577 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(5 + 64*m) = 156905298047 + 2^6*3^22*m by ring]
    exact arm hp d97.1 d97.2 (by norm_num)
  have L20 := lab_odd hp 22 (5 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(5 + 64*m)) ↔ P (595749803519 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(5 + 64*m) = 470715894137 + 2^6*3^23*m by ring]
    exact arm hp d98.1 d98.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 29 mod 64` of height 44: 6 parents link the two labels. -/
theorem cls9 (i m : ℕ) (h : 272 + 432*i = 2^44*(29 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(29 + 64*m)) ↔ P (1 + 2^45*(29 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*29 + 2^50*m := by rw [h]; ring
  have e1 : P (93294419230628 + 3^30*m) ↔ P (383927651155 + 3^25*m) :=
    link hp 36360972140635 24 14 hsrc (Or.inr (Or.inl (by norm_num))) d99 d100 (by norm_num) below
  have e2 : P (3455348860394 + 3^27*m) ↔ P (93294419230628 + 3^30*m) :=
    link hp 32320864125010 27 12 hsrc (Or.inr (Or.inr (by norm_num))) d101 d102 (by norm_num) below
  have e3 : P (279883257691772 + 3^31*m) ↔ P (3455348860394 + 3^27*m) :=
    link hp 43094485499995 29 11 hsrc (Or.inr (Or.inl (by norm_num))) d103 d104 (by norm_num) below
  have e4 : P (279883257691772 + 3^31*m) ↔ P (1151782953464 + 3^26*m) :=
    link hp 40355512713298 40 4 hsrc (Or.inr (Or.inr (by norm_num))) d105 d106 (by norm_num) below
  have e5 : P (1151782953464 + 3^26*m) ↔ P (31098139743503 + 3^29*m) :=
    link hp 21841217487892 9 23 hsrc (Or.inl (by norm_num)) d107 d108 (by norm_num) below
  have e6 : P (31098139743503 + 3^29*m) ↔ P (1151782953463 + 3^26*m) :=
    link hp 68099927703634 36 7 hsrc (Or.inr (Or.inr (by norm_num))) d109 d110 (by norm_num) below
  have L10 := lab_odd hp 21 (29 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(29 + 64*m)) ↔ P (383927651155 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(29 + 64*m) = 910050728663 + 2^6*3^22*m by ring]
    exact arm hp d111.1 d111.2 (by norm_num)
  have L20 := lab_odd hp 22 (29 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(29 + 64*m)) ↔ P (1151782953463 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(29 + 64*m) = 2730152185985 + 2^6*3^23*m by ring]
    exact arm hp d112.1 d112.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 27 mod 64` of height 44: 5 parents link the two labels. -/
theorem cls10 (i m : ℕ) (h : 272 + 432*i = 2^44*(27 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(27 + 64*m)) ↔ P (1 + 2^45*(27 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*27 + 2^50*m := by rw [h]; ring
  have e1 : P (119149960715 + 3^24*m) ↔ P (357449882111 + 3^25*m) :=
    link hp 133590662775316 45 2 hsrc (Or.inl (by norm_num)) d113 d114 (by norm_num) below
  have e2 : P (119149960715 + 3^24*m) ↔ P (28953440450885 + 3^29*m) :=
    link hp 100192997081332 43 3 hsrc (Or.inl (by norm_num)) d115 d116 (by norm_num) below
  have e3 : P (28953440450885 + 3^29*m) ↔ P (1072349646329 + 3^26*m) :=
    link hp 36150980669659 13 21 hsrc (Or.inr (Or.inl (by norm_num))) d117 d118 (by norm_num) below
  have e4 : P (7035686029556063 + 3^34*m) ↔ P (1072349646329 + 3^26*m) :=
    link hp 71328803586139 33 9 hsrc (Or.inr (Or.inl (by norm_num))) d119 d120 (by norm_num) below
  have e5 : P (7035686029556063 + 3^34*m) ↔ P (3217048938983 + 3^27*m) :=
    link hp 66795331387474 44 2 hsrc (Or.inr (Or.inr (by norm_num))) d121 d122 (by norm_num) below
  have L10 := lab_odd hp 21 (27 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(27 + 64*m)) ↔ P (357449882111 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(27 + 64*m) = 847288609445 + 2^6*3^22*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  have L20 := lab_odd hp 22 (27 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(27 + 64*m)) ↔ P (3217048938983 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(27 + 64*m) = 2541865828331 + 2^6*3^23*m by ring]
    exact arm hp d123.1 d123.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 7 mod 64` of height 44: 11 parents link the two labels. -/
theorem cls11 (i m : ℕ) (h : 272 + 432*i = 2^44*(7 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(7 + 64*m)) ↔ P (1 + 2^45*(7 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*7 + 2^50*m := by rw [h]; ring
  have e1 : P (67558027719275 + 3^31*m) ↔ P (30890730553 + 3^24*m) :=
    link hp 8776786378843 24 14 hsrc (Or.inr (Or.inl (by norm_num))) d124 d125 (by norm_num) below
  have e2 : P (22519342573103 + 3^30*m) ↔ P (67558027719275 + 3^31*m) :=
    link hp 7801587892306 27 12 hsrc (Or.inr (Or.inr (by norm_num))) d126 d127 (by norm_num) below
  have e3 : P (30890730554 + 3^24*m) ↔ P (22519342573103 + 3^30*m) :=
    link hp 34634616275323 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d128 d129 (by norm_num) below
  have e4 : P (22519342572914 + 3^30*m) ↔ P (30890730554 + 3^24*m) :=
    link hp 34634616275035 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d130 d131 (by norm_num) below
  have e5 : P (7506447524305 + 3^29*m) ↔ P (22519342572914 + 3^30*m) :=
    link hp 31206351568978 29 12 hsrc (Or.inr (Or.inr (by norm_num))) d132 d133 (by norm_num) below
  have e6 : P (7506447524305 + 3^29*m) ↔ P (834049724923 + 3^27*m) :=
    link hp 33324360781915 18 19 hsrc (Or.inr (Or.inl (by norm_num))) d134 d135 (by norm_num) below
  have e7 : P (2502149174768 + 3^28*m) ↔ P (834049724923 + 3^27*m) :=
    link hp 35107145515099 26 14 hsrc (Or.inr (Or.inl (by norm_num))) d136 d137 (by norm_num) below
  have e8 : P (7506447524302 + 3^29*m) ↔ P (2502149174768 + 3^28*m) :=
    link hp 39495538704475 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d138 d139 (by norm_num) below
  have e9 : P (22519342572908 + 3^30*m) ↔ P (7506447524302 + 3^29*m) :=
    link hp 35107145515090 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d140 d141 (by norm_num) below
  have e10 : P (608022249468548 + 3^33*m) ↔ P (22519342572908 + 3^30*m) :=
    link hp 34634616275026 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d142 d143 (by norm_num) below
  have e11 : P (608022249468548 + 3^33*m) ↔ P (834049724924 + 3^27*m) :=
    link hp 36985305563227 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d144 d145 (by norm_num) below
  have L10 := lab_odd hp 21 (7 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(7 + 64*m)) ↔ P (30890730553 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(7 + 64*m) = 219667417265 + 2^6*3^22*m by ring]
    exact arm hp d146.1 d146.2 (by norm_num)
  have L20 := lab_odd hp 22 (7 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(7 + 64*m)) ↔ P (834049724924 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(7 + 64*m) = 659002251791 + 2^6*3^23*m by ring]
    exact arm hp d147.1 d147.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm.trans
    (e8.symm.trans
    (e9.symm.trans
    (e10.symm.trans
    (e11))))))))))).trans L2.symm)

/-- The class `n = 39 mod 64` of height 44: 6 parents link the two labels. -/
theorem cls12 (i m : ℕ) (h : 272 + 432*i = 2^44*(39 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(39 + 64*m)) ↔ P (1 + 2^45*(39 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^44*39 + 2^50*m := by rw [h]; ring
  have e1 : P (57368499599 + 3^23*m) ↔ P (516316496381 + 3^25*m) :=
    link hp 77272870551796 31 10 hsrc (Or.inl (by norm_num)) d148 d149 (by norm_num) below
  have e2 : P (708253082 + 3^19*m) ↔ P (57368499599 + 3^23*m) :=
    link hp 108542413505908 41 4 hsrc (Or.inl (by norm_num)) d150 d151 (by norm_num) below
  have e3 : P (1548949489139 + 3^26*m) ↔ P (708253082 + 3^19*m) :=
    link hp 35332816852 31 3 hsrc (Or.inl (by norm_num)) d152 d153 (by norm_num) below
  have e4 : P (125464908620261 + 3^30*m) ↔ P (1548949489139 + 3^26*m) :=
    link hp 139248221838427 16 20 hsrc (Or.inr (Or.inl (by norm_num))) d154 d155 (by norm_num) below
  have e5 : P (125464908620261 + 3^30*m) ↔ P (376394725860770 + 3^31*m) :=
    link hp 130397969055826 27 13 hsrc (Or.inr (Or.inr (by norm_num))) d156 d157 (by norm_num) below
  have e6 : P (376394725860770 + 3^31*m) ↔ P (13940545402253 + 3^28*m) :=
    link hp 146697715187803 24 15 hsrc (Or.inr (Or.inl (by norm_num))) d158 d159 (by norm_num) below
  have L10 := lab_odd hp 21 (39 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(39 + 64*m)) ↔ P (516316496381 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(39 + 64*m) = 1223861324753 + 2^6*3^22*m by ring]
    exact arm hp d160.1 d160.2 (by norm_num)
  have L20 := lab_odd hp 22 (39 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(39 + 64*m)) ↔ P (13940545402253 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(39 + 64*m) = 3671583974255 + 2^6*3^23*m by ring]
    exact arm hp d161.1 d161.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 17 mod 128` of height 44: 8 parents link the two labels. -/
theorem cls13 (i m : ℕ) (h : 272 + 432*i = 2^44*(17 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(17 + 128*m)) ↔ P (1 + 2^45*(17 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*17 + 2^51*m := by rw [h]; ring
  have e1 : P (9114971993795 + 3^29*m) ↔ P (337591555327 + 3^26*m) :=
    link hp 39920647274587 37 7 hsrc (Or.inr (Or.inl (by norm_num))) d162 d163 (by norm_num) below
  have e2 : P (27344915981372 + 3^30*m) ↔ P (9114971993795 + 3^29*m) :=
    link hp 50524569206875 31 11 hsrc (Or.inr (Or.inl (by norm_num))) d164 d165 (by norm_num) below
  have e3 : P (27344915981374 + 3^30*m) ↔ P (27344915981372 + 3^30*m) :=
    link hp 44910728183890 34 9 hsrc (Or.inr (Or.inr (by norm_num))) d166 d167 (by norm_num) below
  have e4 : P (82034747944130 + 3^31*m) ↔ P (27344915981374 + 3^30*m) :=
    link hp 42630105268306 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d168 d169 (by norm_num) below
  have e5 : P (27344915981378 + 3^30*m) ↔ P (82034747944130 + 3^31*m) :=
    link hp 42056319762514 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d170 d171 (by norm_num) below
  have e6 : P (27344915981378 + 3^30*m) ↔ P (27344915981405 + 3^30*m) :=
    link hp 44910728183899 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d172 d173 (by norm_num) below
  have e7 : P (3038323997932 + 3^28*m) ↔ P (27344915981405 + 3^30*m) :=
    link hp 37893426905179 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d174 d175 (by norm_num) below
  have e8 : P (3038323997932 + 3^28*m) ↔ P (3038323997933 + 3^28*m) :=
    link hp 35485019799634 40 5 hsrc (Or.inr (Or.inr (by norm_num))) d176 d177 (by norm_num) below
  have L10 := lab_odd hp 21 (17 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(17 + 128*m)) ↔ P (337591555327 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(17 + 128*m) = 533478013355 + 2^7*3^22*m by ring]
    exact arm hp d178.1 d178.2 (by norm_num)
  have L20 := lab_odd hp 22 (17 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(17 + 128*m)) ↔ P (3038323997933 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(17 + 128*m) = 1600434040061 + 2^7*3^23*m by ring]
    exact arm hp d179.1 d179.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 81 mod 128` of height 44: 4 parents link the two labels. -/
theorem cls14 (i m : ℕ) (h : 272 + 432*i = 2^44*(81 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(81 + 128*m)) ↔ P (1 + 2^45*(81 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*81 + 2^51*m := by rw [h]; ring
  have e1 : P (130290482028710 + 3^30*m) ↔ P (4825573408475 + 3^27*m) :=
    link hp 190210142896219 37 7 hsrc (Or.inr (Or.inl (by norm_num))) d180 d181 (by norm_num) below
  have e2 : P (43430160676243 + 3^29*m) ↔ P (130290482028710 + 3^30*m) :=
    link hp 20334926626642 10 22 hsrc (Or.inr (Or.inr (by norm_num))) d182 d183 (by norm_num) below
  have e3 : P (43430160676238 + 3^29*m) ↔ P (43430160676243 + 3^29*m) :=
    link hp 180551034077275 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d184 d185 (by norm_num) below
  have e4 : P (43430160676238 + 3^29*m) ↔ P (4825573408471 + 3^27*m) :=
    link hp 169075682574418 40 5 hsrc (Or.inr (Or.inr (by norm_num))) d186 d187 (by norm_num) below
  have L10 := lab_odd hp 21 (81 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(81 + 128*m)) ↔ P (4825573408475 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(81 + 128*m) = 2541865828331 + 2^7*3^22*m by ring]
    exact arm hp d188.1 d188.2 (by norm_num)
  have L20 := lab_odd hp 22 (81 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(81 + 128*m)) ↔ P (4825573408471 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(81 + 128*m) = 7625597484989 + 2^7*3^23*m by ring]
    exact arm hp d189.1 d189.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 49 mod 128` of height 44: 5 parents link the two labels. -/
theorem cls15 (i m : ℕ) (h : 272 + 432*i = 2^44*(49 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(49 + 128*m)) ↔ P (1 + 2^45*(49 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*49 + 2^51*m := by rw [h]; ring
  have e1 : P (324352670803 + 3^25*m) ↔ P (26272566335033 + 3^29*m) :=
    link hp 272747603165563 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d190 d191 (by norm_num) below
  have e2 : P (36039185648 + 3^23*m) ↔ P (26272566335033 + 3^29*m) :=
    link hp 181831735443700 44 3 hsrc (Or.inl (by norm_num)) d192 d193 (by norm_num) below
  have e3 : P (148309406 + 3^18*m) ↔ P (36039185648 + 3^23*m) :=
    link hp 25570087798132 38 5 hsrc (Or.inl (by norm_num)) d194 d195 (by norm_num) below
  have e4 : P (4004353961 + 3^21*m) ↔ P (148309406 + 3^18*m) :=
    link hp 12485394388 27 5 hsrc (Or.inl (by norm_num)) d196 d197 (by norm_num) below
  have e5 : P (973058012408 + 3^26*m) ↔ P (4004353961 + 3^21*m) :=
    link hp 133177540564 32 4 hsrc (Or.inl (by norm_num)) d198 d199 (by norm_num) below
  have L10 := lab_odd hp 21 (49 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(49 + 128*m)) ↔ P (324352670803 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(49 + 128*m) = 1537671920843 + 2^7*3^22*m by ring]
    exact arm hp d200.1 d200.2 (by norm_num)
  have L20 := lab_odd hp 22 (49 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(49 + 128*m)) ↔ P (973058012408 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(49 + 128*m) = 4613015762525 + 2^7*3^23*m by ring]
    exact arm hp d201.1 d201.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm))))).trans L2.symm)

/-- The class `n = 113 mod 128` of height 44: 3 parents link the two labels. -/
theorem cls16 (i m : ℕ) (h : 272 + 432*i = 2^44*(113 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(113 + 128*m)) ↔ P (1 + 2^45*(113 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*113 + 2^51*m := by rw [h]; ring
  have e1 : P (83110775059 + 3^23*m) ↔ P (2243990926574 + 3^26*m) :=
    link hp 530709781414420 38 7 hsrc (Or.inl (by norm_num)) d202 d203 (by norm_num) below
  have e2 : P (249332325176 + 3^24*m) ↔ P (83110775059 + 3^23*m) :=
    link hp 314494685283691 42 4 hsrc (Or.inr (Or.inl (by norm_num))) d204 d205 (by norm_num) below
  have e3 : P (249332325176 + 3^24*m) ↔ P (6731972779718 + 3^27*m) :=
    link hp 566729634742516 27 14 hsrc (Or.inl (by norm_num)) d206 d207 (by norm_num) below
  have L10 := lab_odd hp 21 (113 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(113 + 128*m)) ↔ P (2243990926574 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(113 + 128*m) = 3546059735819 + 2^7*3^22*m by ring]
    exact arm hp d208.1 d208.2 (by norm_num)
  have L20 := lab_odd hp 22 (113 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(113 + 128*m)) ↔ P (6731972779718 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(113 + 128*m) = 10638179207453 + 2^7*3^23*m by ring]
    exact arm hp d209.1 d209.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 41 mod 128` of height 44: 3 parents link the two labels. -/
theorem cls17 (i m : ℕ) (h : 272 + 432*i = 2^44*(41 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(41 + 128*m)) ↔ P (1 + 2^45*(41 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*41 + 2^51*m := by rw [h]; ring
  have e1 : P (30155236969 + 3^23*m) ↔ P (271397132713 + 3^25*m) :=
    link hp 91390029594868 29 12 hsrc (Or.inl (by norm_num)) d210 d211 (by norm_num) below
  have e2 : P (3350581886 + 3^21*m) ↔ P (30155236969 + 3^23*m) :=
    link hp 10154447732980 29 10 hsrc (Or.inl (by norm_num)) d212 d213 (by norm_num) below
  have e3 : P (3350581886 + 3^21*m) ↔ P (814191398138 + 3^26*m) :=
    link hp 152144921493748 44 3 hsrc (Or.inl (by norm_num)) d214 d215 (by norm_num) below
  have L10 := lab_odd hp 21 (41 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(41 + 128*m)) ↔ P (271397132713 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(41 + 128*m) = 1286623443971 + 2^7*3^22*m by ring]
    exact arm hp d216.1 d216.2 (by norm_num)
  have L20 := lab_odd hp 22 (41 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(41 + 128*m)) ↔ P (814191398138 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(41 + 128*m) = 3859870331909 + 2^7*3^23*m by ring]
    exact arm hp d217.1 d217.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 105 mod 128` of height 44: 5 parents link the two labels. -/
theorem cls18 (i m : ℕ) (h : 272 + 432*i = 2^44*(105 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(105 + 128*m)) ↔ P (1 + 2^45*(105 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*105 + 2^51*m := by rw [h]; ring
  have e1 : P (2860252829 + 3^20*m) ↔ P (2085124312304 + 3^26*m) :=
    link hp 184926527815924 35 8 hsrc (Or.inl (by norm_num)) d218 d219 (by norm_num) below
  have e2 : P (6255372936905 + 3^27*m) ↔ P (2860252829 + 3^20*m) :=
    link hp 190253629396 33 3 hsrc (Or.inl (by norm_num)) d220 d221 (by norm_num) below
  have e3 : P (6255372936905 + 3^27*m) ↔ P (168895069296434 + 3^30*m) :=
    link hp 79080270214699 10 23 hsrc (Or.inr (Or.inl (by norm_num))) d222 d223 (by norm_num) below
  have e4 : P (168895069296434 + 3^30*m) ↔ P (4560166871003654 + 3^33*m) :=
    link hp 351071455150162 28 13 hsrc (Or.inr (Or.inr (by norm_num))) d224 d225 (by norm_num) below
  have e5 : P (4560166871003654 + 3^33*m) ↔ P (695041437434 + 3^25*m) :=
    link hp 394955387043931 25 15 hsrc (Or.inr (Or.inl (by norm_num))) d226 d227 (by norm_num) below
  have L10 := lab_odd hp 21 (105 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(105 + 128*m)) ↔ P (2085124312304 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(105 + 128*m) = 3295011258947 + 2^7*3^22*m by ring]
    exact arm hp d228.1 d228.2 (by norm_num)
  have L20 := lab_odd hp 22 (105 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(105 + 128*m)) ↔ P (695041437434 + 3^25*m) := by
    rw [L20, show 2 + 3^23*(105 + 128*m) = 9885033776837 + 2^7*3^23*m by ring]
    exact arm hp d229.1 d229.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 37 mod 128` of height 44: 7 parents link the two labels. -/
theorem cls19 (i m : ℕ) (h : 272 + 432*i = 2^44*(37 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(37 + 128*m)) ↔ P (1 + 2^45*(37 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*37 + 2^51*m := by rw [h]; ring
  have e1 : P (178546216113688 + 3^31*m) ↔ P (6612822819029 + 3^28*m) :=
    link hp 46391585144923 25 14 hsrc (Or.inr (Or.inl (by norm_num))) d230 d231 (by norm_num) below
  have e2 : P (59515405371236 + 3^30*m) ↔ P (178546216113688 + 3^31*m) :=
    link hp 41236964573266 28 12 hsrc (Or.inr (Or.inr (by norm_num))) d232 d233 (by norm_num) below
  have e3 : P (27213262631 + 3^23*m) ↔ P (59515405371236 + 3^30*m) :=
    link hp 183068686025083 46 2 hsrc (Or.inr (Or.inl (by norm_num))) d234 d235 (by norm_num) below
  have e4 : P (2204274273005 + 3^27*m) ↔ P (27213262631 + 3^23*m) :=
    link hp 25744033970731 40 4 hsrc (Or.inr (Or.inl (by norm_num))) d236 d237 (by norm_num) below
  have e5 : P (535638648340225 + 3^32*m) ↔ P (2204274273005 + 3^27*m) :=
    link hp 195493757976658 35 9 hsrc (Or.inr (Or.inr (by norm_num))) d238 d239 (by norm_num) below
  have e6 : P (535638648340225 + 3^32*m) ↔ P (19838468457047 + 3^29*m) :=
    link hp 208762133151835 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d240 d241 (by norm_num) below
  have e7 : P (734758091002 + 3^26*m) ↔ P (19838468457047 + 3^29*m) :=
    link hp 2322198411067 8 22 hsrc (Or.inr (Or.inl (by norm_num))) d242 d243 (by norm_num) below
  have L10 := lab_odd hp 21 (37 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(37 + 128*m)) ↔ P (6612822819029 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(37 + 128*m) = 1161099205535 + 2^7*3^22*m by ring]
    exact arm hp d244.1 d244.2 (by norm_num)
  have L20 := lab_odd hp 22 (37 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(37 + 128*m)) ↔ P (734758091002 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(37 + 128*m) = 3483297616601 + 2^7*3^23*m by ring]
    exact arm hp d245.1 d245.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm))))))).trans L2.symm)

/-- The class `n = 101 mod 128` of height 44: 8 parents link the two labels. -/
theorem cls20 (i m : ℕ) (h : 272 + 432*i = 2^44*(101 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(101 + 128*m)) ↔ P (1 + 2^45*(101 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*101 + 2^51*m := by rw [h]; ring
  have e1 : P (54153657139520 + 3^29*m) ↔ P (6017073015503 + 3^27*m) :=
    link hp 120205729963099 17 19 hsrc (Or.inr (Or.inl (by norm_num))) d246 d247 (by norm_num) below
  have e2 : P (54153657139520 + 3^29*m) ↔ P (54153657139519 + 3^29*m) :=
    link hp 316234147037419 39 6 hsrc (Or.inr (Or.inl (by norm_num))) d248 d249 (by norm_num) below
  have e3 : P (54153657139519 + 3^29*m) ↔ P (668563668395 + 3^25*m) :=
    link hp 124932008706139 44 2 hsrc (Or.inr (Or.inl (by norm_num))) d250 d251 (by norm_num) below
  have e4 : P (668563668395 + 3^25*m) ↔ P (54153657139504 + 3^29*m) :=
    link hp 533645123125492 35 9 hsrc (Or.inl (by norm_num)) d252 d253 (by norm_num) below
  have e5 : P (18051219046502 + 3^28*m) ↔ P (54153657139504 + 3^29*m) :=
    link hp 177881707708498 35 8 hsrc (Or.inr (Or.inr (by norm_num))) d254 d255 (by norm_num) below
  have e6 : P (18051219046502 + 3^28*m) ↔ P (54153657139508 + 3^29*m) :=
    link hp 189954733768795 24 15 hsrc (Or.inr (Or.inl (by norm_num))) d256 d257 (by norm_num) below
  have e7 : P (162460971418502 + 3^30*m) ↔ P (54153657139508 + 3^29*m) :=
    link hp 225131536318555 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d258 d259 (by norm_num) below
  have e8 : P (162460971418502 + 3^30*m) ↔ P (6017073015500 + 3^27*m) :=
    link hp 210822764691538 40 5 hsrc (Or.inr (Or.inr (by norm_num))) d260 d261 (by norm_num) below
  have L10 := lab_odd hp 21 (101 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(101 + 128*m)) ↔ P (6017073015503 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(101 + 128*m) = 3169487020511 + 2^7*3^22*m by ring]
    exact arm hp d262.1 d262.2 (by norm_num)
  have L20 := lab_odd hp 22 (101 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(101 + 128*m)) ↔ P (6017073015500 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(101 + 128*m) = 9508461061529 + 2^7*3^23*m by ring]
    exact arm hp d263.1 d263.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 53 mod 128` of height 44: 5 parents link the two labels. -/
theorem cls21 (i m : ℕ) (h : 272 + 432*i = 2^44*(53 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(53 + 128*m)) ↔ P (1 + 2^45*(53 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*53 + 2^51*m := by rw [h]; ring
  have e1 : P (255755390649182 + 3^31*m) ↔ P (3157473958633 + 3^27*m) :=
    link hp 66452811153499 25 14 hsrc (Or.inr (Or.inl (by norm_num))) d264 d265 (by norm_num) below
  have e2 : P (28417265627689 + 3^29*m) ↔ P (255755390649182 + 3^31*m) :=
    link hp 59069165469778 28 12 hsrc (Or.inr (Or.inr (by norm_num))) d266 d267 (by norm_num) below
  have e3 : P (28417265627689 + 3^29*m) ↔ P (350830439848 + 3^25*m) :=
    link hp 63078254337115 17 19 hsrc (Or.inr (Or.inl (by norm_num))) d268 d269 (by norm_num) below
  have e4 : P (350830439848 + 3^25*m) ↔ P (767266171947008 + 3^32*m) :=
    link hp 39916707822676 10 23 hsrc (Or.inl (by norm_num)) d270 d271 (by norm_num) below
  have e5 : P (767266171947008 + 3^32*m) ↔ P (9472421875889 + 3^28*m) :=
    link hp 124458488561746 37 7 hsrc (Or.inr (Or.inr (by norm_num))) d272 d273 (by norm_num) below
  have L10 := lab_odd hp 21 (53 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(53 + 128*m)) ↔ P (3157473958633 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(53 + 128*m) = 1663196159279 + 2^7*3^22*m by ring]
    exact arm hp d274.1 d274.2 (by norm_num)
  have L20 := lab_odd hp 22 (53 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(53 + 128*m)) ↔ P (9472421875889 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(53 + 128*m) = 4989588477833 + 2^7*3^23*m by ring]
    exact arm hp d275.1 d275.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 117 mod 128` of height 44: 10 parents link the two labels. -/
theorem cls22 (i m : ℕ) (h : 272 + 432*i = 2^44*(117 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(117 + 128*m)) ↔ P (1 + 2^45*(117 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*117 + 2^51*m := by rw [h]; ring
  have e1 : P (188197362930428 + 3^30*m) ↔ P (20910818103380 + 3^28*m) :=
    link hp 289446436012267 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d276 d277 (by norm_num) below
  have e2 : P (188197362930428 + 3^30*m) ↔ P (2323424233709 + 3^26*m) :=
    link hp 110023286390875 23 15 hsrc (Or.inr (Or.inl (by norm_num))) d278 d279 (by norm_num) below
  have e3 : P (2323424233709 + 3^26*m) ↔ P (564592088790976 + 3^31*m) :=
    link hp 88118015382100 10 23 hsrc (Or.inl (by norm_num)) d280 d281 (by norm_num) below
  have e4 : P (564592088790976 + 3^31*m) ↔ P (62732454310109 + 3^29*m) :=
    link hp 274747984183378 37 7 hsrc (Or.inr (Or.inr (by norm_num))) d282 d283 (by norm_num) below
  have e5 : P (188197362930316 + 3^30*m) ↔ P (62732454310109 + 3^29*m) :=
    link hp 347727917482075 31 11 hsrc (Or.inr (Or.inl (by norm_num))) d284 d285 (by norm_num) below
  have e6 : P (188197362930316 + 3^30*m) ↔ P (62732454310106 + 3^29*m) :=
    link hp 325627240513618 42 4 hsrc (Or.inr (Or.inr (by norm_num))) d286 d287 (by norm_num) below
  have e7 : P (188197362930310 + 3^30*m) ↔ P (62732454310106 + 3^29*m) :=
    link hp 391193907167323 28 13 hsrc (Or.inr (Or.inl (by norm_num))) d288 d289 (by norm_num) below
  have e8 : P (188197362930310 + 3^30*m) ↔ P (62732454310103 + 3^29*m) :=
    link hp 366330645577810 39 6 hsrc (Or.inr (Or.inr (by norm_num))) d290 d291 (by norm_num) below
  have e9 : P (62732454310103 + 3^29*m) ↔ P (188197362930307 + 3^30*m) :=
    link hp 371328591568978 20 18 hsrc (Or.inr (Or.inr (by norm_num))) d292 d293 (by norm_num) below
  have e10 : P (6970272701123 + 3^27*m) ↔ P (188197362930307 + 3^30*m) :=
    link hp 88118015382091 10 23 hsrc (Or.inr (Or.inl (by norm_num))) d294 d295 (by norm_num) below
  have L10 := lab_odd hp 21 (117 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(117 + 128*m)) ↔ P (20910818103380 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(117 + 128*m) = 3671583974255 + 2^7*3^22*m by ring]
    exact arm hp d296.1 d296.2 (by norm_num)
  have L20 := lab_odd hp 22 (117 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(117 + 128*m)) ↔ P (6970272701123 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(117 + 128*m) = 11014751922761 + 2^7*3^23*m by ring]
    exact arm hp d297.1 d297.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm.trans
    (e8.trans
    (e9.trans
    (e10.symm)))))))))).trans L2.symm)

/-- The class `n = 13 mod 128` of height 44: 4 parents link the two labels. -/
theorem cls23 (i m : ℕ) (h : 272 + 432*i = 2^44*(13 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(13 + 128*m)) ↔ P (1 + 2^45*(13 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*13 + 2^51*m := by rw [h]; ring
  have e1 : P (774474744575 + 3^27*m) ↔ P (86052749402 + 3^25*m) :=
    link hp 72361609003531 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d298 d299 (by norm_num) below
  have e2 : P (86052749402 + 3^25*m) ↔ P (62732454310322 + 3^31*m) :=
    link hp 68686996046068 35 9 hsrc (Or.inl (by norm_num)) d300 d301 (by norm_num) below
  have e3 : P (62732454310331 + 3^31*m) ↔ P (62732454310322 + 3^31*m) :=
    link hp 22895665348690 35 8 hsrc (Or.inr (Or.inr (by norm_num))) d302 d303 (by norm_num) below
  have e4 : P (774474744572 + 3^27*m) ↔ P (62732454310331 + 3^31*m) :=
    link hp 58745343588274 11 24 hsrc (Or.inr (Or.inr (by norm_num))) d304 d305 (by norm_num) below
  have L10 := lab_odd hp 21 (13 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(13 + 128*m)) ↔ P (774474744575 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(13 + 128*m) = 407953774919 + 2^7*3^22*m by ring]
    exact arm hp d306.1 d306.2 (by norm_num)
  have L20 := lab_odd hp 22 (13 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(13 + 128*m)) ↔ P (774474744572 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(13 + 128*m) = 1223861324753 + 2^7*3^23*m by ring]
    exact arm hp d307.1 d307.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 77 mod 128` of height 44: 7 parents link the two labels. -/
theorem cls24 (i m : ℕ) (h : 272 + 432*i = 2^44*(77 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(77 + 128*m)) ↔ P (1 + 2^45*(77 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*77 + 2^51*m := by rw [h]; ring
  have e1 : P (1529091162356 + 3^26*m) ↔ P (13761820461200 + 3^28*m) :=
    link hp 428603376402811 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d308 d309 (by norm_num) below
  have e2 : P (169899018047 + 3^24*m) ↔ P (13761820461200 + 3^28*m) :=
    link hp 285735584268532 44 3 hsrc (Or.inl (by norm_num)) d310 d311 (by norm_num) below
  have e3 : P (169899018047 + 3^24*m) ↔ P (509697054119 + 3^25*m) :=
    link hp 380980779024916 46 2 hsrc (Or.inl (by norm_num)) d312 d313 (by norm_num) below
  have e4 : P (123856384150730 + 3^30*m) ↔ P (509697054119 + 3^25*m) :=
    link hp 271225574129755 36 8 hsrc (Or.inr (Or.inl (by norm_num))) d314 d315 (by norm_num) below
  have e5 : P (1114707457356562 + 3^32*m) ↔ P (123856384150730 + 3^30*m) :=
    link hp 274925976450139 17 20 hsrc (Or.inr (Or.inl (by norm_num))) d316 d317 (by norm_num) below
  have e6 : P (1114707457356562 + 3^32*m) ↔ P (1114707457356545 + 3^32*m) :=
    link hp 257452400443474 28 13 hsrc (Or.inr (Or.inr (by norm_num))) d318 d319 (by norm_num) below
  have e7 : P (1114707457356545 + 3^32*m) ↔ P (1529091162355 + 3^26*m) :=
    link hp 289633950498907 25 15 hsrc (Or.inr (Or.inl (by norm_num))) d320 d321 (by norm_num) below
  have L10 := lab_odd hp 21 (77 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(77 + 128*m)) ↔ P (1529091162356 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(77 + 128*m) = 2416341589895 + 2^7*3^22*m by ring]
    exact arm hp d322.1 d322.2 (by norm_num)
  have L20 := lab_odd hp 22 (77 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(77 + 128*m)) ↔ P (1529091162355 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(77 + 128*m) = 7249024769681 + 2^7*3^23*m by ring]
    exact arm hp d323.1 d323.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 109 mod 128` of height 44: 6 parents link the two labels. -/
theorem cls25 (i m : ℕ) (h : 272 + 432*i = 2^44*(109 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(109 + 128*m)) ↔ P (1 + 2^45*(109 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*109 + 2^51*m := by rw [h]; ring
  have e1 : P (19481018574941 + 3^28*m) ↔ P (6493672858315 + 3^27*m) :=
    link hp 136667102183515 25 14 hsrc (Or.inr (Or.inl (by norm_num))) d324 d325 (by norm_num) below
  have e2 : P (175329167174477 + 3^30*m) ↔ P (19481018574941 + 3^28*m) :=
    link hp 121481868607570 28 12 hsrc (Or.inr (Or.inr (by norm_num))) d326 d327 (by norm_num) below
  have e3 : P (240506402161 + 3^24*m) ↔ P (175329167174477 + 3^30*m) :=
    link hp 539310453424507 46 2 hsrc (Or.inr (Or.inl (by norm_num))) d328 d329 (by norm_num) below
  have e4 : P (240506402161 + 3^24*m) ↔ P (58443055724312 + 3^29*m) :=
    link hp 215967766411531 32 10 hsrc (Or.inr (Or.inl (by norm_num))) d330 d331 (by norm_num) below
  have e5 : P (19481018574928 + 3^28*m) ↔ P (58443055724312 + 3^29*m) :=
    link hp 75840532512148 40 4 hsrc (Or.inl (by norm_num)) d332 d333 (by norm_num) below
  have e6 : P (19481018574928 + 3^28*m) ↔ P (721519206479 + 3^25*m) :=
    link hp 102500326637524 23 15 hsrc (Or.inl (by norm_num)) d334 d335 (by norm_num) below
  have L10 := lab_odd hp 21 (109 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(109 + 128*m)) ↔ P (6493672858315 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(109 + 128*m) = 3420535497383 + 2^7*3^22*m by ring]
    exact arm hp d336.1 d336.2 (by norm_num)
  have L20 := lab_odd hp 22 (109 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(109 + 128*m)) ↔ P (721519206479 + 3^25*m) := by
    rw [L20, show 2 + 3^23*(109 + 128*m) = 10261606492145 + 2^7*3^23*m by ring]
    exact arm hp d337.1 d337.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 61 mod 128` of height 44: 4 parents link the two labels. -/
theorem cls26 (i m : ℕ) (h : 272 + 432*i = 2^44*(61 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(61 + 128*m)) ↔ P (1 + 2^45*(61 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*61 + 2^51*m := by rw [h]; ring
  have e1 : P (294359977916797 + 3^31*m) ↔ P (1211357933815 + 3^26*m) :=
    link hp 120862694965339 32 10 hsrc (Or.inr (Or.inl (by norm_num))) d338 d339 (by norm_num) below
  have e2 : P (294359977916797 + 3^31*m) ↔ P (294359977916792 + 3^31*m) :=
    link hp 113180978184274 43 3 hsrc (Or.inr (Or.inr (by norm_num))) d340 d341 (by norm_num) below
  have e3 : P (294359977916792 + 3^31*m) ↔ P (98119992638927 + 3^30*m) :=
    link hp 114725136236626 24 15 hsrc (Or.inr (Or.inr (by norm_num))) d342 d343 (by norm_num) below
  have e4 : P (98119992638927 + 3^30*m) ↔ P (10902221404325 + 3^28*m) :=
    link hp 339542934552811 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d344 d345 (by norm_num) below
  have L10 := lab_odd hp 21 (61 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(61 + 128*m)) ↔ P (1211357933815 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(61 + 128*m) = 1914244636151 + 2^7*3^22*m by ring]
    exact arm hp d346.1 d346.2 (by norm_num)
  have L20 := lab_odd hp 22 (61 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(61 + 128*m)) ↔ P (10902221404325 + 3^28*m) := by
    rw [L20, show 2 + 3^23*(61 + 128*m) = 5742733908449 + 2^7*3^23*m by ring]
    exact arm hp d347.1 d347.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 125 mod 128` of height 44: 4 parents link the two labels. -/
theorem cls27 (i m : ℕ) (h : 272 + 432*i = 2^44*(125 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(125 + 128*m)) ↔ P (1 + 2^45*(125 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*125 + 2^51*m := by rw [h]; ring
  have e1 : P (7446872543939 + 3^27*m) ↔ P (67021852895450 + 3^29*m) :=
    link hp 117546246144091 23 15 hsrc (Or.inr (Or.inl (by norm_num))) d348 d349 (by norm_num) below
  have e2 : P (67021852895450 + 3^29*m) ↔ P (2482290847984 + 3^26*m) :=
    link hp 660451885056523 35 9 hsrc (Or.inr (Or.inl (by norm_num))) d350 d351 (by norm_num) below
  have e3 : P (2482290847984 + 3^26*m) ↔ P (2482290847979 + 3^26*m) :=
    link hp 417942208512244 28 13 hsrc (Or.inl (by norm_num)) d352 d353 (by norm_num) below
  have e4 : P (2482290847979 + 3^26*m) ↔ P (7446872543935 + 3^27*m) :=
    link hp 31381059609010 10 22 hsrc (Or.inr (Or.inr (by norm_num))) d354 d355 (by norm_num) below
  have L10 := lab_odd hp 21 (125 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(125 + 128*m)) ↔ P (7446872543939 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(125 + 128*m) = 3922632451127 + 2^7*3^22*m by ring]
    exact arm hp d356.1 d356.2 (by norm_num)
  have L20 := lab_odd hp 22 (125 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(125 + 128*m)) ↔ P (7446872543935 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(125 + 128*m) = 11767897353377 + 2^7*3^23*m by ring]
    exact arm hp d357.1 d357.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 67 mod 128` of height 44: 4 parents link the two labels. -/
theorem cls28 (i m : ℕ) (h : 272 + 432*i = 2^44*(67 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(67 + 128*m)) ↔ P (1 + 2^45*(67 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*67 + 2^51*m := by rw [h]; ring
  have e1 : P (147834210502 + 3^24*m) ↔ P (107771139455953 + 3^30*m) :=
    link hp 252019151733106 25 15 hsrc (Or.inr (Or.inr (by norm_num))) d358 d359 (by norm_num) below
  have e2 : P (107771139455953 + 3^30*m) ↔ P (49278070169 + 3^23*m) :=
    link hp 372940600246795 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d360 d361 (by norm_num) below
  have e3 : P (49278070169 + 3^23*m) ↔ P (35923713151958 + 3^29*m) :=
    link hp 354002210390260 35 9 hsrc (Or.inl (by norm_num)) d362 d363 (by norm_num) below
  have e4 : P (35923713151958 + 3^29*m) ↔ P (1330507894517 + 3^26*m) :=
    link hp 126009575866459 24 15 hsrc (Or.inr (Or.inl (by norm_num))) d364 d365 (by norm_num) below
  have L10 := lab_odd hp 21 (67 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(67 + 128*m)) ↔ P (147834210502 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(67 + 128*m) = 2102530993805 + 2^7*3^22*m by ring]
    exact arm hp d366.1 d366.2 (by norm_num)
  have L20 := lab_odd hp 22 (67 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(67 + 128*m)) ↔ P (1330507894517 + 3^26*m) := by
    rw [L20, show 2 + 3^23*(67 + 128*m) = 6307592981411 + 2^7*3^23*m by ring]
    exact arm hp d367.1 d367.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 35 mod 128` of height 44: 3 parents link the two labels. -/
theorem cls29 (i m : ℕ) (h : 272 + 432*i = 2^44*(35 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(35 + 128*m)) ↔ P (1 + 2^45*(35 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*35 + 2^51*m := by rw [h]; ring
  have e1 : P (506685207891086 + 3^32*m) ↔ P (695041437437 + 3^26*m) :=
    link hp 24684711690331 21 16 hsrc (Or.inr (Or.inl (by norm_num))) d368 d369 (by norm_num) below
  have e2 : P (506685207891086 + 3^32*m) ↔ P (2860252829 + 3^21*m) :=
    link hp 146114787410443 41 5 hsrc (Or.inr (Or.inl (by norm_num))) d370 d371 (by norm_num) below
  have e3 : P (2860252829 + 3^21*m) ↔ P (2085124312304 + 3^27*m) :=
    link hp 184926527815924 35 9 hsrc (Or.inl (by norm_num)) d218 d219 (by norm_num) below
  have L10 := lab_odd hp 21 (35 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(35 + 128*m)) ↔ P (695041437437 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(35 + 128*m) = 1098337086317 + 2^7*3^22*m by ring]
    exact arm hp d372.1 d372.2 (by norm_num)
  have L20 := lab_odd hp 22 (35 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(35 + 128*m)) ↔ P (2085124312304 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(35 + 128*m) = 3295011258947 + 2^7*3^23*m by ring]
    exact arm hp d228.1 d228.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 51 mod 128` of height 44: 3 parents link the two labels. -/
theorem cls30 (i m : ℕ) (h : 272 + 432*i = 2^44*(51 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(51 + 128*m)) ↔ P (1 + 2^45*(51 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*51 + 2^51*m := by rw [h]; ring
  have e1 : P (3038323997933 + 3^27*m) ↔ P (9114971993795 + 3^28*m) :=
    link hp 101049138413803 32 10 hsrc (Or.inr (Or.inl (by norm_num))) d373 d374 (by norm_num) below
  have e2 : P (1012774665977 + 3^26*m) ↔ P (9114971993795 + 3^28*m) :=
    link hp 255780631609867 27 14 hsrc (Or.inr (Or.inl (by norm_num))) d375 d376 (by norm_num) below
  have e3 : P (3038323997927 + 3^27*m) ↔ P (1012774665977 + 3^26*m) :=
    link hp 113680280715355 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d377 d378 (by norm_num) below
  have L10 := lab_odd hp 21 (51 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(51 + 128*m)) ↔ P (3038323997933 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(51 + 128*m) = 1600434040061 + 2^7*3^22*m by ring]
    exact arm hp d179.1 d179.2 (by norm_num)
  have L20 := lab_odd hp 22 (51 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(51 + 128*m)) ↔ P (3038323997927 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(51 + 128*m) = 4801302120179 + 2^7*3^23*m by ring]
    exact arm hp d379.1 d379.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 123 mod 128` of height 44: 7 parents link the two labels. -/
theorem cls31 (i m : ℕ) (h : 272 + 432*i = 2^44*(123 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^43*(123 + 128*m)) ↔ P (1 + 2^45*(123 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^44*123 + 2^51*m := by rw [h]; ring
  have e1 : P (814191398138 + 3^25*m) ↔ P (90465710905 + 3^23*m) :=
    link hp 324942327448075 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d380 d381 (by norm_num) below
  have e2 : P (90465710905 + 3^23*m) ↔ P (197848509747281 + 3^30*m) :=
    link hp 649884654895348 35 9 hsrc (Or.inl (by norm_num)) d382 d383 (by norm_num) below
  have e3 : P (1780636587725537 + 3^32*m) ↔ P (197848509747281 + 3^30*m) :=
    link hp 216628218298450 35 8 hsrc (Or.inr (Or.inr (by norm_num))) d384 d385 (by norm_num) below
  have e4 : P (21983167749698 + 3^28*m) ↔ P (1780636587725537 + 3^32*m) :=
    link hp 585556625166571 19 19 hsrc (Or.inr (Or.inl (by norm_num))) d386 d387 (by norm_num) below
  have e5 : P (197848509747263 + 3^30*m) ↔ P (21983167749698 + 3^28*m) :=
    link hp 308441349881947 26 14 hsrc (Or.inr (Or.inl (by norm_num))) d388 d389 (by norm_num) below
  have e6 : P (593545529241794 + 3^31*m) ↔ P (197848509747263 + 3^30*m) :=
    link hp 274170088783954 29 12 hsrc (Or.inr (Or.inr (by norm_num))) d390 d391 (by norm_num) below
  have e7 : P (593545529241794 + 3^31*m) ↔ P (7327722583232 + 3^27*m) :=
    link hp 292778312583259 18 19 hsrc (Or.inr (Or.inl (by norm_num))) d392 d393 (by norm_num) below
  have L10 := lab_odd hp 21 (123 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(123 + 128*m)) ↔ P (814191398138 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(123 + 128*m) = 3859870331909 + 2^7*3^22*m by ring]
    exact arm hp d217.1 d217.2 (by norm_num)
  have L20 := lab_odd hp 22 (123 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L20
  have L2 : P (1 + 2^45*(123 + 128*m)) ↔ P (7327722583232 + 3^27*m) := by
    rw [L20, show 2 + 3^23*(123 + 128*m) = 11579610995723 + 2^7*3^23*m by ring]
    exact arm hp d394.1 d394.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

end CollatzConjecture.ThreeSplit303A44p1
