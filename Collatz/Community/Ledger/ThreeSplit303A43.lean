import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 43, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `43` as
`X_42(n) ↔ X_44(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 31 dyadic classes `n = r mod 2^t` below, which partition them
exactly (the top theorem proves the partition in Lean from `n % 2 = 1`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^43 r`
(or `9c ≤ 1 + 2^47 r`) and the slope, both numerals here. One parent is one application of
`link`, which folds the purchase and both arms into a single lemma. Certificates and the exact
replay are wmid's class files; this file was re-verified in exact integers before Lean (every
arm normal form, the label join by direct `T` iteration, every price and rank, for 84 cofactors
per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A43
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-! ## The forced words, checked by `decide`: `311` runs on the class centres -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d1 : Rn 38 19481971655035 82375281476 19 := by decide
theorem d2 : Rn 38 175337744895314 6672397799495 21 := by decide
theorem d3 : Rn 39 12987981103348 338992928 15 := by decide
theorem d4 : Rn 39 116891829930131 6672397799495 22 := by decide
theorem d5 : Rn 23 433421548075 338992928 8 := by decide
theorem d6 : Rn 23 3900793932674 9152809022 9 := by decide
theorem d7 : Rn 26 14269022155 27458427158 17 := by decide
theorem d8 : Rn 26 128421199394 9152809022 14 := by decide
theorem d9 : Rn 3 73222472422 82375281476 2 := by decide
theorem d10 : Rn 3 219667417264 27458427158 0 := by decide
theorem d11 : Rn 42 2473901163028 72641342 17 := by decide
theorem d12 : Rn 42 22265110467251 1961316226 18 := by decide
theorem d13 : Rn 35 57982056715 72641342 16 := by decide
theorem d14 : Rn 35 521838510434 217924019 15 := by decide
theorem d15 : Rn 26 1019215828 5883948677 18 := by decide
theorem d16 : Rn 26 9172942451 217924019 13 := by decide
theorem d17 : Rn 4 10460353204 1961316226 1 := by decide
theorem d18 : Rn 4 31381059610 5883948677 1 := by decide
theorem d19 : Rn 32 66045188506546 73549358461 14 := by decide
theorem d20 : Rn 32 594406696558913 220648075379 13 := by decide
theorem d21 : Rn 32 66045188505844 73549358461 14 := by decide
theorem d22 : Rn 32 594406696552595 53617482316520 18 := by decide
theorem d23 : Rn 32 22015062835282 53617482316529 21 := by decide
theorem d24 : Rn 32 198135565517537 53617482316520 19 := by decide
theorem d25 : Rn 21 23509249228891 53617482316529 14 := by decide
theorem d26 : Rn 21 211583243060018 661944226130 8 := by decide
theorem d27 : Rn 5 261508830076 220648075379 3 := by decide
theorem d28 : Rn 5 784526490226 661944226130 3 := by decide
theorem d29 : Rn 36 2261300279563 38245666400 19 := by decide
theorem d30 : Rn 36 20351702516066 12748555457 16 := by decide
theorem d31 : Rn 33 282662534962 114736999196 20 := by decide
theorem d32 : Rn 33 2543962814657 12748555457 16 := by decide
theorem d33 : Rn 5 135984591640 38245666400 2 := by decide
theorem d34 : Rn 5 407953774918 114736999196 2 := by decide
theorem d35 : Rn 38 2241972926731 28439085271 20 := by decide
theorem d36 : Rn 38 20177756340578 3159898361 16 := by decide
theorem d37 : Rn 29 1064061368875 3159898364 13 := by decide
theorem d38 : Rn 29 9576552319874 3159898361 11 := by decide
theorem d39 : Rn 35 22699975901716 3159898364 14 := by decide
theorem d40 : Rn 35 204299783115443 85317255814 15 := by decide
theorem d41 : Rn 42 35871566856283 20732093162363 26 := by decide
theorem d42 : Rn 42 322844101706546 85317255814 19 := by decide
theorem d43 : Rn 8 7280405829307 6910697720789 5 := by decide
theorem d44 : Rn 8 65523652463762 20732093162363 4 := by decide
theorem d45 : Rn 15 34514516524123 6910697720788 8 := by decide
theorem d46 : Rn 15 310630648717106 6910697720789 6 := by decide
theorem d47 : Rn 26 32320864125010 6910697720788 15 := by decide
theorem d48 : Rn 26 290887777125089 62196279487085 15 := by decide
theorem d49 : Rn 23 36360972140635 62196279487085 15 := by decide
theorem d50 : Rn 23 327248749265714 767855302310 9 := by decide
theorem d51 : Rn 5 303350242888 28439085271 1 := by decide
theorem d52 : Rn 5 910050728662 767855302310 3 := by decide
theorem d53 : Rn 40 52879637348731 18632504143 18 := by decide
theorem d54 : Rn 40 475916736138578 122247859682087 24 := by decide
theorem d55 : Rn 41 35253091565812 2070278239 17 := by decide
theorem d56 : Rn 41 317277824092307 122247859682087 25 := by decide
theorem d57 : Rn 40 17626545784594 6210834715 18 := by decide
theorem d58 : Rn 40 158638912061345 2070278239 15 := by decide
theorem d59 : Rn 38 39659728011508 6210834715 16 := by decide
theorem d60 : Rn 38 356937552103571 503077611860 18 := by decide
theorem d61 : Rn 5 198746710858 18632504143 1 := by decide
theorem d62 : Rn 5 596240132572 503077611860 3 := by decide
theorem d63 : Rn 43 66795331387924 980658113 17 := by decide
theorem d64 : Rn 43 601157982491315 79433307136 19 := by decide
theorem d65 : Rn 36 42268920644980 980658113 13 := by decide
theorem d66 : Rn 36 380420285804819 26477769046 14 := by decide
theorem d67 : Rn 30 53496602689780 26477769046 12 := by decide
theorem d68 : Rn 30 481469424208019 19302293633966 16 := by decide
theorem d69 : Rn 30 17832200896594 57906880901903 20 := by decide
theorem d70 : Rn 30 160489808069345 19302293633966 17 := by decide
theorem d71 : Rn 19 19042491875419 57906880901903 13 := by decide
theorem d72 : Rn 19 171382426878770 238299921407 6 := by decide
theorem d73 : Rn 5 282429536482 79433307136 2 := by decide
theorem d74 : Rn 5 847288609444 238299921407 2 := by decide
theorem d75 : Rn 40 57054345560596 6701163772 17 := by decide
theorem d76 : Rn 40 513489110045363 180931421810 18 := by decide
theorem d77 : Rn 28 10154447732980 6701163772 11 := by decide
theorem d78 : Rn 28 91390029596819 60310473938 11 := by decide
theorem d79 : Rn 28 91390029594868 60310473938 11 := by decide
theorem d80 : Rn 28 822510266353811 542794265426 11 := by decide
theorem d81 : Rn 6 428874481324 180931421810 3 := by decide
theorem d82 : Rn 6 1286623443970 542794265426 3 := by decide
theorem d83 : Rn 40 8194797598987 25987439989 20 := by decide
theorem d84 : Rn 40 73753178390882 8662479995 17 := by decide
theorem d85 : Rn 38 6146098199083 701660879696 22 := by decide
theorem d86 : Rn 38 55314883791746 8662479995 16 := by decide
theorem d87 : Rn 6 554398719760 25987439989 1 := by decide
theorem d88 : Rn 6 1663196159278 701660879696 3 := by decide
theorem d89 : Rn 37 4696546736395 4412961508 17 := by decide
theorem d90 : Rn 37 42268920627554 4412961506 15 := by decide
theorem d91 : Rn 40 4174708209931 13238884523 20 := by decide
theorem d92 : Rn 40 37572373889378 4412961506 17 := by decide
theorem d93 : Rn 6 31381059610 4412961508 2 := by decide
theorem d94 : Rn 6 94143178828 13238884523 2 := by decide
theorem d95 : Rn 28 26005292974324 17161516975 11 := by decide
theorem d96 : Rn 28 234047636768915 154453652765 11 := by decide
theorem d97 : Rn 36 82189567918324 17161516975 15 := by decide
theorem d98 : Rn 36 739706111264915 12510745873847 19 := by decide
theorem d99 : Rn 36 27396522639442 112596712864622 24 := by decide
theorem d100 : Rn 36 246568703754977 12510745873847 20 := by decide
theorem d101 : Rn 9 8786696690548 463360958291 3 := by decide
theorem d102 : Rn 9 79080270214931 112596712864622 6 := by decide
theorem d103 : Rn 6 366112362106 154453652765 3 := by decide
theorem d104 : Rn 6 1098337086316 463360958291 3 := by decide
theorem d105 : Rn 6 115063885234 48542576584 3 := by decide
theorem d106 : Rn 6 1035574967105 436883189248 3 := by decide
theorem d107 : Rn 32 14529941471323 106162614986987 22 := by decide
theorem d108 : Rn 32 130769473241906 436883189248 15 := by decide
theorem d109 : Rn 43 13606456393810 106162614986987 29 := by decide
theorem d110 : Rn 43 122458107544289 11795846109664 25 := by decide
theorem d111 : Rn 24 13792092880978 11795846109664 15 := by decide
theorem d112 : Rn 24 124128835928801 106162614986939 15 := by decide
theorem d113 : Rn 7 6213449802619 11795846109662 5 := by decide
theorem d114 : Rn 7 55921048223570 106162614986939 5 := by decide
theorem d115 : Rn 21 15516104491099 1310649567740 11 := by decide
theorem d116 : Rn 21 139644940419890 11795846109662 11 := by decide
theorem d117 : Rn 28 24519276232795 11795846109635 17 := by decide
theorem d118 : Rn 28 220673486095154 1310649567740 13 := by decide
theorem d119 : Rn 31 21794912206930 35387538328909 20 := by decide
theorem d120 : Rn 31 196154209862369 11795846109635 17 := by decide
theorem d121 : Rn 20 23274156736603 35387538328909 13 := by decide
theorem d122 : Rn 20 209467410629426 3931948703213 9 := by decide
theorem d123 : Rn 25 27584185761883 35387538328889 16 := by decide
theorem d124 : Rn 25 248257671856946 3931948703213 12 := by decide
theorem d125 : Rn 28 24519276232786 11795846109631 17 := by decide
theorem d126 : Rn 28 220673486095073 35387538328889 16 := by decide
theorem d127 : Rn 17 26183426328667 11795846109631 10 := by decide
theorem d128 : Rn 17 235650836958002 11795846109632 8 := by decide
theorem d129 : Rn 36 25831007060059 11795846109632 22 := by decide
theorem d130 : Rn 36 232479063540530 16180858861 14 := by decide
theorem d131 : Rn 6 345191655700 16180858861 1 := by decide
theorem d132 : Rn 34 25243938717787 1244997939389444 25 := by decide
theorem d133 : Rn 34 227195448460082 569272034474 16 := by decide
theorem d134 : Rn 29 63898719879403 1707816103415 15 := by decide
theorem d135 : Rn 29 575088478914626 1244997939389444 19 := by decide
theorem d136 : Rn 36 100975754871163 189757344824 17 := by decide
theorem d137 : Rn 36 908781793840466 1707816103415 17 := by decide
theorem d138 : Rn 6 449795187730 569272034474 4 := by decide
theorem d139 : Rn 6 1349385563188 189757344824 2 := by decide
theorem d140 : Rn 45 180594784862587 53691031675 21 := by decide
theorem d141 : Rn 45 1625353063763282 352266858818945 27 := by decide
theorem d142 : Rn 38 114282637295851 352266858818945 25 := by decide
theorem d143 : Rn 38 1028543735662658 13046920696997 20 := by decide
theorem d144 : Rn 24 45764671832155 13046920696997 14 := by decide
theorem d145 : Rn 24 411882046489394 483219285074 9 := by decide
theorem d146 : Rn 7 763605783820 53691031675 2 := by decide
theorem d147 : Rn 7 2290817351458 483219285074 3 := by decide
theorem d148 : Rn 32 122305904596 893624705272 22 := by decide
theorem d149 : Rn 32 1100753141363 408607547 13 := by decide
theorem d150 : Rn 27 2786281390036 893624705272 16 := by decide
theorem d151 : Rn 27 25076532510323 99291633920 12 := by decide
theorem d152 : Rn 7 4236443047252 99291633920 1 := by decide
theorem d153 : Rn 7 38127987425267 24127867042553 4 := by decide
theorem d154 : Rn 24 9403699691602 8042622347522 15 := by decide
theorem d155 : Rn 24 84633297224417 24127867042553 14 := by decide
theorem d156 : Rn 43 9277129359442 24127867042570 28 := by decide
theorem d157 : Rn 43 83494164234977 8042622347522 25 := by decide
theorem d158 : Rn 32 9906778275931 24127867042570 21 := by decide
theorem d159 : Rn 32 89161004483378 893624705288 16 := by decide
theorem d160 : Rn 7 52301766016 408607547 0 := by decide
theorem d161 : Rn 7 156905298046 893624705288 6 := by decide
theorem d162 : Rn 34 32582292994603 734758091003 18 := by decide
theorem d163 : Rn 34 293240636951426 27213262631 13 := by decide
theorem d164 : Rn 7 387033068512 27213262631 2 := by decide
theorem d165 : Rn 7 1161099205534 734758091003 4 := by decide
theorem d166 : Rn 29 189467134523947 187550864072 12 := by decide
theorem d167 : Rn 29 1705204210715522 62516954690 9 := by decide
theorem d168 : Rn 26 213150526341364 62516954690 9 := by decide
theorem d169 : Rn 26 1918354737072275 5063873329880 11 := by decide
theorem d170 : Rn 7 889130022256 187550864072 3 := by decide
theorem d171 : Rn 7 2667390066766 5063873329880 5 := by decide
theorem d172 : Rn 33 17832200895019 29787490178 15 := by decide
theorem d173 : Rn 33 160489808055170 9929163392 12 := by decide
theorem d174 : Rn 8 94143178828 29787490178 4 := by decide
theorem d175 : Rn 8 282429536482 9929163392 2 := by decide
theorem d176 : Rn 41 10591389350443 151143931633 22 := by decide
theorem d177 : Rn 41 95322504153986 5597923394 17 := by decide
theorem d178 : Rn 38 321713451565588 5597923394 14 := by decide
theorem d179 : Rn 38 2895421064090291 453431794898 16 := by decide
theorem d180 : Rn 8 1433068388812 151143931633 3 := by decide
theorem d181 : Rn 8 4299205166434 453431794898 3 := by decide
theorem d182 : Rn 35 60761573423659 2055336822128 19 := by decide
theorem d183 : Rn 35 546854160812930 8458176223 12 := by decide
theorem d184 : Rn 8 721764371008 8458176223 1 := by decide
theorem d185 : Rn 8 2165293113022 2055336822128 5 := by decide
theorem d186 : Rn 43 138229227454843 54794272052 20 := by decide
theorem d187 : Rn 43 1244063047093586 39945024325766 24 := by decide
theorem d188 : Rn 16 398999712576340 493148448467 4 := by decide
theorem d189 : Rn 16 3590997413187059 39945024325766 6 := by decide
theorem d190 : Rn 27 373640334409972 493148448467 11 := by decide
theorem d191 : Rn 27 3362763009689747 39945024325682 13 := by decide
theorem d192 : Rn 24 140115125403739 39945024325682 14 := by decide
theorem d193 : Rn 24 1261036128633650 4438336036187 10 := by decide
theorem d194 : Rn 8 1558592627248 54794272052 2 := by decide
theorem d195 : Rn 8 4675777881742 4438336036187 5 := by decide
theorem d196 : Rn 36 173478695139883 2934067782311 19 := by decide
theorem d197 : Rn 36 1561308256258946 108669177125 14 := by decide
theorem d198 : Rn 25 185252883923035 237659490367190 16 := by decide
theorem d199 : Rn 25 1667275955307314 2934067782311 10 := by decide
theorem d200 : Rn 47 487358529011947 237659490367190 29 := by decide
theorem d201 : Rn 47 4386226761107522 26406610040798 25 := by decide
theorem d202 : Rn 9 2060689580992 108669177125 3 := by decide
theorem d203 : Rn 9 6182068742974 26406610040798 7 := by decide
theorem d204 : Rn 39 118196426244475 83294648455 18 := by decide
theorem d205 : Rn 39 1063767836200274 249883945364 17 := by decide
theorem d206 : Rn 46 560338613305435 60721798723237 27 := by decide
theorem d207 : Rn 46 5043047519748914 249883945364 20 := by decide
theorem d208 : Rn 32 673165583843419 60721798723235 18 := by decide
theorem d209 : Rn 32 6058490254590770 60721798723237 16 := by decide
theorem d210 : Rn 23 958472091058267 182165396169698 13 := by decide
theorem d211 : Rn 23 8626248819524402 60721798723235 10 := by decide
theorem d212 : Rn 15 909799680184219 546496188509096 9 := by decide
theorem d213 : Rn 15 8188197121657970 182165396169698 6 := by decide
theorem d214 : Rn 45 840507919958098 4918465696581866 30 := by decide
theorem d215 : Rn 45 7564571279622881 546496188509096 26 := by decide
theorem d216 : Rn 34 897554111791195 4918465696581866 23 := by decide
theorem d217 : Rn 34 8077987006120754 20240599574413 16 := by decide
theorem d218 : Rn 9 4738540000960 83294648455 2 := by decide
theorem d219 : Rn 9 14215620002878 20240599574413 6 := by decide
theorem d220 : Rn 43 46849503262987 501422751292 23 := by decide
theorem d221 : Rn 43 421645529366882 6190404337 17 := by decide
theorem d222 : Rn 21 160274306617435 121845728563897 13 := by decide
theorem d223 : Rn 21 1442468759556914 501422751292 6 := by decide
theorem d224 : Rn 32 150087690879058 121845728563897 20 := by decide
theorem d225 : Rn 32 1350789217911521 121845728563895 18 := by decide
theorem d226 : Rn 29 168848652238939 121845728563895 18 := by decide
theorem d227 : Rn 29 1519637870150450 13538414284879 14 := by decide
theorem d228 : Rn 19 120205729963090 40615242854638 11 := by decide
theorem d229 : Rn 19 1081851569667809 13538414284879 8 := by decide
theorem d230 : Rn 38 118587805139026 1096611557075239 26 := by decide
theorem d231 : Rn 38 1067290246251233 40615242854638 21 := by decide
theorem d232 : Rn 27 126636489179227 1096611557075239 19 := by decide
theorem d233 : Rn 27 1139728402613042 13538414284883 13 := by decide
theorem d234 : Rn 9 1056495673504 6190404337 1 := by decide
theorem d235 : Rn 9 3169487020510 13538414284883 7 := by decide
theorem d236 : Rn 28 21268614611035 1136889208379 15 := by decide
theorem d237 : Rn 28 191417531499314 42107007718 10 := by decide
theorem d238 : Rn 36 604973926711540 1136889208379 17 := by decide
theorem d239 : Rn 36 5444765340403859 828792232904783 21 := by decide
theorem d240 : Rn 36 201657975570514 10232002875368 20 := by decide
theorem d241 : Rn 36 1814921780134625 828792232904783 22 := by decide
theorem d242 : Rn 9 2395420883488 42107007718 2 := by decide
theorem d243 : Rn 9 7186262650462 10232002875368 6 := by decide
theorem d244 : Rn 39 49313740752244 11584023959 17 := by decide
theorem d245 : Rn 39 443823666770195 11584023958 15 := by decide
theorem d246 : Rn 42 43834436223220 11584023959 19 := by decide
theorem d247 : Rn 42 394509926008979 312768646847 20 := by decide
theorem d248 : Rn 9 219667417264 11584023958 3 := by decide
theorem d249 : Rn 9 659002251790 312768646847 5 := by decide
theorem d250 : Rn 39 650471723238772 458396376599 18 := by decide
theorem d251 : Rn 39 5854245509148947 458396376596 16 := by decide
theorem d252 : Rn 44 770929449763060 458396376599 21 := by decide
theorem d253 : Rn 44 6938365047867539 111390319512182 24 := by decide
theorem d254 : Rn 25 260482481455186 111390319512182 15 := by decide
theorem d255 : Rn 25 2344342333096673 334170958536539 14 := by decide
theorem d256 : Rn 14 278161712374258 334170958536539 9 := by decide
theorem d257 : Rn 14 2503455411368321 37130106504059 5 := by decide
theorem d258 : Rn 19 329673140591707 37130106504059 10 := by decide
theorem d259 : Rn 19 2967058265325362 1375189129780 5 := by decide
theorem d260 : Rn 9 2897517837232 458396376596 4 := by decide
theorem d261 : Rn 9 8692553511694 1375189129780 4 := by decide
theorem d262 : Rn 44 165596759062795 2658533498185 24 := by decide
theorem d263 : Rn 44 1490370831565154 98464203638 19 := by decide
theorem d264 : Rn 13 268872918729940 2658533498185 4 := by decide
theorem d265 : Rn 13 2419856268569459 23926801483658 4 := by decide
theorem d266 : Rn 40 838333592764498 23926801483658 22 := by decide
theorem d267 : Rn 40 7545002334880481 215341213352924 22 := by decide
theorem d268 : Rn 21 849771199936594 215341213352924 12 := by decide
theorem d269 : Rn 21 7647940799429345 215341213352921 10 := by decide
theorem d270 : Rn 10 302482033571179 215341213352921 6 := by decide
theorem d271 : Rn 10 2722338302140610 646023640058759 5 := by decide
theorem d272 : Rn 29 895232210632786 5814212760528853 20 := by decide
theorem d273 : Rn 29 8057089895695073 646023640058759 16 := by decide
theorem d274 : Rn 48 883182715011154 17442638281586591 33 := by decide
theorem d275 : Rn 48 7948644435100385 5814212760528853 30 := by decide
theorem d276 : Rn 37 943125291860059 17442638281586591 26 := by decide
theorem d277 : Rn 37 8488127626740530 71780404450978 19 := by decide
theorem d278 : Rn 27 671424157974619 7975600494553 13 := by decide
theorem d279 : Rn 27 6042817421771570 71780404450978 13 := by decide
theorem d280 : Rn 24 755352177721435 71780404450976 13 := by decide
theorem d281 : Rn 24 6798169599492914 7975600494553 9 := by decide
theorem d282 : Rn 35 707343968895067 71780404450976 20 := by decide
theorem d283 : Rn 35 6366095720055602 7975600494554 16 := by decide
theorem d284 : Rn 10 3734346093472 98464203638 3 := by decide
theorem d285 : Rn 10 11203038280414 7975600494554 6 := by decide
theorem d286 : Rn 28 121063926399508 719036915638 13 := by decide
theorem d287 : Rn 28 1089575337595571 79892990626 9 := by decide
theorem d288 : Rn 48 2149820110209268 719036915638 23 := by decide
theorem d289 : Rn 48 19348380991883411 524177911494938 27 := by decide
theorem d290 : Rn 18 775684004984155 524177911494938 11 := by decide
theorem d291 : Rn 18 6981156044857394 58241990166104 7 := by decide
theorem d292 : Rn 10 9090046933408 79892990626 2 := by decide
theorem d293 : Rn 10 27270140800222 58241990166104 7 := by decide
theorem d294 : Rn 25 228039717519883 1203911061272 11 := by decide
theorem d295 : Rn 25 2052357457678946 401303687093 8 := by decide
theorem d296 : Rn 47 599921031905371 32505598654271 27 := by decide
theorem d297 : Rn 47 5399289287148338 1203911061272 22 := by decide
theorem d298 : Rn 20 577225534970962 292550387888438 12 := by decide
theorem d299 : Rn 20 5195029814738657 32505598654271 8 := by decide
theorem d300 : Rn 39 569456292003922 2632953490995941 26 := by decide
theorem d301 : Rn 39 5125106628035297 292550387888438 22 := by decide
theorem d302 : Rn 28 608105913385051 2632953490995941 19 := by decide
theorem d303 : Rn 28 5472953220465458 3611733183808 11 := by decide
theorem d304 : Rn 10 5073271303456 401303687093 4 := by decide
theorem d305 : Rn 10 15219813910366 3611733183808 5 := by decide
theorem d306 : Rn 37 877960705866283 2474843975434 18 := by decide
theorem d307 : Rn 37 7901646352796546 274982663938 14 := by decide
theorem d308 : Rn 29 833376763773019 22273595778905 15 := by decide
theorem d309 : Rn 29 7500390873957170 2474843975434 11 := by decide
theorem d310 : Rn 10 10428972143392 274982663938 3 := by decide
theorem d311 : Rn 10 31286916430174 22273595778905 6 := by decide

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

/-- The class `n = 7 mod 8` of height 43: 4 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^43*(7 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(7 + 8*m)) ↔ P (1 + 2^44*(7 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^43*7 + 2^46*m := by rw [h]; ring
  have e1 : P (82375281476 + 3^23*m) ↔ P (6672397799495 + 3^27*m) :=
    link hp 19481971655035 38 4 hsrc (Or.inr (Or.inl (by norm_num))) d1 d2 (by norm_num) below
  have e2 : P (338992928 + 3^18*m) ↔ P (6672397799495 + 3^27*m) :=
    link hp 12987981103348 39 3 hsrc (Or.inl (by norm_num)) d3 d4 (by norm_num) below
  have e3 : P (338992928 + 3^18*m) ↔ P (9152809022 + 3^21*m) :=
    link hp 433421548075 23 10 hsrc (Or.inr (Or.inl (by norm_num))) d5 d6 (by norm_num) below
  have e4 : P (27458427158 + 3^22*m) ↔ P (9152809022 + 3^21*m) :=
    link hp 14269022155 26 5 hsrc (Or.inr (Or.inl (by norm_num))) d7 d8 (by norm_num) below
  have L10 := lab_even hp 21 (7 + 8*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(7 + 8*m)) ↔ P (82375281476 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(7 + 8*m) = 73222472422 + 2^3*3^21*m by ring]
    exact arm hp d9.1 d9.2 (by norm_num)
  have L20 := lab_even hp 22 (7 + 8*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(7 + 8*m)) ↔ P (27458427158 + 3^22*m) := by
    rw [L20, show 1 + 3^22*(7 + 8*m) = 219667417264 + 2^3*3^22*m by ring]
    exact arm hp d10.1 d10.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 1 mod 16` of height 43: 3 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^43*(1 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(1 + 16*m)) ↔ P (1 + 2^44*(1 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^43*1 + 2^47*m := by rw [h]; ring
  have e1 : P (72641342 + 3^19*m) ↔ P (1961316226 + 3^22*m) :=
    link hp 2473901163028 42 2 hsrc (Or.inl (by norm_num)) d11 d12 (by norm_num) below
  have e2 : P (72641342 + 3^19*m) ↔ P (217924019 + 3^20*m) :=
    link hp 57982056715 35 3 hsrc (Or.inr (Or.inl (by norm_num))) d13 d14 (by norm_num) below
  have e3 : P (5883948677 + 3^23*m) ↔ P (217924019 + 3^20*m) :=
    link hp 1019215828 26 5 hsrc (Or.inl (by norm_num)) d15 d16 (by norm_num) below
  have L10 := lab_even hp 21 (1 + 16*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(1 + 16*m)) ↔ P (1961316226 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(1 + 16*m) = 10460353204 + 2^4*3^21*m by ring]
    exact arm hp d17.1 d17.2 (by norm_num)
  have L20 := lab_even hp 22 (1 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(1 + 16*m)) ↔ P (5883948677 + 3^23*m) := by
    rw [L20, show 1 + 3^22*(1 + 16*m) = 31381059610 + 2^4*3^22*m by ring]
    exact arm hp d18.1 d18.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 25 mod 32` of height 43: 4 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^43*(25 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(25 + 32*m)) ↔ P (1 + 2^44*(25 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^43*25 + 2^48*m := by rw [h]; ring
  have e1 : P (73549358461 + 3^23*m) ↔ P (220648075379 + 3^24*m) :=
    link hp 66045188506546 32 9 hsrc (Or.inr (Or.inr (by norm_num))) d19 d20 (by norm_num) below
  have e2 : P (73549358461 + 3^23*m) ↔ P (53617482316520 + 3^29*m) :=
    link hp 66045188505844 32 9 hsrc (Or.inl (by norm_num)) d21 d22 (by norm_num) below
  have e3 : P (53617482316529 + 3^29*m) ↔ P (53617482316520 + 3^29*m) :=
    link hp 22015062835282 32 8 hsrc (Or.inr (Or.inr (by norm_num))) d23 d24 (by norm_num) below
  have e4 : P (53617482316529 + 3^29*m) ↔ P (661944226130 + 3^25*m) :=
    link hp 23509249228891 21 15 hsrc (Or.inr (Or.inl (by norm_num))) d25 d26 (by norm_num) below
  have L10 := lab_even hp 21 (25 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(25 + 32*m)) ↔ P (220648075379 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(25 + 32*m) = 261508830076 + 2^5*3^21*m by ring]
    exact arm hp d27.1 d27.2 (by norm_num)
  have L20 := lab_even hp 22 (25 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(25 + 32*m)) ↔ P (661944226130 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(25 + 32*m) = 784526490226 + 2^5*3^22*m by ring]
    exact arm hp d28.1 d28.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 13 mod 32` of height 43: 2 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^43*(13 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(13 + 32*m)) ↔ P (1 + 2^44*(13 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^43*13 + 2^48*m := by rw [h]; ring
  have e1 : P (38245666400 + 3^23*m) ↔ P (12748555457 + 3^22*m) :=
    link hp 2261300279563 36 4 hsrc (Or.inr (Or.inl (by norm_num))) d29 d30 (by norm_num) below
  have e2 : P (114736999196 + 3^24*m) ↔ P (12748555457 + 3^22*m) :=
    link hp 282662534962 33 4 hsrc (Or.inr (Or.inr (by norm_num))) d31 d32 (by norm_num) below
  have L10 := lab_even hp 21 (13 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(13 + 32*m)) ↔ P (38245666400 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(13 + 32*m) = 135984591640 + 2^5*3^21*m by ring]
    exact arm hp d33.1 d33.2 (by norm_num)
  have L20 := lab_even hp 22 (13 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(13 + 32*m)) ↔ P (114736999196 + 3^24*m) := by
    rw [L20, show 1 + 3^22*(13 + 32*m) = 407953774918 + 2^5*3^22*m by ring]
    exact arm hp d34.1 d34.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 29 mod 32` of height 43: 8 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^43*(29 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(29 + 32*m)) ↔ P (1 + 2^44*(29 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^43*29 + 2^48*m := by rw [h]; ring
  have e1 : P (28439085271 + 3^22*m) ↔ P (3159898361 + 3^20*m) :=
    link hp 2241972926731 38 2 hsrc (Or.inr (Or.inl (by norm_num))) d35 d36 (by norm_num) below
  have e2 : P (3159898364 + 3^20*m) ↔ P (3159898361 + 3^20*m) :=
    link hp 1064061368875 29 7 hsrc (Or.inr (Or.inl (by norm_num))) d37 d38 (by norm_num) below
  have e3 : P (3159898364 + 3^20*m) ↔ P (85317255814 + 3^23*m) :=
    link hp 22699975901716 35 6 hsrc (Or.inl (by norm_num)) d39 d40 (by norm_num) below
  have e4 : P (20732093162363 + 3^28*m) ↔ P (85317255814 + 3^23*m) :=
    link hp 35871566856283 42 2 hsrc (Or.inr (Or.inl (by norm_num))) d41 d42 (by norm_num) below
  have e5 : P (6910697720789 + 3^27*m) ↔ P (20732093162363 + 3^28*m) :=
    link hp 7280405829307 8 22 hsrc (Or.inr (Or.inl (by norm_num))) d43 d44 (by norm_num) below
  have e6 : P (6910697720788 + 3^27*m) ↔ P (6910697720789 + 3^27*m) :=
    link hp 34514516524123 15 19 hsrc (Or.inr (Or.inl (by norm_num))) d45 d46 (by norm_num) below
  have e7 : P (6910697720788 + 3^27*m) ↔ P (62196279487085 + 3^29*m) :=
    link hp 32320864125010 26 12 hsrc (Or.inr (Or.inr (by norm_num))) d47 d48 (by norm_num) below
  have e8 : P (62196279487085 + 3^29*m) ↔ P (767855302310 + 3^25*m) :=
    link hp 36360972140635 23 14 hsrc (Or.inr (Or.inl (by norm_num))) d49 d50 (by norm_num) below
  have L10 := lab_even hp 21 (29 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(29 + 32*m)) ↔ P (28439085271 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(29 + 32*m) = 303350242888 + 2^5*3^21*m by ring]
    exact arm hp d51.1 d51.2 (by norm_num)
  have L20 := lab_even hp 22 (29 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(29 + 32*m)) ↔ P (767855302310 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(29 + 32*m) = 910050728662 + 2^5*3^22*m by ring]
    exact arm hp d52.1 d52.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 19 mod 32` of height 43: 4 parents link the two labels. -/
theorem cls6 (i m : ℕ) (h : 272 + 432*i = 2^43*(19 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(19 + 32*m)) ↔ P (1 + 2^44*(19 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^43*19 + 2^48*m := by rw [h]; ring
  have e1 : P (18632504143 + 3^22*m) ↔ P (122247859682087 + 3^30*m) :=
    link hp 52879637348731 40 4 hsrc (Or.inr (Or.inl (by norm_num))) d53 d54 (by norm_num) below
  have e2 : P (2070278239 + 3^20*m) ↔ P (122247859682087 + 3^30*m) :=
    link hp 35253091565812 41 3 hsrc (Or.inl (by norm_num)) d55 d56 (by norm_num) below
  have e3 : P (6210834715 + 3^21*m) ↔ P (2070278239 + 3^20*m) :=
    link hp 17626545784594 40 3 hsrc (Or.inr (Or.inr (by norm_num))) d57 d58 (by norm_num) below
  have e4 : P (6210834715 + 3^21*m) ↔ P (503077611860 + 3^25*m) :=
    link hp 39659728011508 38 5 hsrc (Or.inl (by norm_num)) d59 d60 (by norm_num) below
  have L10 := lab_even hp 21 (19 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(19 + 32*m)) ↔ P (18632504143 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(19 + 32*m) = 198746710858 + 2^5*3^21*m by ring]
    exact arm hp d61.1 d61.2 (by norm_num)
  have L20 := lab_even hp 22 (19 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(19 + 32*m)) ↔ P (503077611860 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(19 + 32*m) = 596240132572 + 2^5*3^22*m by ring]
    exact arm hp d62.1 d62.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 27 mod 32` of height 43: 5 parents link the two labels. -/
theorem cls7 (i m : ℕ) (h : 272 + 432*i = 2^43*(27 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(27 + 32*m)) ↔ P (1 + 2^44*(27 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^43*27 + 2^48*m := by rw [h]; ring
  have e1 : P (980658113 + 3^19*m) ↔ P (79433307136 + 3^23*m) :=
    link hp 66795331387924 43 2 hsrc (Or.inl (by norm_num)) d63 d64 (by norm_num) below
  have e2 : P (980658113 + 3^19*m) ↔ P (26477769046 + 3^22*m) :=
    link hp 42268920644980 36 6 hsrc (Or.inl (by norm_num)) d65 d66 (by norm_num) below
  have e3 : P (26477769046 + 3^22*m) ↔ P (19302293633966 + 3^28*m) :=
    link hp 53496602689780 30 10 hsrc (Or.inl (by norm_num)) d67 d68 (by norm_num) below
  have e4 : P (57906880901903 + 3^29*m) ↔ P (19302293633966 + 3^28*m) :=
    link hp 17832200896594 30 9 hsrc (Or.inr (Or.inr (by norm_num))) d69 d70 (by norm_num) below
  have e5 : P (57906880901903 + 3^29*m) ↔ P (238299921407 + 3^24*m) :=
    link hp 19042491875419 19 16 hsrc (Or.inr (Or.inl (by norm_num))) d71 d72 (by norm_num) below
  have L10 := lab_even hp 21 (27 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(27 + 32*m)) ↔ P (79433307136 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(27 + 32*m) = 282429536482 + 2^5*3^21*m by ring]
    exact arm hp d73.1 d73.2 (by norm_num)
  have L20 := lab_even hp 22 (27 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(27 + 32*m)) ↔ P (238299921407 + 3^24*m) := by
    rw [L20, show 1 + 3^22*(27 + 32*m) = 847288609444 + 2^5*3^22*m by ring]
    exact arm hp d74.1 d74.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 41 mod 64` of height 43: 3 parents link the two labels. -/
theorem cls8 (i m : ℕ) (h : 272 + 432*i = 2^43*(41 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(41 + 64*m)) ↔ P (1 + 2^44*(41 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^43*41 + 2^49*m := by rw [h]; ring
  have e1 : P (6701163772 + 3^21*m) ↔ P (180931421810 + 3^24*m) :=
    link hp 57054345560596 40 4 hsrc (Or.inl (by norm_num)) d75 d76 (by norm_num) below
  have e2 : P (6701163772 + 3^21*m) ↔ P (60310473938 + 3^23*m) :=
    link hp 10154447732980 28 10 hsrc (Or.inl (by norm_num)) d77 d78 (by norm_num) below
  have e3 : P (60310473938 + 3^23*m) ↔ P (542794265426 + 3^25*m) :=
    link hp 91390029594868 28 12 hsrc (Or.inl (by norm_num)) d79 d80 (by norm_num) below
  have L10 := lab_even hp 21 (41 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(41 + 64*m)) ↔ P (180931421810 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(41 + 64*m) = 428874481324 + 2^6*3^21*m by ring]
    exact arm hp d81.1 d81.2 (by norm_num)
  have L20 := lab_even hp 22 (41 + 64*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(41 + 64*m)) ↔ P (542794265426 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(41 + 64*m) = 1286623443970 + 2^6*3^22*m by ring]
    exact arm hp d82.1 d82.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 53 mod 64` of height 43: 2 parents link the two labels. -/
theorem cls9 (i m : ℕ) (h : 272 + 432*i = 2^43*(53 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(53 + 64*m)) ↔ P (1 + 2^44*(53 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^43*53 + 2^49*m := by rw [h]; ring
  have e1 : P (25987439989 + 3^22*m) ↔ P (8662479995 + 3^21*m) :=
    link hp 8194797598987 40 2 hsrc (Or.inr (Or.inl (by norm_num))) d83 d84 (by norm_num) below
  have e2 : P (701660879696 + 3^25*m) ↔ P (8662479995 + 3^21*m) :=
    link hp 6146098199083 38 3 hsrc (Or.inr (Or.inl (by norm_num))) d85 d86 (by norm_num) below
  have L10 := lab_even hp 21 (53 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(53 + 64*m)) ↔ P (25987439989 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(53 + 64*m) = 554398719760 + 2^6*3^21*m by ring]
    exact arm hp d87.1 d87.2 (by norm_num)
  have L20 := lab_even hp 22 (53 + 64*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(53 + 64*m)) ↔ P (701660879696 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(53 + 64*m) = 1663196159278 + 2^6*3^22*m by ring]
    exact arm hp d88.1 d88.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 3 mod 64` of height 43: 2 parents link the two labels. -/
theorem cls10 (i m : ℕ) (h : 272 + 432*i = 2^43*(3 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(3 + 64*m)) ↔ P (1 + 2^44*(3 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^43*3 + 2^49*m := by rw [h]; ring
  have e1 : P (4412961508 + 3^23*m) ↔ P (4412961506 + 3^23*m) :=
    link hp 4696546736395 37 6 hsrc (Or.inr (Or.inl (by norm_num))) d89 d90 (by norm_num) below
  have e2 : P (13238884523 + 3^24*m) ↔ P (4412961506 + 3^23*m) :=
    link hp 4174708209931 40 4 hsrc (Or.inr (Or.inl (by norm_num))) d91 d92 (by norm_num) below
  have L10 := lab_even hp 21 (3 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(3 + 64*m)) ↔ P (4412961508 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(3 + 64*m) = 31381059610 + 2^6*3^21*m by ring]
    exact arm hp d93.1 d93.2 (by norm_num)
  have L20 := lab_even hp 22 (3 + 64*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(3 + 64*m)) ↔ P (13238884523 + 3^24*m) := by
    rw [L20, show 1 + 3^22*(3 + 64*m) = 94143178828 + 2^6*3^22*m by ring]
    exact arm hp d94.1 d94.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 35 mod 64` of height 43: 4 parents link the two labels. -/
theorem cls11 (i m : ℕ) (h : 272 + 432*i = 2^43*(35 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(35 + 64*m)) ↔ P (1 + 2^44*(35 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^43*35 + 2^49*m := by rw [h]; ring
  have e1 : P (17161516975 + 3^22*m) ↔ P (154453652765 + 3^24*m) :=
    link hp 26005292974324 28 11 hsrc (Or.inl (by norm_num)) d95 d96 (by norm_num) below
  have e2 : P (17161516975 + 3^22*m) ↔ P (12510745873847 + 3^28*m) :=
    link hp 82189567918324 36 7 hsrc (Or.inl (by norm_num)) d97 d98 (by norm_num) below
  have e3 : P (112596712864622 + 3^30*m) ↔ P (12510745873847 + 3^28*m) :=
    link hp 27396522639442 36 6 hsrc (Or.inr (Or.inr (by norm_num))) d99 d100 (by norm_num) below
  have e4 : P (463360958291 + 3^25*m) ↔ P (112596712864622 + 3^30*m) :=
    link hp 8786696690548 9 22 hsrc (Or.inl (by norm_num)) d101 d102 (by norm_num) below
  have L10 := lab_even hp 21 (35 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(35 + 64*m)) ↔ P (154453652765 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(35 + 64*m) = 366112362106 + 2^6*3^21*m by ring]
    exact arm hp d103.1 d103.2 (by norm_num)
  have L20 := lab_even hp 22 (35 + 64*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(35 + 64*m)) ↔ P (463360958291 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(35 + 64*m) = 1098337086316 + 2^6*3^22*m by ring]
    exact arm hp d104.1 d104.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 11 mod 64` of height 43: 13 parents link the two labels. -/
theorem cls12 (i m : ℕ) (h : 272 + 432*i = 2^43*(11 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(11 + 64*m)) ↔ P (1 + 2^44*(11 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^43*11 + 2^49*m := by rw [h]; ring
  have e1 : P (48542576584 + 3^24*m) ↔ P (436883189248 + 3^26*m) :=
    link hp 115063885234 6 21 hsrc (Or.inr (Or.inr (by norm_num))) d105 d106 (by norm_num) below
  have e2 : P (106162614986987 + 3^31*m) ↔ P (436883189248 + 3^26*m) :=
    link hp 14529941471323 32 9 hsrc (Or.inr (Or.inl (by norm_num))) d107 d108 (by norm_num) below
  have e3 : P (106162614986987 + 3^31*m) ↔ P (11795846109664 + 3^29*m) :=
    link hp 13606456393810 43 2 hsrc (Or.inr (Or.inr (by norm_num))) d109 d110 (by norm_num) below
  have e4 : P (11795846109664 + 3^29*m) ↔ P (106162614986939 + 3^31*m) :=
    link hp 13792092880978 24 14 hsrc (Or.inr (Or.inr (by norm_num))) d111 d112 (by norm_num) below
  have e5 : P (11795846109662 + 3^29*m) ↔ P (106162614986939 + 3^31*m) :=
    link hp 6213449802619 7 24 hsrc (Or.inr (Or.inl (by norm_num))) d113 d114 (by norm_num) below
  have e6 : P (1310649567740 + 3^27*m) ↔ P (11795846109662 + 3^29*m) :=
    link hp 15516104491099 21 16 hsrc (Or.inr (Or.inl (by norm_num))) d115 d116 (by norm_num) below
  have e7 : P (11795846109635 + 3^29*m) ↔ P (1310649567740 + 3^27*m) :=
    link hp 24519276232795 28 12 hsrc (Or.inr (Or.inl (by norm_num))) d117 d118 (by norm_num) below
  have e8 : P (35387538328909 + 3^30*m) ↔ P (11795846109635 + 3^29*m) :=
    link hp 21794912206930 31 10 hsrc (Or.inr (Or.inr (by norm_num))) d119 d120 (by norm_num) below
  have e9 : P (35387538328909 + 3^30*m) ↔ P (3931948703213 + 3^28*m) :=
    link hp 23274156736603 20 17 hsrc (Or.inr (Or.inl (by norm_num))) d121 d122 (by norm_num) below
  have e10 : P (35387538328889 + 3^30*m) ↔ P (3931948703213 + 3^28*m) :=
    link hp 27584185761883 25 14 hsrc (Or.inr (Or.inl (by norm_num))) d123 d124 (by norm_num) below
  have e11 : P (11795846109631 + 3^29*m) ↔ P (35387538328889 + 3^30*m) :=
    link hp 24519276232786 28 12 hsrc (Or.inr (Or.inr (by norm_num))) d125 d126 (by norm_num) below
  have e12 : P (11795846109631 + 3^29*m) ↔ P (11795846109632 + 3^29*m) :=
    link hp 26183426328667 17 19 hsrc (Or.inr (Or.inl (by norm_num))) d127 d128 (by norm_num) below
  have e13 : P (11795846109632 + 3^29*m) ↔ P (16180858861 + 3^23*m) :=
    link hp 25831007060059 36 7 hsrc (Or.inr (Or.inl (by norm_num))) d129 d130 (by norm_num) below
  have L10 := lab_even hp 21 (11 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(11 + 64*m)) ↔ P (48542576584 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(11 + 64*m) = 115063885234 + 2^6*3^21*m by ring]
    exact arm hp d105.1 d105.2 (by norm_num)
  have L20 := lab_even hp 22 (11 + 64*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(11 + 64*m)) ↔ P (16180858861 + 3^23*m) := by
    rw [L20, show 1 + 3^22*(11 + 64*m) = 345191655700 + 2^6*3^22*m by ring]
    exact arm hp d131.1 d131.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.symm.trans
    (e9.trans
    (e10.symm.trans
    (e11.symm.trans
    (e12.trans
    (e13))))))))))))).trans L2.symm)

/-- The class `n = 43 mod 64` of height 43: 3 parents link the two labels. -/
theorem cls13 (i m : ℕ) (h : 272 + 432*i = 2^43*(43 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(43 + 64*m)) ↔ P (1 + 2^44*(43 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^43*43 + 2^49*m := by rw [h]; ring
  have e1 : P (1244997939389444 + 3^32*m) ↔ P (569272034474 + 3^25*m) :=
    link hp 25243938717787 34 7 hsrc (Or.inr (Or.inl (by norm_num))) d132 d133 (by norm_num) below
  have e2 : P (1707816103415 + 3^26*m) ↔ P (1244997939389444 + 3^32*m) :=
    link hp 63898719879403 29 11 hsrc (Or.inr (Or.inl (by norm_num))) d134 d135 (by norm_num) below
  have e3 : P (189757344824 + 3^24*m) ↔ P (1707816103415 + 3^26*m) :=
    link hp 100975754871163 36 7 hsrc (Or.inr (Or.inl (by norm_num))) d136 d137 (by norm_num) below
  have L10 := lab_even hp 21 (43 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(43 + 64*m)) ↔ P (569272034474 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(43 + 64*m) = 449795187730 + 2^6*3^21*m by ring]
    exact arm hp d138.1 d138.2 (by norm_num)
  have L20 := lab_even hp 22 (43 + 64*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(43 + 64*m)) ↔ P (189757344824 + 3^24*m) := by
    rw [L20, show 1 + 3^22*(43 + 64*m) = 1349385563188 + 2^6*3^22*m by ring]
    exact arm hp d139.1 d139.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 73 mod 128` of height 43: 3 parents link the two labels. -/
theorem cls14 (i m : ℕ) (h : 272 + 432*i = 2^43*(73 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(73 + 128*m)) ↔ P (1 + 2^44*(73 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^43*73 + 2^50*m := by rw [h]; ring
  have e1 : P (53691031675 + 3^23*m) ↔ P (352266858818945 + 3^31*m) :=
    link hp 180594784862587 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d140 d141 (by norm_num) below
  have e2 : P (352266858818945 + 3^31*m) ↔ P (13046920696997 + 3^28*m) :=
    link hp 114282637295851 38 6 hsrc (Or.inr (Or.inl (by norm_num))) d142 d143 (by norm_num) below
  have e3 : P (13046920696997 + 3^28*m) ↔ P (483219285074 + 3^25*m) :=
    link hp 45764671832155 24 14 hsrc (Or.inr (Or.inl (by norm_num))) d144 d145 (by norm_num) below
  have L10 := lab_even hp 21 (73 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(73 + 128*m)) ↔ P (53691031675 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(73 + 128*m) = 763605783820 + 2^7*3^21*m by ring]
    exact arm hp d146.1 d146.2 (by norm_num)
  have L20 := lab_even hp 22 (73 + 128*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(73 + 128*m)) ↔ P (483219285074 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(73 + 128*m) = 2290817351458 + 2^7*3^22*m by ring]
    exact arm hp d147.1 d147.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 5 mod 128` of height 43: 6 parents link the two labels. -/
theorem cls15 (i m : ℕ) (h : 272 + 432*i = 2^43*(5 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(5 + 128*m)) ↔ P (1 + 2^44*(5 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^43*5 + 2^50*m := by rw [h]; ring
  have e1 : P (893624705272 + 3^28*m) ↔ P (408607547 + 3^21*m) :=
    link hp 122305904596 32 6 hsrc (Or.inl (by norm_num)) d148 d149 (by norm_num) below
  have e2 : P (893624705272 + 3^28*m) ↔ P (99291633920 + 3^26*m) :=
    link hp 2786281390036 27 12 hsrc (Or.inl (by norm_num)) d150 d151 (by norm_num) below
  have e3 : P (99291633920 + 3^26*m) ↔ P (24127867042553 + 3^31*m) :=
    link hp 4236443047252 7 25 hsrc (Or.inl (by norm_num)) d152 d153 (by norm_num) below
  have e4 : P (8042622347522 + 3^30*m) ↔ P (24127867042553 + 3^31*m) :=
    link hp 9403699691602 24 15 hsrc (Or.inr (Or.inr (by norm_num))) d154 d155 (by norm_num) below
  have e5 : P (24127867042570 + 3^31*m) ↔ P (8042622347522 + 3^30*m) :=
    link hp 9277129359442 43 3 hsrc (Or.inr (Or.inr (by norm_num))) d156 d157 (by norm_num) below
  have e6 : P (24127867042570 + 3^31*m) ↔ P (893624705288 + 3^28*m) :=
    link hp 9906778275931 32 10 hsrc (Or.inr (Or.inl (by norm_num))) d158 d159 (by norm_num) below
  have L10 := lab_even hp 21 (5 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(5 + 128*m)) ↔ P (408607547 + 3^21*m) := by
    rw [L10, show 1 + 3^21*(5 + 128*m) = 52301766016 + 2^7*3^21*m by ring]
    exact arm hp d160.1 d160.2 (by norm_num)
  have L20 := lab_even hp 22 (5 + 128*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(5 + 128*m)) ↔ P (893624705288 + 3^28*m) := by
    rw [L20, show 1 + 3^22*(5 + 128*m) = 156905298046 + 2^7*3^22*m by ring]
    exact arm hp d161.1 d161.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 37 mod 128` of height 43: 1 parents link the two labels. -/
theorem cls16 (i m : ℕ) (h : 272 + 432*i = 2^43*(37 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(37 + 128*m)) ↔ P (1 + 2^44*(37 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^43*37 + 2^50*m := by rw [h]; ring
  have e1 : P (734758091003 + 3^26*m) ↔ P (27213262631 + 3^23*m) :=
    link hp 32582292994603 34 8 hsrc (Or.inr (Or.inl (by norm_num))) d162 d163 (by norm_num) below
  have L10 := lab_even hp 21 (37 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(37 + 128*m)) ↔ P (27213262631 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(37 + 128*m) = 387033068512 + 2^7*3^21*m by ring]
    exact arm hp d164.1 d164.2 (by norm_num)
  have L20 := lab_even hp 22 (37 + 128*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(37 + 128*m)) ↔ P (734758091003 + 3^26*m) := by
    rw [L20, show 1 + 3^22*(37 + 128*m) = 1161099205534 + 2^7*3^22*m by ring]
    exact arm hp d165.1 d165.2 (by norm_num)
  exact L1.trans ((e1.symm).trans L2.symm)

/-- The class `n = 85 mod 128` of height 43: 2 parents link the two labels. -/
theorem cls17 (i m : ℕ) (h : 272 + 432*i = 2^43*(85 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(85 + 128*m)) ↔ P (1 + 2^44*(85 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^43*85 + 2^50*m := by rw [h]; ring
  have e1 : P (187550864072 + 3^24*m) ↔ P (62516954690 + 3^23*m) :=
    link hp 189467134523947 29 12 hsrc (Or.inr (Or.inl (by norm_num))) d166 d167 (by norm_num) below
  have e2 : P (62516954690 + 3^23*m) ↔ P (5063873329880 + 3^27*m) :=
    link hp 213150526341364 26 14 hsrc (Or.inl (by norm_num)) d168 d169 (by norm_num) below
  have L10 := lab_even hp 21 (85 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(85 + 128*m)) ↔ P (187550864072 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(85 + 128*m) = 889130022256 + 2^7*3^21*m by ring]
    exact arm hp d170.1 d170.2 (by norm_num)
  have L20 := lab_even hp 22 (85 + 128*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(85 + 128*m)) ↔ P (5063873329880 + 3^27*m) := by
    rw [L20, show 1 + 3^22*(85 + 128*m) = 2667390066766 + 2^7*3^22*m by ring]
    exact arm hp d171.1 d171.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 9 mod 256` of height 43: 1 parents link the two labels. -/
theorem cls18 (i m : ℕ) (h : 272 + 432*i = 2^43*(9 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(9 + 256*m)) ↔ P (1 + 2^44*(9 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^43*9 + 2^51*m := by rw [h]; ring
  have e1 : P (29787490178 + 3^25*m) ↔ P (9929163392 + 3^24*m) :=
    link hp 17832200895019 33 10 hsrc (Or.inr (Or.inl (by norm_num))) d172 d173 (by norm_num) below
  have L10 := lab_even hp 21 (9 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(9 + 256*m)) ↔ P (29787490178 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(9 + 256*m) = 94143178828 + 2^8*3^21*m by ring]
    exact arm hp d174.1 d174.2 (by norm_num)
  have L20 := lab_even hp 22 (9 + 256*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(9 + 256*m)) ↔ P (9929163392 + 3^24*m) := by
    rw [L20, show 1 + 3^22*(9 + 256*m) = 282429536482 + 2^8*3^22*m by ring]
    exact arm hp d175.1 d175.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 137 mod 256` of height 43: 2 parents link the two labels. -/
theorem cls19 (i m : ℕ) (h : 272 + 432*i = 2^43*(137 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(137 + 256*m)) ↔ P (1 + 2^44*(137 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^43*137 + 2^51*m := by rw [h]; ring
  have e1 : P (151143931633 + 3^24*m) ↔ P (5597923394 + 3^21*m) :=
    link hp 10591389350443 41 2 hsrc (Or.inr (Or.inl (by norm_num))) d176 d177 (by norm_num) below
  have e2 : P (5597923394 + 3^21*m) ↔ P (453431794898 + 3^25*m) :=
    link hp 321713451565588 38 7 hsrc (Or.inl (by norm_num)) d178 d179 (by norm_num) below
  have L10 := lab_even hp 21 (137 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(137 + 256*m)) ↔ P (151143931633 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(137 + 256*m) = 1433068388812 + 2^8*3^21*m by ring]
    exact arm hp d180.1 d180.2 (by norm_num)
  have L20 := lab_even hp 22 (137 + 256*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(137 + 256*m)) ↔ P (453431794898 + 3^25*m) := by
    rw [L20, show 1 + 3^22*(137 + 256*m) = 4299205166434 + 2^8*3^22*m by ring]
    exact arm hp d181.1 d181.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 69 mod 256` of height 43: 1 parents link the two labels. -/
theorem cls20 (i m : ℕ) (h : 272 + 432*i = 2^43*(69 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(69 + 256*m)) ↔ P (1 + 2^44*(69 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^43*69 + 2^51*m := by rw [h]; ring
  have e1 : P (2055336822128 + 3^27*m) ↔ P (8458176223 + 3^22*m) :=
    link hp 60761573423659 35 8 hsrc (Or.inr (Or.inl (by norm_num))) d182 d183 (by norm_num) below
  have L10 := lab_even hp 21 (69 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(69 + 256*m)) ↔ P (8458176223 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(69 + 256*m) = 721764371008 + 2^8*3^21*m by ring]
    exact arm hp d184.1 d184.2 (by norm_num)
  have L20 := lab_even hp 22 (69 + 256*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(69 + 256*m)) ↔ P (2055336822128 + 3^27*m) := by
    rw [L20, show 1 + 3^22*(69 + 256*m) = 2165293113022 + 2^8*3^22*m by ring]
    exact arm hp d185.1 d185.2 (by norm_num)
  exact L1.trans ((e1.symm).trans L2.symm)

/-- The class `n = 149 mod 256` of height 43: 4 parents link the two labels. -/
theorem cls21 (i m : ℕ) (h : 272 + 432*i = 2^43*(149 + 256*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(149 + 256*m)) ↔ P (1 + 2^44*(149 + 256*m)) := by
  have hsrc : 272 + 432*i = 2^43*149 + 2^51*m := by rw [h]; ring
  have e1 : P (54794272052 + 3^23*m) ↔ P (39945024325766 + 3^29*m) :=
    link hp 138229227454843 43 3 hsrc (Or.inr (Or.inl (by norm_num))) d186 d187 (by norm_num) below
  have e2 : P (493148448467 + 3^25*m) ↔ P (39945024325766 + 3^29*m) :=
    link hp 398999712576340 16 21 hsrc (Or.inl (by norm_num)) d188 d189 (by norm_num) below
  have e3 : P (493148448467 + 3^25*m) ↔ P (39945024325682 + 3^29*m) :=
    link hp 373640334409972 27 14 hsrc (Or.inl (by norm_num)) d190 d191 (by norm_num) below
  have e4 : P (39945024325682 + 3^29*m) ↔ P (4438336036187 + 3^27*m) :=
    link hp 140115125403739 24 15 hsrc (Or.inr (Or.inl (by norm_num))) d192 d193 (by norm_num) below
  have L10 := lab_even hp 21 (149 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(149 + 256*m)) ↔ P (54794272052 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(149 + 256*m) = 1558592627248 + 2^8*3^21*m by ring]
    exact arm hp d194.1 d194.2 (by norm_num)
  have L20 := lab_even hp 22 (149 + 256*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(149 + 256*m)) ↔ P (4438336036187 + 3^27*m) := by
    rw [L20, show 1 + 3^22*(149 + 256*m) = 4675777881742 + 2^8*3^22*m by ring]
    exact arm hp d195.1 d195.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4)))).trans L2.symm)

/-- The class `n = 197 mod 512` of height 43: 3 parents link the two labels. -/
theorem cls22 (i m : ℕ) (h : 272 + 432*i = 2^43*(197 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(197 + 512*m)) ↔ P (1 + 2^44*(197 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^43*197 + 2^52*m := by rw [h]; ring
  have e1 : P (2934067782311 + 3^27*m) ↔ P (108669177125 + 3^24*m) :=
    link hp 173478695139883 36 8 hsrc (Or.inr (Or.inl (by norm_num))) d196 d197 (by norm_num) below
  have e2 : P (237659490367190 + 3^31*m) ↔ P (2934067782311 + 3^27*m) :=
    link hp 185252883923035 25 15 hsrc (Or.inr (Or.inl (by norm_num))) d198 d199 (by norm_num) below
  have e3 : P (237659490367190 + 3^31*m) ↔ P (26406610040798 + 3^29*m) :=
    link hp 487358529011947 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d200 d201 (by norm_num) below
  have L10 := lab_even hp 21 (197 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(197 + 512*m)) ↔ P (108669177125 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(197 + 512*m) = 2060689580992 + 2^9*3^21*m by ring]
    exact arm hp d202.1 d202.2 (by norm_num)
  have L20 := lab_even hp 22 (197 + 512*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(197 + 512*m)) ↔ P (26406610040798 + 3^29*m) := by
    rw [L20, show 1 + 3^22*(197 + 512*m) = 6182068742974 + 2^9*3^22*m by ring]
    exact arm hp d203.1 d203.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 453 mod 512` of height 43: 7 parents link the two labels. -/
theorem cls23 (i m : ℕ) (h : 272 + 432*i = 2^43*(453 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(453 + 512*m)) ↔ P (1 + 2^44*(453 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^43*453 + 2^52*m := by rw [h]; ring
  have e1 : P (83294648455 + 3^23*m) ↔ P (249883945364 + 3^24*m) :=
    link hp 118196426244475 39 5 hsrc (Or.inr (Or.inl (by norm_num))) d204 d205 (by norm_num) below
  have e2 : P (60721798723237 + 3^29*m) ↔ P (249883945364 + 3^24*m) :=
    link hp 560338613305435 46 2 hsrc (Or.inr (Or.inl (by norm_num))) d206 d207 (by norm_num) below
  have e3 : P (60721798723235 + 3^29*m) ↔ P (60721798723237 + 3^29*m) :=
    link hp 673165583843419 32 11 hsrc (Or.inr (Or.inl (by norm_num))) d208 d209 (by norm_num) below
  have e4 : P (182165396169698 + 3^30*m) ↔ P (60721798723235 + 3^29*m) :=
    link hp 958472091058267 23 17 hsrc (Or.inr (Or.inl (by norm_num))) d210 d211 (by norm_num) below
  have e5 : P (546496188509096 + 3^31*m) ↔ P (182165396169698 + 3^30*m) :=
    link hp 909799680184219 15 22 hsrc (Or.inr (Or.inl (by norm_num))) d212 d213 (by norm_num) below
  have e6 : P (4918465696581866 + 3^33*m) ↔ P (546496188509096 + 3^31*m) :=
    link hp 840507919958098 45 3 hsrc (Or.inr (Or.inr (by norm_num))) d214 d215 (by norm_num) below
  have e7 : P (4918465696581866 + 3^33*m) ↔ P (20240599574413 + 3^28*m) :=
    link hp 897554111791195 34 10 hsrc (Or.inr (Or.inl (by norm_num))) d216 d217 (by norm_num) below
  have L10 := lab_even hp 21 (453 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(453 + 512*m)) ↔ P (83294648455 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(453 + 512*m) = 4738540000960 + 2^9*3^21*m by ring]
    exact arm hp d218.1 d218.2 (by norm_num)
  have L20 := lab_even hp 22 (453 + 512*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(453 + 512*m)) ↔ P (20240599574413 + 3^28*m) := by
    rw [L20, show 1 + 3^22*(453 + 512*m) = 14215620002878 + 2^9*3^22*m by ring]
    exact arm hp d219.1 d219.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 101 mod 512` of height 43: 7 parents link the two labels. -/
theorem cls24 (i m : ℕ) (h : 272 + 432*i = 2^43*(101 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(101 + 512*m)) ↔ P (1 + 2^44*(101 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^43*101 + 2^52*m := by rw [h]; ring
  have e1 : P (501422751292 + 3^26*m) ↔ P (6190404337 + 3^22*m) :=
    link hp 46849503262987 43 3 hsrc (Or.inr (Or.inl (by norm_num))) d220 d221 (by norm_num) below
  have e2 : P (121845728563897 + 3^31*m) ↔ P (501422751292 + 3^26*m) :=
    link hp 160274306617435 21 18 hsrc (Or.inr (Or.inl (by norm_num))) d222 d223 (by norm_num) below
  have e3 : P (121845728563897 + 3^31*m) ↔ P (121845728563895 + 3^31*m) :=
    link hp 150087690879058 32 11 hsrc (Or.inr (Or.inr (by norm_num))) d224 d225 (by norm_num) below
  have e4 : P (121845728563895 + 3^31*m) ↔ P (13538414284879 + 3^29*m) :=
    link hp 168848652238939 29 13 hsrc (Or.inr (Or.inl (by norm_num))) d226 d227 (by norm_num) below
  have e5 : P (40615242854638 + 3^30*m) ↔ P (13538414284879 + 3^29*m) :=
    link hp 120205729963090 19 19 hsrc (Or.inr (Or.inr (by norm_num))) d228 d229 (by norm_num) below
  have e6 : P (1096611557075239 + 3^33*m) ↔ P (40615242854638 + 3^30*m) :=
    link hp 118587805139026 38 7 hsrc (Or.inr (Or.inr (by norm_num))) d230 d231 (by norm_num) below
  have e7 : P (1096611557075239 + 3^33*m) ↔ P (13538414284883 + 3^29*m) :=
    link hp 126636489179227 27 14 hsrc (Or.inr (Or.inl (by norm_num))) d232 d233 (by norm_num) below
  have L10 := lab_even hp 21 (101 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(101 + 512*m)) ↔ P (6190404337 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(101 + 512*m) = 1056495673504 + 2^9*3^21*m by ring]
    exact arm hp d234.1 d234.2 (by norm_num)
  have L20 := lab_even hp 22 (101 + 512*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(101 + 512*m)) ↔ P (13538414284883 + 3^29*m) := by
    rw [L20, show 1 + 3^22*(101 + 512*m) = 3169487020510 + 2^9*3^22*m by ring]
    exact arm hp d235.1 d235.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 229 mod 512` of height 43: 3 parents link the two labels. -/
theorem cls25 (i m : ℕ) (h : 272 + 432*i = 2^43*(229 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(229 + 512*m)) ↔ P (1 + 2^44*(229 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^43*229 + 2^52*m := by rw [h]; ring
  have e1 : P (1136889208379 + 3^26*m) ↔ P (42107007718 + 3^23*m) :=
    link hp 21268614611035 28 11 hsrc (Or.inr (Or.inl (by norm_num))) d236 d237 (by norm_num) below
  have e2 : P (1136889208379 + 3^26*m) ↔ P (828792232904783 + 3^32*m) :=
    link hp 604973926711540 36 9 hsrc (Or.inl (by norm_num)) d238 d239 (by norm_num) below
  have e3 : P (10232002875368 + 3^28*m) ↔ P (828792232904783 + 3^32*m) :=
    link hp 201657975570514 36 8 hsrc (Or.inr (Or.inr (by norm_num))) d240 d241 (by norm_num) below
  have L10 := lab_even hp 21 (229 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(229 + 512*m)) ↔ P (42107007718 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(229 + 512*m) = 2395420883488 + 2^9*3^21*m by ring]
    exact arm hp d242.1 d242.2 (by norm_num)
  have L20 := lab_even hp 22 (229 + 512*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(229 + 512*m)) ↔ P (10232002875368 + 3^28*m) := by
    rw [L20, show 1 + 3^22*(229 + 512*m) = 7186262650462 + 2^9*3^22*m by ring]
    exact arm hp d243.1 d243.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 21 mod 512` of height 43: 2 parents link the two labels. -/
theorem cls26 (i m : ℕ) (h : 272 + 432*i = 2^43*(21 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(21 + 512*m)) ↔ P (1 + 2^44*(21 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^43*21 + 2^52*m := by rw [h]; ring
  have e1 : P (11584023959 + 3^24*m) ↔ P (11584023958 + 3^24*m) :=
    link hp 49313740752244 39 7 hsrc (Or.inl (by norm_num)) d244 d245 (by norm_num) below
  have e2 : P (11584023959 + 3^24*m) ↔ P (312768646847 + 3^27*m) :=
    link hp 43834436223220 42 5 hsrc (Or.inl (by norm_num)) d246 d247 (by norm_num) below
  have L10 := lab_even hp 21 (21 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(21 + 512*m)) ↔ P (11584023958 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(21 + 512*m) = 219667417264 + 2^9*3^21*m by ring]
    exact arm hp d248.1 d248.2 (by norm_num)
  have L20 := lab_even hp 22 (21 + 512*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(21 + 512*m)) ↔ P (312768646847 + 3^27*m) := by
    rw [L20, show 1 + 3^22*(21 + 512*m) = 659002251790 + 2^9*3^22*m by ring]
    exact arm hp d249.1 d249.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 277 mod 512` of height 43: 5 parents link the two labels. -/
theorem cls27 (i m : ℕ) (h : 272 + 432*i = 2^43*(277 + 512*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(277 + 512*m)) ↔ P (1 + 2^44*(277 + 512*m)) := by
  have hsrc : 272 + 432*i = 2^43*277 + 2^52*m := by rw [h]; ring
  have e1 : P (458396376599 + 3^25*m) ↔ P (458396376596 + 3^25*m) :=
    link hp 650471723238772 39 7 hsrc (Or.inl (by norm_num)) d250 d251 (by norm_num) below
  have e2 : P (458396376599 + 3^25*m) ↔ P (111390319512182 + 3^30*m) :=
    link hp 770929449763060 44 4 hsrc (Or.inl (by norm_num)) d252 d253 (by norm_num) below
  have e3 : P (111390319512182 + 3^30*m) ↔ P (334170958536539 + 3^31*m) :=
    link hp 260482481455186 25 15 hsrc (Or.inr (Or.inr (by norm_num))) d254 d255 (by norm_num) below
  have e4 : P (334170958536539 + 3^31*m) ↔ P (37130106504059 + 3^29*m) :=
    link hp 278161712374258 14 22 hsrc (Or.inr (Or.inr (by norm_num))) d256 d257 (by norm_num) below
  have e5 : P (37130106504059 + 3^29*m) ↔ P (1375189129780 + 3^26*m) :=
    link hp 329673140591707 19 19 hsrc (Or.inr (Or.inl (by norm_num))) d258 d259 (by norm_num) below
  have L10 := lab_even hp 21 (277 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(277 + 512*m)) ↔ P (458396376596 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(277 + 512*m) = 2897517837232 + 2^9*3^21*m by ring]
    exact arm hp d260.1 d260.2 (by norm_num)
  have L20 := lab_even hp 22 (277 + 512*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(277 + 512*m)) ↔ P (1375189129780 + 3^26*m) := by
    rw [L20, show 1 + 3^22*(277 + 512*m) = 8692553511694 + 2^9*3^22*m by ring]
    exact arm hp d261.1 d261.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 357 mod 1024` of height 43: 11 parents link the two labels. -/
theorem cls28 (i m : ℕ) (h : 272 + 432*i = 2^43*(357 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(357 + 1024*m)) ↔ P (1 + 2^44*(357 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^43*357 + 2^53*m := by rw [h]; ring
  have e1 : P (2658533498185 + 3^27*m) ↔ P (98464203638 + 3^24*m) :=
    link hp 165596759062795 44 3 hsrc (Or.inr (Or.inl (by norm_num))) d262 d263 (by norm_num) below
  have e2 : P (2658533498185 + 3^27*m) ↔ P (23926801483658 + 3^29*m) :=
    link hp 268872918729940 13 23 hsrc (Or.inl (by norm_num)) d264 d265 (by norm_num) below
  have e3 : P (23926801483658 + 3^29*m) ↔ P (215341213352924 + 3^31*m) :=
    link hp 838333592764498 40 7 hsrc (Or.inr (Or.inr (by norm_num))) d266 d267 (by norm_num) below
  have e4 : P (215341213352924 + 3^31*m) ↔ P (215341213352921 + 3^31*m) :=
    link hp 849771199936594 21 19 hsrc (Or.inr (Or.inr (by norm_num))) d268 d269 (by norm_num) below
  have e5 : P (215341213352921 + 3^31*m) ↔ P (646023640058759 + 3^32*m) :=
    link hp 302482033571179 10 25 hsrc (Or.inr (Or.inl (by norm_num))) d270 d271 (by norm_num) below
  have e6 : P (5814212760528853 + 3^34*m) ↔ P (646023640058759 + 3^32*m) :=
    link hp 895232210632786 29 14 hsrc (Or.inr (Or.inr (by norm_num))) d272 d273 (by norm_num) below
  have e7 : P (17442638281586591 + 3^35*m) ↔ P (5814212760528853 + 3^34*m) :=
    link hp 883182715011154 48 2 hsrc (Or.inr (Or.inr (by norm_num))) d274 d275 (by norm_num) below
  have e8 : P (17442638281586591 + 3^35*m) ↔ P (71780404450978 + 3^30*m) :=
    link hp 943125291860059 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d276 d277 (by norm_num) below
  have e9 : P (7975600494553 + 3^28*m) ↔ P (71780404450978 + 3^30*m) :=
    link hp 671424157974619 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d278 d279 (by norm_num) below
  have e10 : P (71780404450976 + 3^30*m) ↔ P (7975600494553 + 3^28*m) :=
    link hp 755352177721435 24 17 hsrc (Or.inr (Or.inl (by norm_num))) d280 d281 (by norm_num) below
  have e11 : P (71780404450976 + 3^30*m) ↔ P (7975600494554 + 3^28*m) :=
    link hp 707343968895067 35 10 hsrc (Or.inr (Or.inl (by norm_num))) d282 d283 (by norm_num) below
  have L10 := lab_even hp 21 (357 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(357 + 1024*m)) ↔ P (98464203638 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(357 + 1024*m) = 3734346093472 + 2^10*3^21*m by ring]
    exact arm hp d284.1 d284.2 (by norm_num)
  have L20 := lab_even hp 22 (357 + 1024*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(357 + 1024*m)) ↔ P (7975600494554 + 3^28*m) := by
    rw [L20, show 1 + 3^22*(357 + 1024*m) = 11203038280414 + 2^10*3^22*m by ring]
    exact arm hp d285.1 d285.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.trans
    (e9.symm.trans
    (e10.symm.trans
    (e11))))))))))).trans L2.symm)

/-- The class `n = 869 mod 1024` of height 43: 3 parents link the two labels. -/
theorem cls29 (i m : ℕ) (h : 272 + 432*i = 2^43*(869 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(869 + 1024*m)) ↔ P (1 + 2^44*(869 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^43*869 + 2^53*m := by rw [h]; ring
  have e1 : P (719036915638 + 3^25*m) ↔ P (79892990626 + 3^23*m) :=
    link hp 121063926399508 28 12 hsrc (Or.inl (by norm_num)) d286 d287 (by norm_num) below
  have e2 : P (719036915638 + 3^25*m) ↔ P (524177911494938 + 3^31*m) :=
    link hp 2149820110209268 48 2 hsrc (Or.inl (by norm_num)) d288 d289 (by norm_num) below
  have e3 : P (524177911494938 + 3^31*m) ↔ P (58241990166104 + 3^29*m) :=
    link hp 775684004984155 18 20 hsrc (Or.inr (Or.inl (by norm_num))) d290 d291 (by norm_num) below
  have L10 := lab_even hp 21 (869 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(869 + 1024*m)) ↔ P (79892990626 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(869 + 1024*m) = 9090046933408 + 2^10*3^21*m by ring]
    exact arm hp d292.1 d292.2 (by norm_num)
  have L20 := lab_even hp 22 (869 + 1024*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(869 + 1024*m)) ↔ P (58241990166104 + 3^29*m) := by
    rw [L20, show 1 + 3^22*(869 + 1024*m) = 27270140800222 + 2^10*3^22*m by ring]
    exact arm hp d293.1 d293.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 485 mod 1024` of height 43: 5 parents link the two labels. -/
theorem cls30 (i m : ℕ) (h : 272 + 432*i = 2^43*(485 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(485 + 1024*m)) ↔ P (1 + 2^44*(485 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^43*485 + 2^53*m := by rw [h]; ring
  have e1 : P (1203911061272 + 3^26*m) ↔ P (401303687093 + 3^25*m) :=
    link hp 228039717519883 25 15 hsrc (Or.inr (Or.inl (by norm_num))) d294 d295 (by norm_num) below
  have e2 : P (32505598654271 + 3^29*m) ↔ P (1203911061272 + 3^26*m) :=
    link hp 599921031905371 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d296 d297 (by norm_num) below
  have e3 : P (292550387888438 + 3^31*m) ↔ P (32505598654271 + 3^29*m) :=
    link hp 577225534970962 20 19 hsrc (Or.inr (Or.inr (by norm_num))) d298 d299 (by norm_num) below
  have e4 : P (2632953490995941 + 3^33*m) ↔ P (292550387888438 + 3^31*m) :=
    link hp 569456292003922 39 7 hsrc (Or.inr (Or.inr (by norm_num))) d300 d301 (by norm_num) below
  have e5 : P (2632953490995941 + 3^33*m) ↔ P (3611733183808 + 3^27*m) :=
    link hp 608105913385051 28 14 hsrc (Or.inr (Or.inl (by norm_num))) d302 d303 (by norm_num) below
  have L10 := lab_even hp 21 (485 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(485 + 1024*m)) ↔ P (401303687093 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(485 + 1024*m) = 5073271303456 + 2^10*3^21*m by ring]
    exact arm hp d304.1 d304.2 (by norm_num)
  have L20 := lab_even hp 22 (485 + 1024*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(485 + 1024*m)) ↔ P (3611733183808 + 3^27*m) := by
    rw [L20, show 1 + 3^22*(485 + 1024*m) = 15219813910366 + 2^10*3^22*m by ring]
    exact arm hp d305.1 d305.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 997 mod 1024` of height 43: 2 parents link the two labels. -/
theorem cls31 (i m : ℕ) (h : 272 + 432*i = 2^43*(997 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^42*(997 + 1024*m)) ↔ P (1 + 2^44*(997 + 1024*m)) := by
  have hsrc : 272 + 432*i = 2^43*997 + 2^53*m := by rw [h]; ring
  have e1 : P (2474843975434 + 3^26*m) ↔ P (274982663938 + 3^24*m) :=
    link hp 877960705866283 37 8 hsrc (Or.inr (Or.inl (by norm_num))) d306 d307 (by norm_num) below
  have e2 : P (22273595778905 + 3^28*m) ↔ P (2474843975434 + 3^26*m) :=
    link hp 833376763773019 29 13 hsrc (Or.inr (Or.inl (by norm_num))) d308 d309 (by norm_num) below
  have L10 := lab_even hp 21 (997 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(997 + 1024*m)) ↔ P (274982663938 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(997 + 1024*m) = 10428972143392 + 2^10*3^21*m by ring]
    exact arm hp d310.1 d310.2 (by norm_num)
  have L20 := lab_even hp 22 (997 + 1024*m)
  rw [show 2*22 = 44 by norm_num] at L20
  have L2 : P (1 + 2^44*(997 + 1024*m)) ↔ P (22273595778905 + 3^28*m) := by
    rw [L20, show 1 + 3^22*(997 + 1024*m) = 31286916430174 + 2^10*3^22*m by ring]
    exact arm hp d311.1 d311.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm)).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 43, every physical cofactor.** -/
theorem q303_a43 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^43*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 43 n (by norm_num) h, show 43-1 = 42 by norm_num,
    show 43+1 = 44 by norm_num]
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by clear h below hp; omega) with h1 | h1
  · rcases (show n % 8 = 1 ∨ n % 8 = 5 by clear h below hp; omega) with h2 | h2
    · rcases (show n % 16 = 1 ∨ n % 16 = 9 by clear h below hp; omega) with h3 | h3
      · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 16*m := ⟨n/16, by clear h below hp; omega⟩
        exact cls2 hp i m h below
      · rcases (show n % 32 = 9 ∨ n % 32 = 25 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 9 ∨ n % 64 = 41 by clear h below hp; omega) with h5 | h5
          · rcases (show n % 128 = 9 ∨ n % 128 = 73 by clear h below hp; omega) with h6 | h6
            · rcases (show n % 256 = 9 ∨ n % 256 = 137 by clear h below hp; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls18 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 137 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls19 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 73 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls14 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 41 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls8 hp i m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 25 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls3 hp i m h below
    · rcases (show n % 16 = 5 ∨ n % 16 = 13 by clear h below hp; omega) with h3 | h3
      · rcases (show n % 32 = 5 ∨ n % 32 = 21 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 5 ∨ n % 64 = 37 by clear h below hp; omega) with h5 | h5
          · rcases (show n % 128 = 5 ∨ n % 128 = 69 by clear h below hp; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls15 hp i m h below
            · rcases (show n % 256 = 69 ∨ n % 256 = 197 by clear h below hp; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 69 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls20 hp i m h below
              · rcases (show n % 512 = 197 ∨ n % 512 = 453 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 197 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls22 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 453 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls23 hp i m h below
          · rcases (show n % 128 = 37 ∨ n % 128 = 101 by clear h below hp; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 37 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls16 hp i m h below
            · rcases (show n % 256 = 101 ∨ n % 256 = 229 by clear h below hp; omega) with h7 | h7
              · rcases (show n % 512 = 101 ∨ n % 512 = 357 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 101 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls24 hp i m h below
                · rcases (show n % 1024 = 357 ∨ n % 1024 = 869 by clear h below hp; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 357 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls28 hp i m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 869 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls29 hp i m h below
              · rcases (show n % 512 = 229 ∨ n % 512 = 485 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 229 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls25 hp i m h below
                · rcases (show n % 1024 = 485 ∨ n % 1024 = 997 by clear h below hp; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 485 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls30 hp i m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 997 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls31 hp i m h below
        · rcases (show n % 64 = 21 ∨ n % 64 = 53 by clear h below hp; omega) with h5 | h5
          · rcases (show n % 128 = 21 ∨ n % 128 = 85 by clear h below hp; omega) with h6 | h6
            · rcases (show n % 256 = 21 ∨ n % 256 = 149 by clear h below hp; omega) with h7 | h7
              · rcases (show n % 512 = 21 ∨ n % 512 = 277 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 21 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls26 hp i m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 277 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls27 hp i m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 149 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls21 hp i m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 85 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls17 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 53 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls9 hp i m h below
      · rcases (show n % 32 = 13 ∨ n % 32 = 29 by clear h below hp; omega) with h4 | h4
        · obtain ⟨m, rfl⟩ : ∃ m, n = 13 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls4 hp i m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 29 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls5 hp i m h below
  · rcases (show n % 8 = 3 ∨ n % 8 = 7 by clear h below hp; omega) with h2 | h2
    · rcases (show n % 16 = 3 ∨ n % 16 = 11 by clear h below hp; omega) with h3 | h3
      · rcases (show n % 32 = 3 ∨ n % 32 = 19 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 3 ∨ n % 64 = 35 by clear h below hp; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls10 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 35 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls11 hp i m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls6 hp i m h below
      · rcases (show n % 32 = 11 ∨ n % 32 = 27 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 11 ∨ n % 64 = 43 by clear h below hp; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls12 hp i m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 43 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls13 hp i m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 27 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls7 hp i m h below
    · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 8*m := ⟨n/8, by clear h below hp; omega⟩
      exact cls1 hp i m h below

end CollatzConjecture.ThreeSplit303A43
