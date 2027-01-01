import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 42, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `42` as
`X_42(n) ↔ X_46(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 36 dyadic classes `n = r mod 2^t` below, which partition them
exactly (the top theorem proves the partition in Lean from `n % 2 = 1`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^42 r`
(or `9c ≤ 1 + 2^46 r`) and the slope, both numerals here. One parent is one application of
`link`, which folds the purchase and both arms into a single lemma. Certificates and the exact
replay are wmid's class files; this file was re-verified in exact integers before Lean (every
arm normal form, the label join by direct `T` iteration, every price and rank, for 84 cofactors
per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A42
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-! ## The forced words, checked by `decide`: `317` runs on the class centres -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d1 : Rn 25 3715041851947 6537720752 10 := by decide
theorem d2 : Rn 25 33435376667522 19613162249 9 := by decide
theorem d3 : Rn 38 4638564677899 58839486767 20 := by decide
theorem d4 : Rn 38 41747082101090 19613162249 17 := by decide
theorem d5 : Rn 3 52301766016 6537720752 0 := by decide
theorem d6 : Rn 3 470715894136 58839486767 0 := by decide
theorem d7 : Rn 33 38746510590619 5242598271020 19 := by decide
theorem d8 : Rn 33 348718595315570 64723435445 13 := by decide
theorem d9 : Rn 30 14529941471476 2397164276 11 := by decide
theorem d10 : Rn 30 130769473243283 5242598271020 16 := by decide
theorem d11 : Rn 35 1913407928587 2397164276 16 := by decide
theorem d12 : Rn 35 17220671357282 7191492821 15 := by decide
theorem d13 : Rn 26 33634123732 194170306331 18 := by decide
theorem d14 : Rn 26 302707113587 7191492821 13 := by decide
theorem d15 : Rn 4 115063885234 64723435445 2 := by decide
theorem d16 : Rn 4 1035574967098 194170306331 1 := by decide
theorem d17 : Rn 36 79841294550802 50013563753 16 := by decide
theorem d18 : Rn 36 718571650957217 16671187918 13 := by decide
theorem d19 : Rn 38 106455059398900 16671187918 16 := by decide
theorem d20 : Rn 38 958095534590099 1350366221303 18 := by decide
theorem d21 : Rn 5 177826004452 50013563753 2 := by decide
theorem d22 : Rn 5 1600434040060 1350366221303 3 := by decide
theorem d23 : Rn 30 53496602689780 26477769046 12 := by decide
theorem d24 : Rn 30 481469424208019 19302293633966 16 := by decide
theorem d25 : Rn 30 17832200896594 57906880901903 20 := by decide
theorem d26 : Rn 30 160489808069345 19302293633966 17 := by decide
theorem d27 : Rn 19 19042491875419 57906880901903 13 := by decide
theorem d28 : Rn 19 171382426878770 238299921407 6 := by decide
theorem d29 : Rn 5 94143178828 26477769046 2 := by decide
theorem d30 : Rn 5 847288609444 238299921407 2 := by decide
theorem d31 : Rn 40 41747082117499 397166535683 21 := by decide
theorem d32 : Rn 40 375723739057490 10723496463362 22 := by decide
theorem d33 : Rn 35 105672301609906 1634430188 12 := by decide
theorem d34 : Rn 35 951050714489153 10723496463362 18 := by decide
theorem d35 : Rn 38 3478923508267 397166535677 22 := by decide
theorem d36 : Rn 38 31310311574402 1634430188 15 := by decide
theorem d37 : Rn 5 156905298046 397166535683 4 := by decide
theorem d38 : Rn 5 1412147682406 397166535677 2 := by decide
theorem d39 : Rn 42 115036404056155 66485678072285 26 := by decide
theorem d40 : Rn 42 1035327636505394 273603613468 19 := by decide
theorem d41 : Rn 8 23347508349115 22161892690763 5 := by decide
theorem d42 : Rn 8 210127575142034 66485678072285 4 := by decide
theorem d43 : Rn 15 110684484025435 22161892690762 8 := by decide
theorem d44 : Rn 15 996160356228914 22161892690763 6 := by decide
theorem d45 : Rn 26 103649667711058 22161892690762 15 := by decide
theorem d46 : Rn 26 932847009399521 199457034216851 15 := by decide
theorem d47 : Rn 23 116605876174939 199457034216851 15 := by decide
theorem d48 : Rn 23 1049452885574450 2462432521196 9 := by decide
theorem d49 : Rn 5 324270949294 273603613468 3 := by decide
theorem d50 : Rn 5 2918438543638 2462432521196 3 := by decide
theorem d51 : Rn 44 2473901163028 54481007 18 := by decide
theorem d52 : Rn 44 22265110467251 1470987170 19 := by decide
theorem d53 : Rn 26 185752091179 54481007 9 := by decide
theorem d54 : Rn 26 1671768820610 490329053 9 := by decide
theorem d55 : Rn 36 28991029042 13238884523 22 := by decide
theorem d56 : Rn 36 260919261377 490329053 17 := by decide
theorem d57 : Rn 6 10460353204 1470987170 2 := by decide
theorem d58 : Rn 6 94143178828 13238884523 2 := by decide
theorem d59 : Rn 31 196154209861876 16180858861 11 := by decide
theorem d60 : Rn 31 1765387888756883 11795846109605 15 := by decide
theorem d61 : Rn 31 65384736620626 955463534878004 22 := by decide
theorem d62 : Rn 31 588462629585633 11795846109605 16 := by decide
theorem d63 : Rn 20 69822470209627 955463534878004 15 := by decide
theorem d64 : Rn 20 628402231886642 1310649567734 7 := by decide
theorem d65 : Rn 6 345191655700 16180858861 1 := by decide
theorem d66 : Rn 6 3106724901292 1310649567734 3 := by decide
theorem d67 : Rn 39 17394617549044 1362025157 16 := by decide
theorem d68 : Rn 39 156551557941395 330972113069 19 := by decide
theorem d69 : Rn 41 7730941134610 1362025157 18 := by decide
theorem d70 : Rn 41 69578470211489 454008386 15 := by decide
theorem d71 : Rn 31 5503765707019 454008386 11 := by decide
theorem d72 : Rn 31 49533891363170 992916338876 16 := by decide
theorem d73 : Rn 39 1932735282580 2978749017575 25 := by decide
theorem d74 : Rn 39 17394617543219 992916338876 22 := by decide
theorem d75 : Rn 26 125382662553682 26808741158176 15 := by decide
theorem d76 : Rn 26 1128443962983137 2978749017575 11 := by decide
theorem d77 : Rn 45 123695058124882 723836011270763 30 := by decide
theorem d78 : Rn 45 1113255523123937 26808741158176 25 := by decide
theorem d79 : Rn 34 132090377011291 723836011270763 23 := by decide
theorem d80 : Rn 34 1188813393101618 110324037688 13 := by decide
theorem d81 : Rn 6 261508830076 330972113069 4 := by decide
theorem d82 : Rn 6 2353579470676 110324037688 1 := by decide
theorem d83 : Rn 37 89234388025435 20374643280221 22 := by decide
theorem d84 : Rn 37 803109492228914 251538805930 16 := by decide
theorem d85 : Rn 21 241204897087723 20374643280221 11 := by decide
theorem d86 : Rn 21 2170844073789506 61123929840659 10 := by decide
theorem d87 : Rn 26 95290823540827 61123929840659 16 := by decide
theorem d88 : Rn 26 857617411867442 754616417786 10 := by decide
theorem d89 : Rn 6 596240132572 251538805930 3 := by decide
theorem d90 : Rn 6 5366161193140 754616417786 2 := by decide
theorem d91 : Rn 28 234047636766964 154453652765 11 := by decide
theorem d92 : Rn 28 2106428730902675 1390082874869 11 := by decide
theorem d93 : Rn 6 366112362106 154453652765 3 := by decide
theorem d94 : Rn 6 3295011258946 1390082874869 3 := by decide
theorem d95 : Rn 45 34634616275035 22519342572914 28 := by decide
theorem d96 : Rn 45 311711546475314 30890730554 20 := by decide
theorem d97 : Rn 29 31206351568978 7506447524305 17 := by decide
theorem d98 : Rn 29 280857164120801 22519342572914 16 := by decide
theorem d99 : Rn 18 33324360781915 7506447524305 10 := by decide
theorem d100 : Rn 18 299919247037234 834049724923 6 := by decide
theorem d101 : Rn 26 35107145515099 2502149174768 14 := by decide
theorem d102 : Rn 26 315964309635890 834049724923 11 := by decide
theorem d103 : Rn 23 39495538704475 7506447524302 13 := by decide
theorem d104 : Rn 23 355459848340274 2502149174768 10 := by decide
theorem d105 : Rn 26 35107145515090 22519342572908 16 := by decide
theorem d106 : Rn 26 315964309635809 7506447524302 13 := by decide
theorem d107 : Rn 45 34634616275026 608022249468548 31 := by decide
theorem d108 : Rn 45 311711546475233 22519342572908 26 := by decide
theorem d109 : Rn 34 36985305563227 608022249468548 24 := by decide
theorem d110 : Rn 34 332867750069042 834049724924 16 := by decide
theorem d111 : Rn 6 73222472422 30890730554 3 := by decide
theorem d112 : Rn 6 659002251790 834049724924 4 := by decide
theorem d113 : Rn 40 6030134081803 57368499598 21 := by decide
theorem d114 : Rn 40 54271206736226 2124759244 16 := by decide
theorem d115 : Rn 28 119248256980 1548949489139 20 := by decide
theorem d116 : Rn 28 1073234312819 2124759244 12 := by decide
theorem d117 : Rn 6 407953774918 57368499598 2 := by decide
theorem d118 : Rn 6 3671583974254 1548949489139 3 := by decide
theorem d119 : Rn 44 248627066832235 147834210503 21 := by decide
theorem d120 : Rn 44 2237643601490114 49278070169 18 := by decide
theorem d121 : Rn 35 354002210390260 49278070169 14 := by decide
theorem d122 : Rn 35 3186019893512339 35923713151958 18 := by decide
theorem d123 : Rn 24 126009575866459 35923713151958 14 := by decide
theorem d124 : Rn 24 1134086182798130 1330507894517 9 := by decide
theorem d125 : Rn 7 700843664602 147834210503 3 := by decide
theorem d126 : Rn 7 6307592981410 1330507894517 3 := by decide
theorem d127 : Rn 29 341040842146036 12503390938 9 := by decide
theorem d128 : Rn 29 3069367579314323 3038323997927 12 := by decide
theorem d129 : Rn 7 533478013354 12503390938 1 := by decide
theorem d130 : Rn 7 4801302120178 3038323997927 4 := by decide
theorem d131 : Rn 45 215229401137684 789974591 17 := by decide
theorem d132 : Rn 45 1937064610239155 575891476733 21 := by decide
theorem d133 : Rn 29 7182414248491 789974591 10 := by decide
theorem d134 : Rn 29 64641728236418 7109771318 10 := by decide
theorem d135 : Rn 36 1261109772244 46647209615194 26 := by decide
theorem d136 : Rn 36 11349987950195 7109771318 16 := by decide
theorem d137 : Rn 27 145443888562132 46647209615194 16 := by decide
theorem d138 : Rn 27 1308994997059187 5183023290578 12 := by decide
theorem d139 : Rn 7 221142327064660 5183023290578 1 := by decide
theorem d140 : Rn 7 1990280943581939 1259474659610447 4 := by decide
theorem d141 : Rn 24 490873123897426 419824886536820 15 := by decide
theorem d142 : Rn 24 4417858115076833 1259474659610447 14 := by decide
theorem d143 : Rn 43 484266152558674 1259474659610464 28 := by decide
theorem d144 : Rn 43 4358395373028065 419824886536820 25 := by decide
theorem d145 : Rn 32 517133825998939 1259474659610464 21 := by decide
theorem d146 : Rn 32 4654204433990450 46647209615210 16 := by decide
theorem d147 : Rn 7 910050728662 575891476733 4 := by decide
theorem d148 : Rn 7 8190456557950 46647209615210 6 := by decide
theorem d149 : Rn 46 272129127874651 265406537465851 29 := by decide
theorem d150 : Rn 46 2449162150871858 364069324372 21 := by decide
theorem d151 : Rn 30 245192762327122 88468845821951 18 := by decide
theorem d152 : Rn 30 2206734860944097 265406537465851 17 := by decide
theorem d153 : Rn 19 261834263285851 88468845821951 11 := by decide
theorem d154 : Rn 19 2356508369572658 3276623919332 6 := by decide
theorem d155 : Rn 7 575319426166 364069324372 4 := by decide
theorem d156 : Rn 7 5177874835486 3276623919332 4 := by decide
theorem d157 : Rn 30 20061226007083 1103240377 10 := by decide
theorem d158 : Rn 30 180551034063746 9929163392 10 := by decide
theorem d159 : Rn 8 31381059610 1103240377 2 := by decide
theorem d160 : Rn 8 282429536482 9929163392 2 := by decide
theorem d161 : Rn 43 40510131534091 144524489372 22 := by decide
theorem d162 : Rn 43 364591183806818 16058276597 18 := by decide
theorem d163 : Rn 38 922871434052116 16058276597 14 := by decide
theorem d164 : Rn 38 8305842906469043 1300720404341 16 := by decide
theorem d165 : Rn 8 1370306269594 144524489372 3 := by decide
theorem d166 : Rn 8 12332756426338 1300720404341 3 := by decide
theorem d167 : Rn 47 94008244174939 5093660820055 27 := by decide
theorem d168 : Rn 47 846074197574450 62884701485 21 := by decide
theorem d169 : Rn 39 89234388025426 137528842141484 25 := by decide
theorem d170 : Rn 39 803109492228833 5093660820055 20 := by decide
theorem d171 : Rn 28 95290823540827 137528842141484 18 := by decide
theorem d172 : Rn 28 857617411867442 565962313340 11 := by decide
theorem d173 : Rn 8 198746710858 62884701485 4 := by decide
theorem d174 : Rn 8 1788720397714 565962313340 4 := by decide
theorem d175 : Rn 30 983000074420468 162176335402 11 := by decide
theorem d176 : Rn 30 8847000669784211 13136283167501 13 := by decide
theorem d177 : Rn 8 1537671920842 162176335402 3 := by decide
theorem d178 : Rn 8 13839047287570 13136283167501 5 := by decide
theorem d179 : Rn 45 308000694732139 91568951282 21 := by decide
theorem d180 : Rn 45 2772006252589250 30522983761 18 := by decide
theorem d181 : Rn 38 584720068903156 30522983761 15 := by decide
theorem d182 : Rn 38 5262480620128403 66753765483842 20 := by decide
theorem d183 : Rn 22 526842275217643 22251255161282 11 := by decide
theorem d184 : Rn 22 4741580476958786 66753765483842 10 := by decide
theorem d185 : Rn 8 868209315850 91568951282 3 := by decide
theorem d186 : Rn 8 7813883842642 22251255161282 6 := by decide
theorem d187 : Rn 43 587242288447579 1527293983780472 28 := by decide
theorem d188 : Rn 43 5285180596028210 77594573174 17 := by decide
theorem d189 : Rn 38 1486457042632939 56566443843722 21 := by decide
theorem d190 : Rn 38 13378113383696450 1527293983780472 22 := by decide
theorem d191 : Rn 38 495485680877650 509097994593500 24 := by decide
theorem d192 : Rn 38 4459371127898849 56566443843722 20 := by decide
theorem d193 : Rn 22 1339321928564971 18855481281241 10 := by decide
theorem d194 : Rn 22 12053897357084738 509097994593500 11 := by decide
theorem d195 : Rn 8 2207134525834 77594573174 2 := by decide
theorem d196 : Rn 8 19864210732498 18855481281241 5 := by decide
theorem d197 : Rn 42 37572373903627 268087411583 22 := by decide
theorem d198 : Rn 42 338151365132642 9929163392 17 := by decide
theorem d199 : Rn 47 1202315964973300 9929163392 19 := by decide
theorem d200 : Rn 47 10820843684759699 195435723043010 26 := by decide
theorem d201 : Rn 28 406239826673746 195435723043010 17 := by decide
theorem d202 : Rn 28 3656158440063713 7238360112704 12 := by decide
theorem d203 : Rn 8 2541865828330 268087411583 3 := by decide
theorem d204 : Rn 8 22876792454962 7238360112704 4 := by decide
theorem d205 : Rn 47 113799453474907 18498031399144 28 := by decide
theorem d206 : Rn 47 1024195081274162 76123586006 21 := by decide
theorem d207 : Rn 31 102535155155026 166482282592300 20 := by decide
theorem d208 : Rn 31 922816396395233 18498031399144 16 := by decide
theorem d209 : Rn 20 109494328283227 166482282592300 13 := by decide
theorem d210 : Rn 20 985448954549042 2055336822128 7 := by decide
theorem d211 : Rn 8 240588123670 76123586006 4 := by decide
theorem d212 : Rn 8 2165293113022 2055336822128 5 := by decide
theorem d213 : Rn 34 683567701031179 21145440557 12 := by decide
theorem d214 : Rn 34 6152109309280610 138735235493110 18 := by decide
theorem d215 : Rn 42 240045722172820 5138342055314 23 := by decide
theorem d216 : Rn 42 2160411499555379 138735235493110 24 := by decide
theorem d217 : Rn 9 10826465565106 570926895035 3 := by decide
theorem d218 : Rn 9 97438190085953 5138342055314 3 := by decide
theorem d219 : Rn 9 1202940618346 21145440557 2 := by decide
theorem d220 : Rn 37 653407064949259 1841859809201 18 := by decide
theorem d221 : Rn 37 5880663584543330 204651089912 14 := by decide
theorem d222 : Rn 32 1653936633151732 1841859809201 14 := by decide
theorem d223 : Rn 32 14885429698365587 5525579427599 13 := by decide
theorem d224 : Rn 9 3880791038314 204651089912 3 := by decide
theorem d225 : Rn 9 34927119344818 5525579427599 4 := by decide
theorem d226 : Rn 46 560338613305435 60721798723237 27 := by decide
theorem d227 : Rn 46 5043047519748914 249883945364 20 := by decide
theorem d228 : Rn 32 673165583843419 60721798723235 18 := by decide
theorem d229 : Rn 32 6058490254590770 60721798723237 16 := by decide
theorem d230 : Rn 23 958472091058267 182165396169698 13 := by decide
theorem d231 : Rn 23 8626248819524402 60721798723235 10 := by decide
theorem d232 : Rn 15 909799680184219 546496188509096 9 := by decide
theorem d233 : Rn 15 8188197121657970 182165396169698 6 := by decide
theorem d234 : Rn 45 840507919958098 4918465696581866 30 := by decide
theorem d235 : Rn 45 7564571279622881 546496188509096 26 := by decide
theorem d236 : Rn 34 897554111791195 4918465696581866 23 := by decide
theorem d237 : Rn 34 8077987006120754 20240599574413 16 := by decide
theorem d238 : Rn 9 1579513333654 249883945364 4 := by decide
theorem d239 : Rn 9 14215620002878 20240599574413 6 := by decide
theorem d240 : Rn 43 566368747387147 18185262752285 24 := by decide
theorem d241 : Rn 43 5097318726484322 224509416695 18 := by decide
theorem d242 : Rn 25 1148191732334683 1473006282935084 16 := by decide
theorem d243 : Rn 25 10333725591012146 18185262752285 10 := by decide
theorem d244 : Rn 47 3020633319407851 1473006282935084 29 := by decide
theorem d245 : Rn 47 27185699874670658 163667364770564 25 := by decide
theorem d246 : Rn 9 4257363753622 224509416695 3 := by decide
theorem d247 : Rn 9 38316273782590 163667364770564 7 := by decide
theorem d248 : Rn 48 1855425871872091 1357192521131789 30 := by decide
theorem d249 : Rn 48 16698832846848818 16755463223864 24 := by decide
theorem d250 : Rn 29 1880739938304091 1357192521131789 18 := by decide
theorem d251 : Rn 29 16926659444736818 150799169014645 14 := by decide
theorem d252 : Rn 19 1338925209984082 452397507043936 11 := by decide
theorem d253 : Rn 19 12050326889856737 150799169014645 8 := by decide
theorem d254 : Rn 38 1320903770112082 12214732690186285 26 := by decide
theorem d255 : Rn 38 11888133931008737 452397507043936 21 := by decide
theorem d256 : Rn 27 1410554953728091 12214732690186285 19 := by decide
theorem d257 : Rn 27 12694994583552818 150799169014649 13 := by decide
theorem d258 : Rn 9 3922632451126 16755463223864 7 := by decide
theorem d259 : Rn 9 35303692060126 150799169014649 7 := by decide
theorem d260 : Rn 44 687435285528667 893937473918881 28 := by decide
theorem d261 : Rn 44 6186917569758002 3678755036708 21 := by decide
theorem d262 : Rn 39 1740070566494443 297979157972963 23 := by decide
theorem d263 : Rn 39 15660635098449986 893937473918881 22 := by decide
theorem d264 : Rn 17 661429053732187 297979157972963 10 := by decide
theorem d265 : Rn 17 5952861483589682 33108795330329 6 := by decide
theorem d266 : Rn 9 2583707241142 3678755036708 6 := by decide
theorem d267 : Rn 9 23253365170270 33108795330329 6 := by decide
theorem d268 : Rn 13 52803862968754 4698976575224 6 := by decide
theorem d269 : Rn 13 475234766718785 14096929725668 5 := by decide
theorem d270 : Rn 29 4746987604279540 14096929725668 13 := by decide
theorem d271 : Rn 29 42722888438515859 380617102592960 14 := by decide
theorem d272 : Rn 21 4505929639999723 126872367530987 10 := by decide
theorem d273 : Rn 21 40553366759997506 380617102592960 9 := by decide
theorem d274 : Rn 10 6600482871094 4698976575224 6 := by decide
theorem d275 : Rn 10 59404345839838 126872367530987 7 := by decide
theorem d276 : Rn 47 1866558427103323 101135976019154 27 := by decide
theorem d277 : Rn 47 16799025843929906 3745776889601 22 := by decide
theorem d278 : Rn 20 1795945014991954 910223784172385 12 := by decide
theorem d279 : Rn 20 16163505134927585 101135976019154 8 := by decide
theorem d280 : Rn 39 1771772256976978 8192014057551464 26 := by decide
theorem d281 : Rn 39 15945950312792801 910223784172385 22 := by decide
theorem d282 : Rn 28 1892024377933915 8192014057551464 19 := by decide
theorem d283 : Rn 28 17028219401405234 11237330668795 11 := by decide
theorem d284 : Rn 10 5261557661110 3745776889601 6 := by decide
theorem d285 : Rn 10 47354018949982 11237330668795 5 := by decide
theorem d286 : Rn 47 3766514519900251 612244626199436 28 := by decide
theorem d287 : Rn 47 33898630679102258 2519525210698 21 := by decide
theorem d288 : Rn 20 3624024235023451 612244626199436 11 := by decide
theorem d289 : Rn 20 32616218115211058 68027180688827 7 := by decide
theorem d290 : Rn 10 10617258501046 2519525210698 5 := by decide
theorem d291 : Rn 10 95555326509406 68027180688827 6 := by decide
theorem d292 : Rn 50 588788476674139 969035460088205 32 := by decide
theorem d293 : Rn 50 5299096290067250 1329266749096 24 := by decide
theorem d294 : Rn 34 530507976671314 323011820029403 21 := by decide
theorem d295 : Rn 34 4774571790041825 969035460088205 20 := by decide
theorem d296 : Rn 26 503568118480978 11963400741830 13 := by decide
theorem d297 : Rn 26 4532113066328801 323011820029403 14 := by decide
theorem d298 : Rn 45 496790277193810 969035460088220 29 := by decide
theorem d299 : Rn 45 4471112494744289 11963400741830 23 := by decide
theorem d300 : Rn 34 530507976671323 969035460088220 22 := by decide
theorem d301 : Rn 34 4774571790041906 3987800247277 15 := by decide
theorem d302 : Rn 11 1244782031158 1329266749096 7 := by decide
theorem d303 : Rn 11 11203038280414 3987800247277 6 := by decide
theorem d304 : Rn 30 318471962886235 38302988929730 17 := by decide
theorem d305 : Rn 30 2866247665976114 1418629219622 12 := by decide
theorem d306 : Rn 45 1590563828660491 12767662976573 24 := by decide
theorem d307 : Rn 45 14315074457944418 1418629219622 20 := by decide
theorem d308 : Rn 14 2582535681582292 12767662976573 4 := by decide
theorem d309 : Rn 14 23242821134240627 344726900367461 5 := by decide
theorem d310 : Rn 44 7157537228980306 344726900367461 25 := by decide
theorem d311 : Rn 44 64417835060822753 38302988929718 21 := by decide
theorem d312 : Rn 25 7255189404500059 1034180701102385 14 := by decide
theorem d313 : Rn 25 65296704640500530 38302988929718 9 := by decide
theorem d314 : Rn 36 6794068541571163 1034180701102385 21 := by decide
theorem d315 : Rn 36 61146616874140466 114908966789156 17 := by decide
theorem d316 : Rn 11 11956183711030 38302988929730 8 := by decide
theorem d317 : Rn 11 107605653399262 114908966789156 7 := by decide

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
theorem buyC {k m c S E Q R : ℕ} (hsrc : 736 + 2592*k = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 9*c ≤ 1 + Q) (hR : 9*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (82 + 288*k) (Or.inr (Or.inr (by omega)))]
  have h1 : 9*(2^S*3^E*m) ≤ R*m := by
    calc 9*(2^S*3^E*m) = (9*(2^S*3^E))*m := by ring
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
theorem link {k m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 736 + 2592*k = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 9*c ≤ 1 + Q ∧ 9*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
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

/-- The class `n = 5 mod 8` of height 42: 2 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^42*(5 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(5 + 8*m)) ↔ P (1 + 2^46*(5 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^46*5 + 2^49*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (6537720752 + 3^21*m) ↔ P (19613162249 + 3^22*m) :=
    link hp 3715041851947 25 11 hsrc (Or.inr (Or.inl (by norm_num))) d1 d2 (by norm_num) below
  have e2 : P (58839486767 + 3^23*m) ↔ P (19613162249 + 3^22*m) :=
    link hp 4638564677899 38 3 hsrc (Or.inr (Or.inl (by norm_num))) d3 d4 (by norm_num) below
  have L10 := lab_even hp 21 (5 + 8*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(5 + 8*m)) ↔ P (6537720752 + 3^21*m) := by
    rw [L10, show 1 + 3^21*(5 + 8*m) = 52301766016 + 2^3*3^21*m by ring]
    exact arm hp d5.1 d5.2 (by norm_num)
  have L20 := lab_even hp 23 (5 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(5 + 8*m)) ↔ P (58839486767 + 3^23*m) := by
    rw [L20, show 1 + 3^23*(5 + 8*m) = 470715894136 + 2^3*3^23*m by ring]
    exact arm hp d6.1 d6.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 11 mod 16` of height 42: 4 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^42*(11 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(11 + 16*m)) ↔ P (1 + 2^46*(11 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^46*11 + 2^50*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (5242598271020 + 3^27*m) ↔ P (64723435445 + 3^23*m) :=
    link hp 38746510590619 33 8 hsrc (Or.inr (Or.inl (by norm_num))) d7 d8 (by norm_num) below
  have e2 : P (2397164276 + 3^20*m) ↔ P (5242598271020 + 3^27*m) :=
    link hp 14529941471476 30 9 hsrc (Or.inl (by norm_num)) d9 d10 (by norm_num) below
  have e3 : P (2397164276 + 3^20*m) ↔ P (7191492821 + 3^21*m) :=
    link hp 1913407928587 35 4 hsrc (Or.inr (Or.inl (by norm_num))) d11 d12 (by norm_num) below
  have e4 : P (194170306331 + 3^24*m) ↔ P (7191492821 + 3^21*m) :=
    link hp 33634123732 26 6 hsrc (Or.inl (by norm_num)) d13 d14 (by norm_num) below
  have L10 := lab_even hp 21 (11 + 16*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(11 + 16*m)) ↔ P (64723435445 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(11 + 16*m) = 115063885234 + 2^4*3^21*m by ring]
    exact arm hp d15.1 d15.2 (by norm_num)
  have L20 := lab_even hp 23 (11 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(11 + 16*m)) ↔ P (194170306331 + 3^24*m) := by
    rw [L20, show 1 + 3^23*(11 + 16*m) = 1035574967098 + 2^4*3^23*m by ring]
    exact arm hp d16.1 d16.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 17 mod 32` of height 42: 2 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^42*(17 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(17 + 32*m)) ↔ P (1 + 2^46*(17 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^46*17 + 2^51*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (50013563753 + 3^23*m) ↔ P (16671187918 + 3^22*m) :=
    link hp 79841294550802 36 7 hsrc (Or.inr (Or.inr (by norm_num))) d17 d18 (by norm_num) below
  have e2 : P (16671187918 + 3^22*m) ↔ P (1350366221303 + 3^26*m) :=
    link hp 106455059398900 38 6 hsrc (Or.inl (by norm_num)) d19 d20 (by norm_num) below
  have L10 := lab_even hp 21 (17 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(17 + 32*m)) ↔ P (50013563753 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(17 + 32*m) = 177826004452 + 2^5*3^21*m by ring]
    exact arm hp d21.1 d21.2 (by norm_num)
  have L20 := lab_even hp 23 (17 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(17 + 32*m)) ↔ P (1350366221303 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(17 + 32*m) = 1600434040060 + 2^5*3^23*m by ring]
    exact arm hp d22.1 d22.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 9 mod 32` of height 42: 3 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^42*(9 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(9 + 32*m)) ↔ P (1 + 2^46*(9 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^46*9 + 2^51*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (26477769046 + 3^23*m) ↔ P (19302293633966 + 3^29*m) :=
    link hp 53496602689780 30 11 hsrc (Or.inl (by norm_num)) d23 d24 (by norm_num) below
  have e2 : P (57906880901903 + 3^30*m) ↔ P (19302293633966 + 3^29*m) :=
    link hp 17832200896594 30 10 hsrc (Or.inr (Or.inr (by norm_num))) d25 d26 (by norm_num) below
  have e3 : P (57906880901903 + 3^30*m) ↔ P (238299921407 + 3^25*m) :=
    link hp 19042491875419 19 17 hsrc (Or.inr (Or.inl (by norm_num))) d27 d28 (by norm_num) below
  have L10 := lab_even hp 21 (9 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(9 + 32*m)) ↔ P (26477769046 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(9 + 32*m) = 94143178828 + 2^5*3^21*m by ring]
    exact arm hp d29.1 d29.2 (by norm_num)
  have L20 := lab_even hp 23 (9 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(9 + 32*m)) ↔ P (238299921407 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(9 + 32*m) = 847288609444 + 2^5*3^23*m by ring]
    exact arm hp d30.1 d30.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 15 mod 32` of height 42: 3 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^42*(15 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(15 + 32*m)) ↔ P (1 + 2^46*(15 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^46*15 + 2^51*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (397166535683 + 3^25*m) ↔ P (10723496463362 + 3^28*m) :=
    link hp 41747082117499 40 4 hsrc (Or.inr (Or.inl (by norm_num))) d31 d32 (by norm_num) below
  have e2 : P (1634430188 + 3^20*m) ↔ P (10723496463362 + 3^28*m) :=
    link hp 105672301609906 35 8 hsrc (Or.inr (Or.inr (by norm_num))) d33 d34 (by norm_num) below
  have e3 : P (397166535677 + 3^25*m) ↔ P (1634430188 + 3^20*m) :=
    link hp 3478923508267 38 3 hsrc (Or.inr (Or.inl (by norm_num))) d35 d36 (by norm_num) below
  have L10 := lab_even hp 21 (15 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(15 + 32*m)) ↔ P (397166535683 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(15 + 32*m) = 156905298046 + 2^5*3^21*m by ring]
    exact arm hp d37.1 d37.2 (by norm_num)
  have L20 := lab_even hp 23 (15 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(15 + 32*m)) ↔ P (397166535677 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(15 + 32*m) = 1412147682406 + 2^5*3^23*m by ring]
    exact arm hp d38.1 d38.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 31 mod 32` of height 42: 5 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^42*(31 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(31 + 32*m)) ↔ P (1 + 2^46*(31 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^46*31 + 2^51*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (66485678072285 + 3^29*m) ↔ P (273603613468 + 3^24*m) :=
    link hp 115036404056155 42 3 hsrc (Or.inr (Or.inl (by norm_num))) d39 d40 (by norm_num) below
  have e2 : P (22161892690763 + 3^28*m) ↔ P (66485678072285 + 3^29*m) :=
    link hp 23347508349115 8 23 hsrc (Or.inr (Or.inl (by norm_num))) d41 d42 (by norm_num) below
  have e3 : P (22161892690762 + 3^28*m) ↔ P (22161892690763 + 3^28*m) :=
    link hp 110684484025435 15 20 hsrc (Or.inr (Or.inl (by norm_num))) d43 d44 (by norm_num) below
  have e4 : P (22161892690762 + 3^28*m) ↔ P (199457034216851 + 3^30*m) :=
    link hp 103649667711058 26 13 hsrc (Or.inr (Or.inr (by norm_num))) d45 d46 (by norm_num) below
  have e5 : P (199457034216851 + 3^30*m) ↔ P (2462432521196 + 3^26*m) :=
    link hp 116605876174939 23 15 hsrc (Or.inr (Or.inl (by norm_num))) d47 d48 (by norm_num) below
  have L10 := lab_even hp 21 (31 + 32*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(31 + 32*m)) ↔ P (273603613468 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(31 + 32*m) = 324270949294 + 2^5*3^21*m by ring]
    exact arm hp d49.1 d49.2 (by norm_num)
  have L20 := lab_even hp 23 (31 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(31 + 32*m)) ↔ P (2462432521196 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(31 + 32*m) = 2918438543638 + 2^5*3^23*m by ring]
    exact arm hp d50.1 d50.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 1 mod 64` of height 42: 3 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^42*(1 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(1 + 64*m)) ↔ P (1 + 2^46*(1 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*1 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (54481007 + 3^20*m) ↔ P (1470987170 + 3^23*m) :=
    link hp 2473901163028 44 2 hsrc (Or.inl (by norm_num)) d51 d52 (by norm_num) below
  have e2 : P (54481007 + 3^20*m) ↔ P (490329053 + 3^22*m) :=
    link hp 185752091179 26 11 hsrc (Or.inr (Or.inl (by norm_num))) d53 d54 (by norm_num) below
  have e3 : P (13238884523 + 3^25*m) ↔ P (490329053 + 3^22*m) :=
    link hp 28991029042 36 3 hsrc (Or.inr (Or.inr (by norm_num))) d55 d56 (by norm_num) below
  have L10 := lab_even hp 21 (1 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(1 + 64*m)) ↔ P (1470987170 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(1 + 64*m) = 10460353204 + 2^6*3^21*m by ring]
    exact arm hp d57.1 d57.2 (by norm_num)
  have L20 := lab_even hp 23 (1 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(1 + 64*m)) ↔ P (13238884523 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(1 + 64*m) = 94143178828 + 2^6*3^23*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 33 mod 64` of height 42: 3 parents link the two labels. -/
theorem cls8 (k m : ℕ) (h : 46 + 162*k = 2^42*(33 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(33 + 64*m)) ↔ P (1 + 2^46*(33 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*33 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (16180858861 + 3^22*m) ↔ P (11795846109605 + 3^28*m) :=
    link hp 196154209861876 31 11 hsrc (Or.inl (by norm_num)) d59 d60 (by norm_num) below
  have e2 : P (955463534878004 + 3^32*m) ↔ P (11795846109605 + 3^28*m) :=
    link hp 65384736620626 31 10 hsrc (Or.inr (Or.inr (by norm_num))) d61 d62 (by norm_num) below
  have e3 : P (955463534878004 + 3^32*m) ↔ P (1310649567734 + 3^26*m) :=
    link hp 69822470209627 20 17 hsrc (Or.inr (Or.inl (by norm_num))) d63 d64 (by norm_num) below
  have L10 := lab_even hp 21 (33 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(33 + 64*m)) ↔ P (16180858861 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(33 + 64*m) = 345191655700 + 2^6*3^21*m by ring]
    exact arm hp d65.1 d65.2 (by norm_num)
  have L20 := lab_even hp 23 (33 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(33 + 64*m)) ↔ P (1310649567734 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(33 + 64*m) = 3106724901292 + 2^6*3^23*m by ring]
    exact arm hp d66.1 d66.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 25 mod 64` of height 42: 7 parents link the two labels. -/
theorem cls9 (k m : ℕ) (h : 46 + 162*k = 2^42*(25 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(25 + 64*m)) ↔ P (1 + 2^46*(25 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*25 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1362025157 + 3^20*m) ↔ P (330972113069 + 3^25*m) :=
    link hp 17394617549044 39 4 hsrc (Or.inl (by norm_num)) d67 d68 (by norm_num) below
  have e2 : P (1362025157 + 3^20*m) ↔ P (454008386 + 3^19*m) :=
    link hp 7730941134610 41 2 hsrc (Or.inr (Or.inr (by norm_num))) d69 d70 (by norm_num) below
  have e3 : P (454008386 + 3^19*m) ↔ P (992916338876 + 3^26*m) :=
    link hp 5503765707019 31 8 hsrc (Or.inr (Or.inl (by norm_num))) d71 d72 (by norm_num) below
  have e4 : P (2978749017575 + 3^27*m) ↔ P (992916338876 + 3^26*m) :=
    link hp 1932735282580 39 2 hsrc (Or.inl (by norm_num)) d73 d74 (by norm_num) below
  have e5 : P (26808741158176 + 3^29*m) ↔ P (2978749017575 + 3^27*m) :=
    link hp 125382662553682 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d75 d76 (by norm_num) below
  have e6 : P (723836011270763 + 3^32*m) ↔ P (26808741158176 + 3^29*m) :=
    link hp 123695058124882 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d77 d78 (by norm_num) below
  have e7 : P (723836011270763 + 3^32*m) ↔ P (110324037688 + 3^24*m) :=
    link hp 132090377011291 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d79 d80 (by norm_num) below
  have L10 := lab_even hp 21 (25 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(25 + 64*m)) ↔ P (330972113069 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(25 + 64*m) = 261508830076 + 2^6*3^21*m by ring]
    exact arm hp d81.1 d81.2 (by norm_num)
  have L20 := lab_even hp 23 (25 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(25 + 64*m)) ↔ P (110324037688 + 3^24*m) := by
    rw [L20, show 1 + 3^23*(25 + 64*m) = 2353579470676 + 2^6*3^23*m by ring]
    exact arm hp d82.1 d82.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 57 mod 64` of height 42: 3 parents link the two labels. -/
theorem cls10 (k m : ℕ) (h : 46 + 162*k = 2^42*(57 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(57 + 64*m)) ↔ P (1 + 2^46*(57 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*57 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (20374643280221 + 3^28*m) ↔ P (251538805930 + 3^24*m) :=
    link hp 89234388025435 37 6 hsrc (Or.inr (Or.inl (by norm_num))) d83 d84 (by norm_num) below
  have e2 : P (20374643280221 + 3^28*m) ↔ P (61123929840659 + 3^29*m) :=
    link hp 241204897087723 21 17 hsrc (Or.inr (Or.inl (by norm_num))) d85 d86 (by norm_num) below
  have e3 : P (61123929840659 + 3^29*m) ↔ P (754616417786 + 3^25*m) :=
    link hp 95290823540827 26 13 hsrc (Or.inr (Or.inl (by norm_num))) d87 d88 (by norm_num) below
  have L10 := lab_even hp 21 (57 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(57 + 64*m)) ↔ P (251538805930 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(57 + 64*m) = 596240132572 + 2^6*3^21*m by ring]
    exact arm hp d89.1 d89.2 (by norm_num)
  have L20 := lab_even hp 23 (57 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(57 + 64*m)) ↔ P (754616417786 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(57 + 64*m) = 5366161193140 + 2^6*3^23*m by ring]
    exact arm hp d90.1 d90.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 35 mod 64` of height 42: 1 parents link the two labels. -/
theorem cls11 (k m : ℕ) (h : 46 + 162*k = 2^42*(35 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(35 + 64*m)) ↔ P (1 + 2^46*(35 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*35 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (154453652765 + 3^24*m) ↔ P (1390082874869 + 3^26*m) :=
    link hp 234047636766964 28 13 hsrc (Or.inl (by norm_num)) d91 d92 (by norm_num) below
  have L10 := lab_even hp 21 (35 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(35 + 64*m)) ↔ P (154453652765 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(35 + 64*m) = 366112362106 + 2^6*3^21*m by ring]
    exact arm hp d93.1 d93.2 (by norm_num)
  have L20 := lab_even hp 23 (35 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(35 + 64*m)) ↔ P (1390082874869 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(35 + 64*m) = 3295011258946 + 2^6*3^23*m by ring]
    exact arm hp d94.1 d94.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 7 mod 64` of height 42: 8 parents link the two labels. -/
theorem cls12 (k m : ℕ) (h : 46 + 162*k = 2^42*(7 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(7 + 64*m)) ↔ P (1 + 2^46*(7 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*7 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (22519342572914 + 3^30*m) ↔ P (30890730554 + 3^24*m) :=
    link hp 34634616275035 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d95 d96 (by norm_num) below
  have e2 : P (7506447524305 + 3^29*m) ↔ P (22519342572914 + 3^30*m) :=
    link hp 31206351568978 29 12 hsrc (Or.inr (Or.inr (by norm_num))) d97 d98 (by norm_num) below
  have e3 : P (7506447524305 + 3^29*m) ↔ P (834049724923 + 3^27*m) :=
    link hp 33324360781915 18 19 hsrc (Or.inr (Or.inl (by norm_num))) d99 d100 (by norm_num) below
  have e4 : P (2502149174768 + 3^28*m) ↔ P (834049724923 + 3^27*m) :=
    link hp 35107145515099 26 14 hsrc (Or.inr (Or.inl (by norm_num))) d101 d102 (by norm_num) below
  have e5 : P (7506447524302 + 3^29*m) ↔ P (2502149174768 + 3^28*m) :=
    link hp 39495538704475 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d103 d104 (by norm_num) below
  have e6 : P (22519342572908 + 3^30*m) ↔ P (7506447524302 + 3^29*m) :=
    link hp 35107145515090 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d105 d106 (by norm_num) below
  have e7 : P (608022249468548 + 3^33*m) ↔ P (22519342572908 + 3^30*m) :=
    link hp 34634616275026 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d107 d108 (by norm_num) below
  have e8 : P (608022249468548 + 3^33*m) ↔ P (834049724924 + 3^27*m) :=
    link hp 36985305563227 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d109 d110 (by norm_num) below
  have L10 := lab_even hp 21 (7 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(7 + 64*m)) ↔ P (30890730554 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(7 + 64*m) = 73222472422 + 2^6*3^21*m by ring]
    exact arm hp d111.1 d111.2 (by norm_num)
  have L20 := lab_even hp 23 (7 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(7 + 64*m)) ↔ P (834049724924 + 3^27*m) := by
    rw [L20, show 1 + 3^23*(7 + 64*m) = 659002251790 + 2^6*3^23*m by ring]
    exact arm hp d112.1 d112.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 39 mod 64` of height 42: 2 parents link the two labels. -/
theorem cls13 (k m : ℕ) (h : 46 + 162*k = 2^42*(39 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(39 + 64*m)) ↔ P (1 + 2^46*(39 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^46*39 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (57368499598 + 3^23*m) ↔ P (2124759244 + 3^20*m) :=
    link hp 6030134081803 40 2 hsrc (Or.inr (Or.inl (by norm_num))) d113 d114 (by norm_num) below
  have e2 : P (1548949489139 + 3^26*m) ↔ P (2124759244 + 3^20*m) :=
    link hp 119248256980 28 6 hsrc (Or.inl (by norm_num)) d115 d116 (by norm_num) below
  have L10 := lab_even hp 21 (39 + 64*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(39 + 64*m)) ↔ P (57368499598 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(39 + 64*m) = 407953774918 + 2^6*3^21*m by ring]
    exact arm hp d117.1 d117.2 (by norm_num)
  have L20 := lab_even hp 23 (39 + 64*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(39 + 64*m)) ↔ P (1548949489139 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(39 + 64*m) = 3671583974254 + 2^6*3^23*m by ring]
    exact arm hp d118.1 d118.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 67 mod 128` of height 42: 3 parents link the two labels. -/
theorem cls14 (k m : ℕ) (h : 46 + 162*k = 2^42*(67 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(67 + 128*m)) ↔ P (1 + 2^46*(67 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^46*67 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (147834210503 + 3^24*m) ↔ P (49278070169 + 3^23*m) :=
    link hp 248627066832235 44 3 hsrc (Or.inr (Or.inl (by norm_num))) d119 d120 (by norm_num) below
  have e2 : P (49278070169 + 3^23*m) ↔ P (35923713151958 + 3^29*m) :=
    link hp 354002210390260 35 9 hsrc (Or.inl (by norm_num)) d121 d122 (by norm_num) below
  have e3 : P (35923713151958 + 3^29*m) ↔ P (1330507894517 + 3^26*m) :=
    link hp 126009575866459 24 15 hsrc (Or.inr (Or.inl (by norm_num))) d123 d124 (by norm_num) below
  have L10 := lab_even hp 21 (67 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(67 + 128*m)) ↔ P (147834210503 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(67 + 128*m) = 700843664602 + 2^7*3^21*m by ring]
    exact arm hp d125.1 d125.2 (by norm_num)
  have L20 := lab_even hp 23 (67 + 128*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(67 + 128*m)) ↔ P (1330507894517 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(67 + 128*m) = 6307592981410 + 2^7*3^23*m by ring]
    exact arm hp d126.1 d126.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 51 mod 128` of height 42: 1 parents link the two labels. -/
theorem cls15 (k m : ℕ) (h : 46 + 162*k = 2^42*(51 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(51 + 128*m)) ↔ P (1 + 2^46*(51 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^46*51 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (12503390938 + 3^22*m) ↔ P (3038323997927 + 3^27*m) :=
    link hp 341040842146036 29 13 hsrc (Or.inl (by norm_num)) d127 d128 (by norm_num) below
  have L10 := lab_even hp 21 (51 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(51 + 128*m)) ↔ P (12503390938 + 3^22*m) := by
    rw [L10, show 1 + 3^21*(51 + 128*m) = 533478013354 + 2^7*3^21*m by ring]
    exact arm hp d129.1 d129.2 (by norm_num)
  have L20 := lab_even hp 23 (51 + 128*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(51 + 128*m)) ↔ P (3038323997927 + 3^27*m) := by
    rw [L20, show 1 + 3^23*(51 + 128*m) = 4801302120178 + 2^7*3^23*m by ring]
    exact arm hp d130.1 d130.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 87 mod 128` of height 42: 8 parents link the two labels. -/
theorem cls16 (k m : ℕ) (h : 46 + 162*k = 2^42*(87 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(87 + 128*m)) ↔ P (1 + 2^46*(87 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^46*87 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (789974591 + 3^19*m) ↔ P (575891476733 + 3^25*m) :=
    link hp 215229401137684 45 2 hsrc (Or.inl (by norm_num)) d131 d132 (by norm_num) below
  have e2 : P (789974591 + 3^19*m) ↔ P (7109771318 + 3^21*m) :=
    link hp 7182414248491 29 9 hsrc (Or.inr (Or.inl (by norm_num))) d133 d134 (by norm_num) below
  have e3 : P (46647209615194 + 3^29*m) ↔ P (7109771318 + 3^21*m) :=
    link hp 1261109772244 36 3 hsrc (Or.inl (by norm_num)) d135 d136 (by norm_num) below
  have e4 : P (46647209615194 + 3^29*m) ↔ P (5183023290578 + 3^27*m) :=
    link hp 145443888562132 27 13 hsrc (Or.inl (by norm_num)) d137 d138 (by norm_num) below
  have e5 : P (5183023290578 + 3^27*m) ↔ P (1259474659610447 + 3^32*m) :=
    link hp 221142327064660 7 26 hsrc (Or.inl (by norm_num)) d139 d140 (by norm_num) below
  have e6 : P (419824886536820 + 3^31*m) ↔ P (1259474659610447 + 3^32*m) :=
    link hp 490873123897426 24 16 hsrc (Or.inr (Or.inr (by norm_num))) d141 d142 (by norm_num) below
  have e7 : P (1259474659610464 + 3^32*m) ↔ P (419824886536820 + 3^31*m) :=
    link hp 484266152558674 43 4 hsrc (Or.inr (Or.inr (by norm_num))) d143 d144 (by norm_num) below
  have e8 : P (1259474659610464 + 3^32*m) ↔ P (46647209615210 + 3^29*m) :=
    link hp 517133825998939 32 11 hsrc (Or.inr (Or.inl (by norm_num))) d145 d146 (by norm_num) below
  have L10 := lab_even hp 21 (87 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(87 + 128*m)) ↔ P (575891476733 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(87 + 128*m) = 910050728662 + 2^7*3^21*m by ring]
    exact arm hp d147.1 d147.2 (by norm_num)
  have L20 := lab_even hp 23 (87 + 128*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(87 + 128*m)) ↔ P (46647209615210 + 3^29*m) := by
    rw [L20, show 1 + 3^23*(87 + 128*m) = 8190456557950 + 2^7*3^23*m by ring]
    exact arm hp d148.1 d148.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8)))))))).trans L2.symm)

/-- The class `n = 55 mod 128` of height 42: 3 parents link the two labels. -/
theorem cls17 (k m : ℕ) (h : 46 + 162*k = 2^42*(55 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(55 + 128*m)) ↔ P (1 + 2^46*(55 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^46*55 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (265406537465851 + 3^31*m) ↔ P (364069324372 + 3^25*m) :=
    link hp 272129127874651 46 2 hsrc (Or.inr (Or.inl (by norm_num))) d149 d150 (by norm_num) below
  have e2 : P (88468845821951 + 3^30*m) ↔ P (265406537465851 + 3^31*m) :=
    link hp 245192762327122 30 12 hsrc (Or.inr (Or.inr (by norm_num))) d151 d152 (by norm_num) below
  have e3 : P (88468845821951 + 3^30*m) ↔ P (3276623919332 + 3^27*m) :=
    link hp 261834263285851 19 19 hsrc (Or.inr (Or.inl (by norm_num))) d153 d154 (by norm_num) below
  have L10 := lab_even hp 21 (55 + 128*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(55 + 128*m)) ↔ P (364069324372 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(55 + 128*m) = 575319426166 + 2^7*3^21*m by ring]
    exact arm hp d155.1 d155.2 (by norm_num)
  have L20 := lab_even hp 23 (55 + 128*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(55 + 128*m)) ↔ P (3276623919332 + 3^27*m) := by
    rw [L20, show 1 + 3^23*(55 + 128*m) = 5177874835486 + 2^7*3^23*m by ring]
    exact arm hp d156.1 d156.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 3 mod 256` of height 42: 1 parents link the two labels. -/
theorem cls18 (k m : ℕ) (h : 46 + 162*k = 2^42*(3 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(3 + 256*m)) ↔ P (1 + 2^46*(3 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*3 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1103240377 + 3^23*m) ↔ P (9929163392 + 3^25*m) :=
    link hp 20061226007083 30 13 hsrc (Or.inr (Or.inl (by norm_num))) d157 d158 (by norm_num) below
  have L10 := lab_even hp 21 (3 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(3 + 256*m)) ↔ P (1103240377 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(3 + 256*m) = 31381059610 + 2^8*3^21*m by ring]
    exact arm hp d159.1 d159.2 (by norm_num)
  have L20 := lab_even hp 23 (3 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(3 + 256*m)) ↔ P (9929163392 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(3 + 256*m) = 282429536482 + 2^8*3^23*m by ring]
    exact arm hp d160.1 d160.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 131 mod 256` of height 42: 2 parents link the two labels. -/
theorem cls19 (k m : ℕ) (h : 46 + 162*k = 2^42*(131 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(131 + 256*m)) ↔ P (1 + 2^46*(131 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*131 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (144524489372 + 3^24*m) ↔ P (16058276597 + 3^22*m) :=
    link hp 40510131534091 43 2 hsrc (Or.inr (Or.inl (by norm_num))) d161 d162 (by norm_num) below
  have e2 : P (16058276597 + 3^22*m) ↔ P (1300720404341 + 3^26*m) :=
    link hp 922871434052116 38 8 hsrc (Or.inl (by norm_num)) d163 d164 (by norm_num) below
  have L10 := lab_even hp 21 (131 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(131 + 256*m)) ↔ P (144524489372 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(131 + 256*m) = 1370306269594 + 2^8*3^21*m by ring]
    exact arm hp d165.1 d165.2 (by norm_num)
  have L20 := lab_even hp 23 (131 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(131 + 256*m)) ↔ P (1300720404341 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(131 + 256*m) = 12332756426338 + 2^8*3^23*m by ring]
    exact arm hp d166.1 d166.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2)).trans L2.symm)

/-- The class `n = 19 mod 256` of height 42: 3 parents link the two labels. -/
theorem cls20 (k m : ℕ) (h : 46 + 162*k = 2^42*(19 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(19 + 256*m)) ↔ P (1 + 2^46*(19 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*19 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (5093660820055 + 3^29*m) ↔ P (62884701485 + 3^25*m) :=
    link hp 94008244174939 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d167 d168 (by norm_num) below
  have e2 : P (137528842141484 + 3^32*m) ↔ P (5093660820055 + 3^29*m) :=
    link hp 89234388025426 39 7 hsrc (Or.inr (Or.inr (by norm_num))) d169 d170 (by norm_num) below
  have e3 : P (137528842141484 + 3^32*m) ↔ P (565962313340 + 3^27*m) :=
    link hp 95290823540827 28 14 hsrc (Or.inr (Or.inl (by norm_num))) d171 d172 (by norm_num) below
  have L10 := lab_even hp 21 (19 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(19 + 256*m)) ↔ P (62884701485 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(19 + 256*m) = 198746710858 + 2^8*3^21*m by ring]
    exact arm hp d173.1 d173.2 (by norm_num)
  have L20 := lab_even hp 23 (19 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(19 + 256*m)) ↔ P (565962313340 + 3^27*m) := by
    rw [L20, show 1 + 3^23*(19 + 256*m) = 1788720397714 + 2^8*3^23*m by ring]
    exact arm hp d174.1 d174.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 147 mod 256` of height 42: 1 parents link the two labels. -/
theorem cls21 (k m : ℕ) (h : 46 + 162*k = 2^42*(147 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(147 + 256*m)) ↔ P (1 + 2^46*(147 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*147 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (162176335402 + 3^24*m) ↔ P (13136283167501 + 3^28*m) :=
    link hp 983000074420468 30 13 hsrc (Or.inl (by norm_num)) d175 d176 (by norm_num) below
  have L10 := lab_even hp 21 (147 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(147 + 256*m)) ↔ P (162176335402 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(147 + 256*m) = 1537671920842 + 2^8*3^21*m by ring]
    exact arm hp d177.1 d177.2 (by norm_num)
  have L20 := lab_even hp 23 (147 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(147 + 256*m)) ↔ P (13136283167501 + 3^28*m) := by
    rw [L20, show 1 + 3^23*(147 + 256*m) = 13839047287570 + 2^8*3^23*m by ring]
    exact arm hp d178.1 d178.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 83 mod 256` of height 42: 3 parents link the two labels. -/
theorem cls22 (k m : ℕ) (h : 46 + 162*k = 2^42*(83 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(83 + 256*m)) ↔ P (1 + 2^46*(83 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*83 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (91568951282 + 3^24*m) ↔ P (30522983761 + 3^23*m) :=
    link hp 308000694732139 45 3 hsrc (Or.inr (Or.inl (by norm_num))) d179 d180 (by norm_num) below
  have e2 : P (30522983761 + 3^23*m) ↔ P (66753765483842 + 3^30*m) :=
    link hp 584720068903156 38 8 hsrc (Or.inl (by norm_num)) d181 d182 (by norm_num) below
  have e3 : P (22251255161282 + 3^29*m) ↔ P (66753765483842 + 3^30*m) :=
    link hp 526842275217643 22 18 hsrc (Or.inr (Or.inl (by norm_num))) d183 d184 (by norm_num) below
  have L10 := lab_even hp 21 (83 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(83 + 256*m)) ↔ P (91568951282 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(83 + 256*m) = 868209315850 + 2^8*3^21*m by ring]
    exact arm hp d185.1 d185.2 (by norm_num)
  have L20 := lab_even hp 23 (83 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(83 + 256*m)) ↔ P (22251255161282 + 3^29*m) := by
    rw [L20, show 1 + 3^23*(83 + 256*m) = 7813883842642 + 2^8*3^23*m by ring]
    exact arm hp d186.1 d186.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 211 mod 256` of height 42: 4 parents link the two labels. -/
theorem cls23 (k m : ℕ) (h : 46 + 162*k = 2^42*(211 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(211 + 256*m)) ↔ P (1 + 2^46*(211 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*211 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1527293983780472 + 3^32*m) ↔ P (77594573174 + 3^23*m) :=
    link hp 587242288447579 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d187 d188 (by norm_num) below
  have e2 : P (56566443843722 + 3^29*m) ↔ P (1527293983780472 + 3^32*m) :=
    link hp 1486457042632939 38 8 hsrc (Or.inr (Or.inl (by norm_num))) d189 d190 (by norm_num) below
  have e3 : P (509097994593500 + 3^31*m) ↔ P (56566443843722 + 3^29*m) :=
    link hp 495485680877650 38 7 hsrc (Or.inr (Or.inr (by norm_num))) d191 d192 (by norm_num) below
  have e4 : P (18855481281241 + 3^28*m) ↔ P (509097994593500 + 3^31*m) :=
    link hp 1339321928564971 22 18 hsrc (Or.inr (Or.inl (by norm_num))) d193 d194 (by norm_num) below
  have L10 := lab_even hp 21 (211 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(211 + 256*m)) ↔ P (77594573174 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(211 + 256*m) = 2207134525834 + 2^8*3^21*m by ring]
    exact arm hp d195.1 d195.2 (by norm_num)
  have L20 := lab_even hp 23 (211 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(211 + 256*m)) ↔ P (18855481281241 + 3^28*m) := by
    rw [L20, show 1 + 3^23*(211 + 256*m) = 19864210732498 + 2^8*3^23*m by ring]
    exact arm hp d196.1 d196.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 243 mod 256` of height 42: 3 parents link the two labels. -/
theorem cls24 (k m : ℕ) (h : 46 + 162*k = 2^42*(243 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(243 + 256*m)) ↔ P (1 + 2^46*(243 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*243 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (268087411583 + 3^24*m) ↔ P (9929163392 + 3^21*m) :=
    link hp 37572373903627 42 2 hsrc (Or.inr (Or.inl (by norm_num))) d197 d198 (by norm_num) below
  have e2 : P (9929163392 + 3^21*m) ↔ P (195435723043010 + 3^30*m) :=
    link hp 1202315964973300 47 2 hsrc (Or.inl (by norm_num)) d199 d200 (by norm_num) below
  have e3 : P (195435723043010 + 3^30*m) ↔ P (7238360112704 + 3^27*m) :=
    link hp 406239826673746 28 13 hsrc (Or.inr (Or.inr (by norm_num))) d201 d202 (by norm_num) below
  have L10 := lab_even hp 21 (243 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(243 + 256*m)) ↔ P (268087411583 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(243 + 256*m) = 2541865828330 + 2^8*3^21*m by ring]
    exact arm hp d203.1 d203.2 (by norm_num)
  have L20 := lab_even hp 23 (243 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(243 + 256*m)) ↔ P (7238360112704 + 3^27*m) := by
    rw [L20, show 1 + 3^23*(243 + 256*m) = 22876792454962 + 2^8*3^23*m by ring]
    exact arm hp d204.1 d204.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 23 mod 256` of height 42: 3 parents link the two labels. -/
theorem cls25 (k m : ℕ) (h : 46 + 162*k = 2^42*(23 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(23 + 256*m)) ↔ P (1 + 2^46*(23 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^46*23 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (18498031399144 + 3^30*m) ↔ P (76123586006 + 3^25*m) :=
    link hp 113799453474907 47 2 hsrc (Or.inr (Or.inl (by norm_num))) d205 d206 (by norm_num) below
  have e2 : P (166482282592300 + 3^32*m) ↔ P (18498031399144 + 3^30*m) :=
    link hp 102535155155026 31 12 hsrc (Or.inr (Or.inr (by norm_num))) d207 d208 (by norm_num) below
  have e3 : P (166482282592300 + 3^32*m) ↔ P (2055336822128 + 3^28*m) :=
    link hp 109494328283227 20 19 hsrc (Or.inr (Or.inl (by norm_num))) d209 d210 (by norm_num) below
  have L10 := lab_even hp 21 (23 + 256*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(23 + 256*m)) ↔ P (76123586006 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(23 + 256*m) = 240588123670 + 2^8*3^21*m by ring]
    exact arm hp d211.1 d211.2 (by norm_num)
  have L20 := lab_even hp 23 (23 + 256*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(23 + 256*m)) ↔ P (2055336822128 + 3^28*m) := by
    rw [L20, show 1 + 3^23*(23 + 256*m) = 2165293113022 + 2^8*3^23*m by ring]
    exact arm hp d212.1 d212.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 115 mod 512` of height 42: 3 parents link the two labels. -/
theorem cls26 (k m : ℕ) (h : 46 + 162*k = 2^42*(115 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(115 + 512*m)) ↔ P (1 + 2^46*(115 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^46*115 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (21145440557 + 3^23*m) ↔ P (138735235493110 + 3^31*m) :=
    link hp 683567701031179 34 11 hsrc (Or.inr (Or.inl (by norm_num))) d213 d214 (by norm_num) below
  have e2 : P (5138342055314 + 3^28*m) ↔ P (138735235493110 + 3^31*m) :=
    link hp 240045722172820 42 5 hsrc (Or.inl (by norm_num)) d215 d216 (by norm_num) below
  have e3 : P (570926895035 + 3^26*m) ↔ P (5138342055314 + 3^28*m) :=
    link hp 10826465565106 9 23 hsrc (Or.inr (Or.inr (by norm_num))) d217 d218 (by norm_num) below
  have L10 := lab_even hp 21 (115 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(115 + 512*m)) ↔ P (21145440557 + 3^23*m) := by
    rw [L10, show 1 + 3^21*(115 + 512*m) = 1202940618346 + 2^9*3^21*m by ring]
    exact arm hp d219.1 d219.2 (by norm_num)
  have L20 := lab_even hp 23 (115 + 512*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(115 + 512*m)) ↔ P (570926895035 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(115 + 512*m) = 10826465565106 + 2^9*3^23*m by ring]
    exact arm hp d217.1 d217.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 371 mod 512` of height 42: 2 parents link the two labels. -/
theorem cls27 (k m : ℕ) (h : 46 + 162*k = 2^42*(371 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(371 + 512*m)) ↔ P (1 + 2^46*(371 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^46*371 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1841859809201 + 3^26*m) ↔ P (204651089912 + 3^24*m) :=
    link hp 653407064949259 37 8 hsrc (Or.inr (Or.inl (by norm_num))) d220 d221 (by norm_num) below
  have e2 : P (1841859809201 + 3^26*m) ↔ P (5525579427599 + 3^27*m) :=
    link hp 1653936633151732 32 12 hsrc (Or.inl (by norm_num)) d222 d223 (by norm_num) below
  have L10 := lab_even hp 21 (371 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(371 + 512*m)) ↔ P (204651089912 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(371 + 512*m) = 3880791038314 + 2^9*3^21*m by ring]
    exact arm hp d224.1 d224.2 (by norm_num)
  have L20 := lab_even hp 23 (371 + 512*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(371 + 512*m)) ↔ P (5525579427599 + 3^27*m) := by
    rw [L20, show 1 + 3^23*(371 + 512*m) = 34927119344818 + 2^9*3^23*m by ring]
    exact arm hp d225.1 d225.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 151 mod 512` of height 42: 6 parents link the two labels. -/
theorem cls28 (k m : ℕ) (h : 46 + 162*k = 2^42*(151 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(151 + 512*m)) ↔ P (1 + 2^46*(151 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^46*151 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (60721798723237 + 3^30*m) ↔ P (249883945364 + 3^25*m) :=
    link hp 560338613305435 46 3 hsrc (Or.inr (Or.inl (by norm_num))) d226 d227 (by norm_num) below
  have e2 : P (60721798723235 + 3^30*m) ↔ P (60721798723237 + 3^30*m) :=
    link hp 673165583843419 32 12 hsrc (Or.inr (Or.inl (by norm_num))) d228 d229 (by norm_num) below
  have e3 : P (182165396169698 + 3^31*m) ↔ P (60721798723235 + 3^30*m) :=
    link hp 958472091058267 23 18 hsrc (Or.inr (Or.inl (by norm_num))) d230 d231 (by norm_num) below
  have e4 : P (546496188509096 + 3^32*m) ↔ P (182165396169698 + 3^31*m) :=
    link hp 909799680184219 15 23 hsrc (Or.inr (Or.inl (by norm_num))) d232 d233 (by norm_num) below
  have e5 : P (4918465696581866 + 3^34*m) ↔ P (546496188509096 + 3^32*m) :=
    link hp 840507919958098 45 4 hsrc (Or.inr (Or.inr (by norm_num))) d234 d235 (by norm_num) below
  have e6 : P (4918465696581866 + 3^34*m) ↔ P (20240599574413 + 3^29*m) :=
    link hp 897554111791195 34 11 hsrc (Or.inr (Or.inl (by norm_num))) d236 d237 (by norm_num) below
  have L10 := lab_even hp 21 (151 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(151 + 512*m)) ↔ P (249883945364 + 3^25*m) := by
    rw [L10, show 1 + 3^21*(151 + 512*m) = 1579513333654 + 2^9*3^21*m by ring]
    exact arm hp d238.1 d238.2 (by norm_num)
  have L20 := lab_even hp 23 (151 + 512*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(151 + 512*m)) ↔ P (20240599574413 + 3^29*m) := by
    rw [L20, show 1 + 3^23*(151 + 512*m) = 14215620002878 + 2^9*3^23*m by ring]
    exact arm hp d239.1 d239.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 407 mod 512` of height 42: 3 parents link the two labels. -/
theorem cls29 (k m : ℕ) (h : 46 + 162*k = 2^42*(407 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(407 + 512*m)) ↔ P (1 + 2^46*(407 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^46*407 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (18185262752285 + 3^28*m) ↔ P (224509416695 + 3^24*m) :=
    link hp 566368747387147 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d240 d241 (by norm_num) below
  have e2 : P (1473006282935084 + 3^32*m) ↔ P (18185262752285 + 3^28*m) :=
    link hp 1148191732334683 25 16 hsrc (Or.inr (Or.inl (by norm_num))) d242 d243 (by norm_num) below
  have e3 : P (1473006282935084 + 3^32*m) ↔ P (163667364770564 + 3^30*m) :=
    link hp 3020633319407851 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d244 d245 (by norm_num) below
  have L10 := lab_even hp 21 (407 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(407 + 512*m)) ↔ P (224509416695 + 3^24*m) := by
    rw [L10, show 1 + 3^21*(407 + 512*m) = 4257363753622 + 2^9*3^21*m by ring]
    exact arm hp d246.1 d246.2 (by norm_num)
  have L20 := lab_even hp 23 (407 + 512*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(407 + 512*m)) ↔ P (163667364770564 + 3^30*m) := by
    rw [L20, show 1 + 3^23*(407 + 512*m) = 38316273782590 + 2^9*3^23*m by ring]
    exact arm hp d247.1 d247.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 375 mod 512` of height 42: 5 parents link the two labels. -/
theorem cls30 (k m : ℕ) (h : 46 + 162*k = 2^42*(375 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(375 + 512*m)) ↔ P (1 + 2^46*(375 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^46*375 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1357192521131789 + 3^32*m) ↔ P (16755463223864 + 3^28*m) :=
    link hp 1855425871872091 48 2 hsrc (Or.inr (Or.inl (by norm_num))) d248 d249 (by norm_num) below
  have e2 : P (1357192521131789 + 3^32*m) ↔ P (150799169014645 + 3^30*m) :=
    link hp 1880739938304091 29 14 hsrc (Or.inr (Or.inl (by norm_num))) d250 d251 (by norm_num) below
  have e3 : P (452397507043936 + 3^31*m) ↔ P (150799169014645 + 3^30*m) :=
    link hp 1338925209984082 19 20 hsrc (Or.inr (Or.inr (by norm_num))) d252 d253 (by norm_num) below
  have e4 : P (12214732690186285 + 3^34*m) ↔ P (452397507043936 + 3^31*m) :=
    link hp 1320903770112082 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d254 d255 (by norm_num) below
  have e5 : P (12214732690186285 + 3^34*m) ↔ P (150799169014649 + 3^30*m) :=
    link hp 1410554953728091 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d256 d257 (by norm_num) below
  have L10 := lab_even hp 21 (375 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(375 + 512*m)) ↔ P (16755463223864 + 3^28*m) := by
    rw [L10, show 1 + 3^21*(375 + 512*m) = 3922632451126 + 2^9*3^21*m by ring]
    exact arm hp d258.1 d258.2 (by norm_num)
  have L20 := lab_even hp 23 (375 + 512*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(375 + 512*m)) ↔ P (150799169014649 + 3^30*m) := by
    rw [L20, show 1 + 3^23*(375 + 512*m) = 35303692060126 + 2^9*3^23*m by ring]
    exact arm hp d259.1 d259.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 247 mod 512` of height 42: 3 parents link the two labels. -/
theorem cls31 (k m : ℕ) (h : 46 + 162*k = 2^42*(247 + 512*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(247 + 512*m)) ↔ P (1 + 2^46*(247 + 512*m)) := by
  have hsrc : 736 + 2592*k = 2^46*247 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (893937473918881 + 3^32*m) ↔ P (3678755036708 + 3^27*m) :=
    link hp 687435285528667 44 4 hsrc (Or.inr (Or.inl (by norm_num))) d260 d261 (by norm_num) below
  have e2 : P (297979157972963 + 3^31*m) ↔ P (893937473918881 + 3^32*m) :=
    link hp 1740070566494443 39 8 hsrc (Or.inr (Or.inl (by norm_num))) d262 d263 (by norm_num) below
  have e3 : P (297979157972963 + 3^31*m) ↔ P (33108795330329 + 3^29*m) :=
    link hp 661429053732187 17 21 hsrc (Or.inr (Or.inl (by norm_num))) d264 d265 (by norm_num) below
  have L10 := lab_even hp 21 (247 + 512*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(247 + 512*m)) ↔ P (3678755036708 + 3^27*m) := by
    rw [L10, show 1 + 3^21*(247 + 512*m) = 2583707241142 + 2^9*3^21*m by ring]
    exact arm hp d266.1 d266.2 (by norm_num)
  have L20 := lab_even hp 23 (247 + 512*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(247 + 512*m)) ↔ P (33108795330329 + 3^29*m) := by
    rw [L20, show 1 + 3^23*(247 + 512*m) = 23253365170270 + 2^9*3^23*m by ring]
    exact arm hp d267.1 d267.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 631 mod 1024` of height 42: 3 parents link the two labels. -/
theorem cls32 (k m : ℕ) (h : 46 + 162*k = 2^42*(631 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(631 + 1024*m)) ↔ P (1 + 2^46*(631 + 1024*m)) := by
  have hsrc : 736 + 2592*k = 2^46*631 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (4698976575224 + 3^27*m) ↔ P (14096929725668 + 3^28*m) :=
    link hp 52803862968754 13 21 hsrc (Or.inr (Or.inr (by norm_num))) d268 d269 (by norm_num) below
  have e2 : P (14096929725668 + 3^28*m) ↔ P (380617102592960 + 3^31*m) :=
    link hp 4746987604279540 29 15 hsrc (Or.inl (by norm_num)) d270 d271 (by norm_num) below
  have e3 : P (126872367530987 + 3^30*m) ↔ P (380617102592960 + 3^31*m) :=
    link hp 4505929639999723 21 20 hsrc (Or.inr (Or.inl (by norm_num))) d272 d273 (by norm_num) below
  have L10 := lab_even hp 21 (631 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(631 + 1024*m)) ↔ P (4698976575224 + 3^27*m) := by
    rw [L10, show 1 + 3^21*(631 + 1024*m) = 6600482871094 + 2^10*3^21*m by ring]
    exact arm hp d274.1 d274.2 (by norm_num)
  have L20 := lab_even hp 23 (631 + 1024*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(631 + 1024*m)) ↔ P (126872367530987 + 3^30*m) := by
    rw [L20, show 1 + 3^23*(631 + 1024*m) = 59404345839838 + 2^10*3^23*m by ring]
    exact arm hp d275.1 d275.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 503 mod 1024` of height 42: 4 parents link the two labels. -/
theorem cls33 (k m : ℕ) (h : 46 + 162*k = 2^42*(503 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(503 + 1024*m)) ↔ P (1 + 2^46*(503 + 1024*m)) := by
  have hsrc : 736 + 2592*k = 2^46*503 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (101135976019154 + 3^30*m) ↔ P (3745776889601 + 3^27*m) :=
    link hp 1866558427103323 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d276 d277 (by norm_num) below
  have e2 : P (910223784172385 + 3^32*m) ↔ P (101135976019154 + 3^30*m) :=
    link hp 1795945014991954 20 20 hsrc (Or.inr (Or.inr (by norm_num))) d278 d279 (by norm_num) below
  have e3 : P (8192014057551464 + 3^34*m) ↔ P (910223784172385 + 3^32*m) :=
    link hp 1771772256976978 39 8 hsrc (Or.inr (Or.inr (by norm_num))) d280 d281 (by norm_num) below
  have e4 : P (8192014057551464 + 3^34*m) ↔ P (11237330668795 + 3^28*m) :=
    link hp 1892024377933915 28 15 hsrc (Or.inr (Or.inl (by norm_num))) d282 d283 (by norm_num) below
  have L10 := lab_even hp 21 (503 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(503 + 1024*m)) ↔ P (3745776889601 + 3^27*m) := by
    rw [L10, show 1 + 3^21*(503 + 1024*m) = 5261557661110 + 2^10*3^21*m by ring]
    exact arm hp d284.1 d284.2 (by norm_num)
  have L20 := lab_even hp 23 (503 + 1024*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(503 + 1024*m)) ↔ P (11237330668795 + 3^28*m) := by
    rw [L20, show 1 + 3^23*(503 + 1024*m) = 47354018949982 + 2^10*3^23*m by ring]
    exact arm hp d285.1 d285.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

/-- The class `n = 1015 mod 1024` of height 42: 2 parents link the two labels. -/
theorem cls34 (k m : ℕ) (h : 46 + 162*k = 2^42*(1015 + 1024*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(1015 + 1024*m)) ↔ P (1 + 2^46*(1015 + 1024*m)) := by
  have hsrc : 736 + 2592*k = 2^46*1015 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (612244626199436 + 3^31*m) ↔ P (2519525210698 + 3^26*m) :=
    link hp 3766514519900251 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d286 d287 (by norm_num) below
  have e2 : P (612244626199436 + 3^31*m) ↔ P (68027180688827 + 3^29*m) :=
    link hp 3624024235023451 20 20 hsrc (Or.inr (Or.inl (by norm_num))) d288 d289 (by norm_num) below
  have L10 := lab_even hp 21 (1015 + 1024*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(1015 + 1024*m)) ↔ P (2519525210698 + 3^26*m) := by
    rw [L10, show 1 + 3^21*(1015 + 1024*m) = 10617258501046 + 2^10*3^21*m by ring]
    exact arm hp d290.1 d290.2 (by norm_num)
  have L20 := lab_even hp 23 (1015 + 1024*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(1015 + 1024*m)) ↔ P (68027180688827 + 3^29*m) := by
    rw [L20, show 1 + 3^23*(1015 + 1024*m) = 95555326509406 + 2^10*3^23*m by ring]
    exact arm hp d291.1 d291.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 119 mod 2048` of height 42: 5 parents link the two labels. -/
theorem cls35 (k m : ℕ) (h : 46 + 162*k = 2^42*(119 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(119 + 2048*m)) ↔ P (1 + 2^46*(119 + 2048*m)) := by
  have hsrc : 736 + 2592*k = 2^46*119 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (969035460088205 + 3^34*m) ↔ P (1329266749096 + 3^28*m) :=
    link hp 588788476674139 50 2 hsrc (Or.inr (Or.inl (by norm_num))) d292 d293 (by norm_num) below
  have e2 : P (323011820029403 + 3^33*m) ↔ P (969035460088205 + 3^34*m) :=
    link hp 530507976671314 34 12 hsrc (Or.inr (Or.inr (by norm_num))) d294 d295 (by norm_num) below
  have e3 : P (11963400741830 + 3^30*m) ↔ P (323011820029403 + 3^33*m) :=
    link hp 503568118480978 26 17 hsrc (Or.inr (Or.inr (by norm_num))) d296 d297 (by norm_num) below
  have e4 : P (969035460088220 + 3^34*m) ↔ P (11963400741830 + 3^30*m) :=
    link hp 496790277193810 45 5 hsrc (Or.inr (Or.inr (by norm_num))) d298 d299 (by norm_num) below
  have e5 : P (969035460088220 + 3^34*m) ↔ P (3987800247277 + 3^29*m) :=
    link hp 530507976671323 34 12 hsrc (Or.inr (Or.inl (by norm_num))) d300 d301 (by norm_num) below
  have L10 := lab_even hp 21 (119 + 2048*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(119 + 2048*m)) ↔ P (1329266749096 + 3^28*m) := by
    rw [L10, show 1 + 3^21*(119 + 2048*m) = 1244782031158 + 2^11*3^21*m by ring]
    exact arm hp d302.1 d302.2 (by norm_num)
  have L20 := lab_even hp 23 (119 + 2048*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(119 + 2048*m)) ↔ P (3987800247277 + 3^29*m) := by
    rw [L20, show 1 + 3^23*(119 + 2048*m) = 11203038280414 + 2^11*3^23*m by ring]
    exact arm hp d303.1 d303.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5))))).trans L2.symm)

/-- The class `n = 1143 mod 2048` of height 42: 6 parents link the two labels. -/
theorem cls36 (k m : ℕ) (h : 46 + 162*k = 2^42*(1143 + 2048*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^42*(1143 + 2048*m)) ↔ P (1 + 2^46*(1143 + 2048*m)) := by
  have hsrc : 736 + 2592*k = 2^46*1143 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (38302988929730 + 3^29*m) ↔ P (1418629219622 + 3^26*m) :=
    link hp 318471962886235 30 12 hsrc (Or.inr (Or.inl (by norm_num))) d304 d305 (by norm_num) below
  have e2 : P (12767662976573 + 3^28*m) ↔ P (1418629219622 + 3^26*m) :=
    link hp 1590563828660491 45 4 hsrc (Or.inr (Or.inl (by norm_num))) d306 d307 (by norm_num) below
  have e3 : P (12767662976573 + 3^28*m) ↔ P (344726900367461 + 3^31*m) :=
    link hp 2582535681582292 14 24 hsrc (Or.inl (by norm_num)) d308 d309 (by norm_num) below
  have e4 : P (344726900367461 + 3^31*m) ↔ P (38302988929718 + 3^29*m) :=
    link hp 7157537228980306 44 6 hsrc (Or.inr (Or.inr (by norm_num))) d310 d311 (by norm_num) below
  have e5 : P (1034180701102385 + 3^32*m) ↔ P (38302988929718 + 3^29*m) :=
    link hp 7255189404500059 25 18 hsrc (Or.inr (Or.inl (by norm_num))) d312 d313 (by norm_num) below
  have e6 : P (1034180701102385 + 3^32*m) ↔ P (114908966789156 + 3^30*m) :=
    link hp 6794068541571163 36 11 hsrc (Or.inr (Or.inl (by norm_num))) d314 d315 (by norm_num) below
  have L10 := lab_even hp 21 (1143 + 2048*m)
  rw [show 2*21 = 42 by norm_num] at L10
  have L1 : P (1 + 2^42*(1143 + 2048*m)) ↔ P (38302988929730 + 3^29*m) := by
    rw [L10, show 1 + 3^21*(1143 + 2048*m) = 11956183711030 + 2^11*3^21*m by ring]
    exact arm hp d316.1 d316.2 (by norm_num)
  have L20 := lab_even hp 23 (1143 + 2048*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(1143 + 2048*m)) ↔ P (114908966789156 + 3^30*m) := by
    rw [L20, show 1 + 3^23*(1143 + 2048*m) = 107605653399262 + 2^11*3^23*m by ring]
    exact arm hp d317.1 d317.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 42, every physical cofactor.** -/
theorem q314_a42 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^42*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 42 n h]
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by clear h below hp; omega) with h1 | h1
  · rcases (show n % 8 = 1 ∨ n % 8 = 5 by clear h below hp; omega) with h2 | h2
    · rcases (show n % 16 = 1 ∨ n % 16 = 9 by clear h below hp; omega) with h3 | h3
      · rcases (show n % 32 = 1 ∨ n % 32 = 17 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 1 ∨ n % 64 = 33 by clear h below hp; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls7 hp k m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 33 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls8 hp k m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 17 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls3 hp k m h below
      · rcases (show n % 32 = 9 ∨ n % 32 = 25 by clear h below hp; omega) with h4 | h4
        · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls4 hp k m h below
        · rcases (show n % 64 = 25 ∨ n % 64 = 57 by clear h below hp; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 25 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls9 hp k m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 57 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls10 hp k m h below
    · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 8*m := ⟨n/8, by clear h below hp; omega⟩
      exact cls1 hp k m h below
  · rcases (show n % 8 = 3 ∨ n % 8 = 7 by clear h below hp; omega) with h2 | h2
    · rcases (show n % 16 = 3 ∨ n % 16 = 11 by clear h below hp; omega) with h3 | h3
      · rcases (show n % 32 = 3 ∨ n % 32 = 19 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 3 ∨ n % 64 = 35 by clear h below hp; omega) with h5 | h5
          · rcases (show n % 128 = 3 ∨ n % 128 = 67 by clear h below hp; omega) with h6 | h6
            · rcases (show n % 256 = 3 ∨ n % 256 = 131 by clear h below hp; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls18 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 131 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls19 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 67 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls14 hp k m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 35 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls11 hp k m h below
        · rcases (show n % 64 = 19 ∨ n % 64 = 51 by clear h below hp; omega) with h5 | h5
          · rcases (show n % 128 = 19 ∨ n % 128 = 83 by clear h below hp; omega) with h6 | h6
            · rcases (show n % 256 = 19 ∨ n % 256 = 147 by clear h below hp; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls20 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 147 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls21 hp k m h below
            · rcases (show n % 256 = 83 ∨ n % 256 = 211 by clear h below hp; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 83 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls22 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 211 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls23 hp k m h below
          · rcases (show n % 128 = 51 ∨ n % 128 = 115 by clear h below hp; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 51 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls15 hp k m h below
            · rcases (show n % 256 = 115 ∨ n % 256 = 243 by clear h below hp; omega) with h7 | h7
              · rcases (show n % 512 = 115 ∨ n % 512 = 371 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 115 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls26 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 371 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls27 hp k m h below
              · obtain ⟨m, rfl⟩ : ∃ m, n = 243 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls24 hp k m h below
      · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 16*m := ⟨n/16, by clear h below hp; omega⟩
        exact cls2 hp k m h below
    · rcases (show n % 16 = 7 ∨ n % 16 = 15 by clear h below hp; omega) with h3 | h3
      · rcases (show n % 32 = 7 ∨ n % 32 = 23 by clear h below hp; omega) with h4 | h4
        · rcases (show n % 64 = 7 ∨ n % 64 = 39 by clear h below hp; omega) with h5 | h5
          · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls12 hp k m h below
          · obtain ⟨m, rfl⟩ : ∃ m, n = 39 + 64*m := ⟨n/64, by clear h below hp; omega⟩
            exact cls13 hp k m h below
        · rcases (show n % 64 = 23 ∨ n % 64 = 55 by clear h below hp; omega) with h5 | h5
          · rcases (show n % 128 = 23 ∨ n % 128 = 87 by clear h below hp; omega) with h6 | h6
            · rcases (show n % 256 = 23 ∨ n % 256 = 151 by clear h below hp; omega) with h7 | h7
              · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + 256*m := ⟨n/256, by clear h below hp; omega⟩
                exact cls25 hp k m h below
              · rcases (show n % 512 = 151 ∨ n % 512 = 407 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 151 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls28 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 407 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls29 hp k m h below
            · obtain ⟨m, rfl⟩ : ∃ m, n = 87 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls16 hp k m h below
          · rcases (show n % 128 = 55 ∨ n % 128 = 119 by clear h below hp; omega) with h6 | h6
            · obtain ⟨m, rfl⟩ : ∃ m, n = 55 + 128*m := ⟨n/128, by clear h below hp; omega⟩
              exact cls17 hp k m h below
            · rcases (show n % 256 = 119 ∨ n % 256 = 247 by clear h below hp; omega) with h7 | h7
              · rcases (show n % 512 = 119 ∨ n % 512 = 375 by clear h below hp; omega) with h8 | h8
                · rcases (show n % 1024 = 119 ∨ n % 1024 = 631 by clear h below hp; omega) with h9 | h9
                  · rcases (show n % 2048 = 119 ∨ n % 2048 = 1143 by clear h below hp; omega) with h10 | h10
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 119 + 2048*m := ⟨n/2048, by clear h below hp; omega⟩
                      exact cls35 hp k m h below
                    · obtain ⟨m, rfl⟩ : ∃ m, n = 1143 + 2048*m := ⟨n/2048, by clear h below hp; omega⟩
                      exact cls36 hp k m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 631 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls32 hp k m h below
                · obtain ⟨m, rfl⟩ : ∃ m, n = 375 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls30 hp k m h below
              · rcases (show n % 512 = 247 ∨ n % 512 = 503 by clear h below hp; omega) with h8 | h8
                · obtain ⟨m, rfl⟩ : ∃ m, n = 247 + 512*m := ⟨n/512, by clear h below hp; omega⟩
                  exact cls31 hp k m h below
                · rcases (show n % 1024 = 503 ∨ n % 1024 = 1015 by clear h below hp; omega) with h9 | h9
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 503 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls33 hp k m h below
                  · obtain ⟨m, rfl⟩ : ∃ m, n = 1015 + 1024*m := ⟨n/1024, by clear h below hp; omega⟩
                    exact cls34 hp k m h below
      · rcases (show n % 32 = 15 ∨ n % 32 = 31 by clear h below hp; omega) with h4 | h4
        · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls5 hp k m h below
        · obtain ⟨m, rfl⟩ : ∃ m, n = 31 + 32*m := ⟨n/32, by clear h below hp; omega⟩
          exact cls6 hp k m h below

end CollatzConjecture.ThreeSplit314A42
