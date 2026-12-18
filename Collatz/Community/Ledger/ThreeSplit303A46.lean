import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 46, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `46` as
`X_45(n) ↔ X_47(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 14 dyadic classes `n = r mod 2^t` below, which partition them.
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^46 r`
(or `9c ≤ 1 + 2^50 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_303_46_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A46
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `190` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[21] 3761479876699 = 77209174537406 ∧ oddc 21 3761479876699 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[44] 178120883700530 = 11767897354 ∧ oddc 44 178120883700530 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d100 : shortcutStep^[34] 7275537965777714 = 675183110650 ∧ oddc 34 7275537965777714 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d101 : shortcutStep^[6] 4801302120179 = 2025549331951 ∧ oddc 6 4801302120179 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d102 : shortcutStep^[6] 14403906360533 = 675183110650 ∧ oddc 6 14403906360533 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d103 : shortcutStep^[6] 345191655700 = 16180858861 ∧ oddc 6 345191655700 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d104 : shortcutStep^[6] 3106724901299 = 1310649567736 ∧ oddc 6 3106724901299 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d105 : shortcutStep^[31] 196154209861876 = 16180858861 ∧ oddc 31 196154209861876 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d106 : shortcutStep^[31] 1765387888756883 = 11795846109605 ∧ oddc 31 1765387888756883 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d107 : shortcutStep^[31] 65384736620626 = 955463534878004 ∧ oddc 31 65384736620626 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d108 : shortcutStep^[31] 588462629585633 = 11795846109605 ∧ oddc 31 588462629585633 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d109 : shortcutStep^[20] 69822470209627 = 955463534878004 ∧ oddc 20 69822470209627 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[28] 17832200896594 = 77209174535870 ∧ oddc 28 17832200896594 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d110 : shortcutStep^[20] 628402231886642 = 1310649567734 ∧ oddc 20 628402231886642 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d111 : shortcutStep^[6] 1035574967099 = 1310649567736 ∧ oddc 6 1035574967099 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d112 : shortcutStep^[6] 3106724901293 = 1310649567734 ∧ oddc 6 3106724901293 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d113 : shortcutStep^[6] 1349385563188 = 189757344824 ∧ oddc 6 1349385563188 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d114 : shortcutStep^[6] 12144470068691 = 15370344930689 ∧ oddc 6 12144470068691 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d115 : shortcutStep^[44] 319133249962516 = 7028049809 ∧ oddc 44 319133249962516 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d116 : shortcutStep^[44] 2872199249662643 = 189757344824 ∧ oddc 44 2872199249662643 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d117 : shortcutStep^[37] 7479685544203 = 7028049809 ∧ oddc 37 7479685544203 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d118 : shortcutStep^[37] 67317169897826 = 63252448262 ∧ oddc 37 67317169897826 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d119 : shortcutStep^[34] 103884521428 = 1707816103409 ∧ oddc 34 103884521428 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[28] 160489808069345 = 8578797170651 ∧ oddc 28 160489808069345 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d120 : shortcutStep^[34] 934960692851 = 63252448262 ∧ oddc 34 934960692851 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d121 : shortcutStep^[6] 4048156689563 = 15370344930689 ∧ oddc 6 4048156689563 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d122 : shortcutStep^[6] 12144470068685 = 1707816103409 ∧ oddc 6 12144470068685 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d123 : shortcutStep^[36] 147941222253076 = 30890730554 ∧ oddc 36 147941222253076 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d124 : shortcutStep^[36] 1331471000277683 = 834049724924 ∧ oddc 36 1331471000277683 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d125 : shortcutStep^[47] 138538465097851 = 30890730554 ∧ oddc 47 138538465097851 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d126 : shortcutStep^[47] 1246846185880658 = 834049724909 ∧ oddc 47 1246846185880658 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d127 : shortcutStep^[42] 116891829926155 = 834049724921 ∧ oddc 42 116891829926155 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d128 : shortcutStep^[42] 1052026469335394 = 834049724909 ∧ oddc 42 1052026469335394 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d129 : shortcutStep^[25] 157982154817627 = 22519342572866 ∧ oddc 25 157982154817627 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[17] 19042491875419 = 77209174535870 ∧ oddc 17 19042491875419 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d130 : shortcutStep^[25] 1421839393358642 = 834049724921 ∧ oddc 25 1421839393358642 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d131 : shortcutStep^[28] 140428582060114 = 1824066748402159 ∧ oddc 28 140428582060114 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d132 : shortcutStep^[28] 1263857238541025 = 22519342572866 ∧ oddc 28 1263857238541025 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d133 : shortcutStep^[47] 138538465099858 = 1824066748402186 ∧ oddc 47 138538465099858 = 32 := by decide
set_option maxRecDepth 8000 in
theorem d134 : shortcutStep^[47] 1246846185898721 = 1824066748402159 ∧ oddc 47 1246846185898721 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d135 : shortcutStep^[36] 147941222252635 = 1824066748402186 ∧ oddc 36 147941222252635 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d136 : shortcutStep^[36] 1331471000273714 = 7506447524297 ∧ oddc 36 1331471000273714 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d137 : shortcutStep^[6] 659002251791 = 834049724924 ∧ oddc 6 659002251791 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d138 : shortcutStep^[6] 1977006755369 = 7506447524297 ∧ oddc 6 1977006755369 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d139 : shortcutStep^[44] 868339308036628 = 19122833200 ∧ oddc 44 868339308036628 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[17] 171382426878770 = 953199685628 ∧ oddc 17 171382426878770 = 6 := by decide
set_option maxRecDepth 8000 in
theorem d140 : shortcutStep^[44] 7815053772329651 = 13940545402253 ∧ oddc 44 7815053772329651 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d141 : shortcutStep^[46] 385928581350763 = 57368499598 ∧ oddc 46 385928581350763 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d142 : shortcutStep^[46] 3473357232156866 = 19122833200 ∧ oddc 46 3473357232156866 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d143 : shortcutStep^[28] 782387814334708 = 57368499598 ∧ oddc 28 782387814334708 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d144 : shortcutStep^[28] 7041490329012371 = 125464908620218 ∧ oddc 28 7041490329012371 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d145 : shortcutStep^[30] 347727917482075 = 376394725860632 ∧ oddc 30 347727917482075 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d146 : shortcutStep^[30] 3129551257338674 = 125464908620218 ∧ oddc 30 3129551257338674 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d147 : shortcutStep^[41] 325627240513618 = 376394725860632 ∧ oddc 41 325627240513618 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d148 : shortcutStep^[41] 2930645164622561 = 41821636206737 ∧ oddc 41 2930645164622561 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d149 : shortcutStep^[27] 391193907167323 = 376394725860620 ∧ oddc 27 391193907167323 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[6] 6778308875572 = 953199685628 ∧ oddc 6 6778308875572 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d150 : shortcutStep^[27] 3520745164505906 = 41821636206737 ∧ oddc 27 3520745164505906 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d151 : shortcutStep^[38] 366330645577810 = 376394725860620 ∧ oddc 38 366330645577810 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d152 : shortcutStep^[38] 3296975810200289 = 125464908620206 ∧ oddc 38 3296975810200289 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d153 : shortcutStep^[19] 371328591568978 = 125464908620206 ∧ oddc 19 371328591568978 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d154 : shortcutStep^[19] 3341957324120801 = 376394725860614 ∧ oddc 19 3341957324120801 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d155 : shortcutStep^[9] 88118015382091 = 4646848467415 ∧ oddc 9 88118015382091 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d156 : shortcutStep^[9] 793062138438818 = 376394725860614 ∧ oddc 9 793062138438818 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d157 : shortcutStep^[26] 586790860750939 = 3387552532745312 ∧ oddc 26 586790860750939 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d158 : shortcutStep^[26] 5281117746758450 = 4646848467415 ∧ oddc 26 5281117746758450 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d159 : shortcutStep^[37] 549495968366674 = 3387552532745312 ∧ oddc 37 549495968366674 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[6] 61004779880147 = 77209174535813 ∧ oddc 6 61004779880147 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d160 : shortcutStep^[37] 4945463715300065 = 13940545402244 ∧ oddc 37 4945463715300065 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d161 : shortcutStep^[7] 7343167948507 = 13940545402246 ∧ oddc 7 7343167948507 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d162 : shortcutStep^[7] 66088511536562 = 13940545402244 ∧ oddc 7 66088511536562 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d163 : shortcutStep^[6] 3671583974255 = 13940545402253 ∧ oddc 6 3671583974255 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d164 : shortcutStep^[6] 11014751922761 = 13940545402246 ∧ oddc 6 11014751922761 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d165 : shortcutStep^[24] 86514037162075 = 221976376789783 ∧ oddc 24 86514037162075 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d166 : shortcutStep^[24] 778626334458674 = 24664041865538 ∧ oddc 24 778626334458674 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d167 : shortcutStep^[44] 512097540637195 = 221976376789783 ∧ oddc 44 512097540637195 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d168 : shortcutStep^[44] 4608877865734754 = 101498114674 ∧ oddc 44 4608877865734754 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d169 : shortcutStep^[36] 486092587401460 = 101498114674 ∧ oddc 36 486092587401460 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[25] 20061226008658 = 231627523607482 ∧ oddc 25 20061226008658 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d170 : shortcutStep^[36] 4374833286613139 = 8221347288506 ∧ oddc 36 4374833286613139 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d171 : shortcutStep^[6] 2165293113023 = 24664041865538 ∧ oddc 6 2165293113023 = 6 := by decide
set_option maxRecDepth 8000 in
theorem d172 : shortcutStep^[6] 6495879339065 = 8221347288506 ∧ oddc 6 6495879339065 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d173 : shortcutStep^[45] 1224581075436052 = 4494683017 ∧ oddc 45 1224581075436052 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d174 : shortcutStep^[45] 11021229678924467 = 29489615273990 ∧ oddc 45 11021229678924467 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d175 : shortcutStep^[30] 1009023713236 = 9829871757992 ∧ oddc 30 1009023713236 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d176 : shortcutStep^[30] 9081213419123 = 4494683017 ∧ oddc 30 9081213419123 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d177 : shortcutStep^[35] 871796488274002 = 2388658837192066 ∧ oddc 35 871796488274002 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d178 : shortcutStep^[35] 7846168394466017 = 9829871757992 ∧ oddc 35 7846168394466017 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d179 : shortcutStep^[24] 930966269460571 = 2388658837192066 ∧ oddc 24 930966269460571 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[25] 180551034077921 = 77209174535813 ∧ oddc 25 180551034077921 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d180 : shortcutStep^[24] 8378696425145138 = 88468845821930 ∧ oddc 24 8378696425145138 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d181 : shortcutStep^[8] 10355749670971 = 3276623919331 ∧ oddc 8 10355749670971 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d182 : shortcutStep^[8] 93201747038738 = 88468845821930 ∧ oddc 8 93201747038738 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d183 : shortcutStep^[7] 5177874835487 = 29489615273990 ∧ oddc 7 5177874835487 = 6 := by decide
set_option maxRecDepth 8000 in
theorem d184 : shortcutStep^[7] 15533624506457 = 3276623919331 ∧ oddc 7 15533624506457 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d185 : shortcutStep^[37] 838333592764507 = 1722729706823389 ∧ oddc 37 838333592764507 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d186 : shortcutStep^[37] 7545002334880562 = 21268267985477 ∧ oddc 37 7545002334880562 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d187 : shortcutStep^[32] 2122031906685163 = 21268267985474 ∧ oddc 32 2122031906685163 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d188 : shortcutStep^[32] 19098287160166466 = 1722729706823389 ∧ oddc 32 19098287160166466 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d189 : shortcutStep^[7] 11203038280415 = 21268267985477 ∧ oddc 7 11203038280415 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[44] 19791209300050 = 25736391511945 ∧ oddc 44 19791209300050 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d190 : shortcutStep^[7] 33609114841241 = 21268267985474 ∧ oddc 7 33609114841241 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[21] 33853318890290 = 35303692061 ∧ oddc 21 33853318890290 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[44] 178120883700449 = 231627523607482 ∧ oddc 44 178120883700449 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[33] 21134460321883 = 25736391511945 ∧ oddc 33 21134460321883 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[33] 190210142896946 = 317733228544 ∧ oddc 33 190210142896946 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[3] 94143178829 = 35303692061 ∧ oddc 3 94143178829 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[3] 282429536483 = 317733228544 ∧ oddc 3 282429536483 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[41] 111325552312852 = 19613162258 ∧ oddc 41 111325552312852 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[41] 1001929970815667 = 529555380905 ∧ oddc 41 1001929970815667 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[25] 11145125560564 = 19613162258 ∧ oddc 25 11145125560564 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[25] 100306130045075 = 529555380914 ∧ oddc 25 100306130045075 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[42] 74217034876276 = 726413417 ∧ oddc 42 74217034876276 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[23] 15045919506802 = 953199685649 ∧ oddc 23 15045919506802 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[42] 667953313886483 = 529555380914 ∧ oddc 42 667953313886483 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[23] 928760461867 = 726413417 ∧ oddc 23 928760461867 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[23] 8358844156802 = 19613162225 ∧ oddc 23 8358844156802 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[26] 30576476107 = 58839486767 ∧ oddc 26 30576476107 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[26] 275188284962 = 19613162225 ∧ oddc 26 275188284962 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[32] 52836150804571 = 1158137618034451 ∧ oddc 32 52836150804571 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[32] 475525357241138 = 58839486767 ∧ oddc 32 475525357241138 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[43] 49478023250002 = 1158137618034451 ∧ oddc 43 49478023250002 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[43] 445302209250017 = 42893985853126 ∧ oddc 43 445302209250017 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[24] 50153065021522 = 42893985853126 ∧ oddc 24 50153065021522 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[23] 135413275561217 = 77209174537406 ∧ oddc 23 135413275561217 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[24] 451377585193697 = 128681957559368 ∧ oddc 24 451377585193697 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[21] 56422198149211 = 128681957559368 ∧ oddc 21 56422198149211 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[21] 507799783342898 = 4765998428126 ∧ oddc 21 507799783342898 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[3] 470715894137 = 529555380905 ∧ oddc 3 470715894137 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[3] 1412147682407 = 4765998428126 ∧ oddc 3 1412147682407 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[42] 333976656937492 = 3268860376 ∧ oddc 42 333976656937492 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[42] 3005789912437427 = 2382999214063 ∧ oddc 42 3005789912437427 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[40] 250482492702964 = 3268860376 ∧ oddc 40 250482492702964 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[40] 2254342434326675 = 193022936338931 ∧ oddc 40 2254342434326675 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[40] 83494164234322 = 193022936338936 ∧ oddc 40 83494164234322 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[15] 14281868906866 = 953199685649 ∧ oddc 15 14281868906866 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[40] 751447478108897 = 193022936338931 ∧ oddc 40 751447478108897 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[29] 89161004482651 = 193022936338936 ∧ oddc 29 89161004482651 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[29] 802449040343858 = 794333071354 ∧ oddc 29 802449040343858 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[33] 158508452413531 = 579068809016542 ∧ oddc 33 158508452413531 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[33] 1426576071721778 = 794333071354 ∧ oddc 33 1426576071721778 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[44] 148434069749842 = 579068809016542 ∧ oddc 44 148434069749842 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[44] 1335906627748577 = 1737206427049604 ∧ oddc 44 1335906627748577 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[25] 150459195064402 = 1737206427049604 ∧ oddc 25 150459195064402 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[25] 1354132755579617 = 579068809016519 ∧ oddc 25 1354132755579617 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[22] 169266594447451 = 579068809016519 ∧ oddc 22 169266594447451 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[15] 128536820161793 = 8578797170833 ∧ oddc 15 128536820161793 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[22] 1523399350027058 = 2382999214060 ∧ oddc 22 1523399350027058 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[4] 1412147682407 = 2382999214063 ∧ oddc 4 1412147682407 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[4] 4236443047217 = 2382999214060 ∧ oddc 4 4236443047217 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[43] 66795331387924 = 980658113 ∧ oddc 43 66795331387924 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[43] 601157982491315 = 79433307136 ∧ oddc 43 601157982491315 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d65 : shortcutStep^[46] 59373627900148 = 980658113 ∧ oddc 46 59373627900148 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d66 : shortcutStep^[46] 534362651101331 = 173720642705612 ∧ oddc 46 534362651101331 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d67 : shortcutStep^[27] 20061226008658 = 173720642705612 ∧ oddc 27 20061226008658 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d68 : shortcutStep^[27] 180551034077921 = 57906880901860 ∧ oddc 27 180551034077921 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d69 : shortcutStep^[8] 6778308875572 = 238299921407 ∧ oddc 8 6778308875572 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[42] 14843406975355 = 11767897354 ∧ oddc 42 14843406975355 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d70 : shortcutStep^[8] 61004779880147 = 57906880901860 ∧ oddc 8 61004779880147 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d71 : shortcutStep^[5] 282429536483 = 79433307136 ∧ oddc 5 282429536483 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d72 : shortcutStep^[5] 847288609445 = 238299921407 ∧ oddc 5 847288609445 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d73 : shortcutStep^[35] 190210142896219 = 173720642704946 ∧ oddc 35 190210142896219 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d74 : shortcutStep^[35] 1711891286065970 = 2144699292655 ∧ oddc 35 1711891286065970 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d75 : shortcutStep^[30] 481469424206059 = 6434097877961 ∧ oddc 30 481469424206059 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d76 : shortcutStep^[30] 4333224817854530 = 173720642704946 ∧ oddc 30 4333224817854530 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d77 : shortcutStep^[5] 2541865828331 = 2144699292655 ∧ oddc 5 2541865828331 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d78 : shortcutStep^[5] 7625597484989 = 6434097877961 ∧ oddc 5 7625597484989 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d79 : shortcutStep^[34] 100388686528603 = 4951038317093126 ∧ oddc 34 100388686528603 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[42] 133590662778194 = 8578797170833 ∧ oddc 42 133590662778194 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d80 : shortcutStep^[34] 903498178757426 = 2263849253360 ∧ oddc 34 903498178757426 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d81 : shortcutStep^[29] 254108862775531 = 6791547760073 ∧ oddc 29 254108862775531 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d82 : shortcutStep^[29] 2286979764979778 = 4951038317093126 ∧ oddc 29 2286979764979778 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d83 : shortcutStep^[36] 401554746114427 = 754616417786 ∧ oddc 36 401554746114427 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d84 : shortcutStep^[36] 3613992715029842 = 6791547760073 ∧ oddc 36 3613992715029842 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d85 : shortcutStep^[6] 1788720397715 = 2263849253360 ∧ oddc 6 1788720397715 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d86 : shortcutStep^[6] 5366161193141 = 754616417786 ∧ oddc 6 5366161193141 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d87 : shortcutStep^[42] 851640475189780 = 75020345630 ∧ oddc 42 851640475189780 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d88 : shortcutStep^[42] 7664764276708019 = 2025549331951 ∧ oddc 42 7664764276708019 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d89 : shortcutStep^[29] 8420761534708 = 2778531320 ∧ oddc 29 8420761534708 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[44] 19791209300059 = 8578797170651 ∧ oddc 44 19791209300059 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d90 : shortcutStep^[29] 75786853812371 = 75020345630 ∧ oddc 29 75786853812371 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d91 : shortcutStep^[31] 33683046136075 = 2778531320 ∧ oddc 31 33683046136075 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d92 : shortcutStep^[31] 303147415224674 = 6076647995534 ∧ oddc 31 303147415224674 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d93 : shortcutStep^[39] 11828339932564 = 18229943987549 ∧ oddc 39 11828339932564 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d94 : shortcutStep^[39] 106455059393075 = 6076647995534 ∧ oddc 39 106455059393075 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d95 : shortcutStep^[26] 767341894828114 = 164069495887942 ∧ oddc 26 767341894828114 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d96 : shortcutStep^[26] 6906077053453025 = 18229943987549 ∧ oddc 26 6906077053453025 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d97 : shortcutStep^[45] 757013755723858 = 4429876388974445 ∧ oddc 45 757013755723858 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d98 : shortcutStep^[45] 6813123801514721 = 164069495887942 ∧ oddc 45 6813123801514721 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d99 : shortcutStep^[34] 808393107308635 = 4429876388974445 ∧ oddc 34 808393107308635 = 23 := by decide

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

/-! ## The classes -/

/-- The class `n = 1 mod 8` of height 46: 11 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^46*(1 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(1 + 8*m)) ↔ P (1 + 2^47*(1 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^46*1 + 2^49*m := by rw [h]; ring
  have q1 : P (3761479876699 + 2^21*3^15*m) ↔ P (9*(3761479876699 + 2^21*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 3761479876699 21 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (3761479876699 + 2^21*3^15*m) ↔ P (77209174537406 + 3^31*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(3761479876699 + 2^21*3^15*m) - 1) ↔ P (35303692061 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (15045919506802 + 2^23*3^15*m) ↔ P (9*(15045919506802 + 2^23*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 15045919506802 23 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (15045919506802 + 2^23*3^15*m) ↔ P (953199685649 + 3^27*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(15045919506802 + 2^23*3^15*m) - 1) ↔ P (77209174537406 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (14281868906866 + 2^15*3^20*m) ↔ P (9*(14281868906866 + 2^15*3^20*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 14281868906866 15 20 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (14281868906866 + 2^15*3^20*m) ↔ P (953199685649 + 3^27*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(14281868906866 + 2^15*3^20*m) - 1) ↔ P (8578797170833 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (14843406975355 + 2^42*3^3*m) ↔ P (9*(14843406975355 + 2^42*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 14843406975355 42 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (14843406975355 + 2^42*3^3*m) ↔ P (11767897354 + 3^23*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(14843406975355 + 2^42*3^3*m) - 1) ↔ P (8578797170833 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have q5 : P (19791209300059 + 2^44*3^2*m) ↔ P (9*(19791209300059 + 2^44*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 19791209300059 44 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (19791209300059 + 2^44*3^2*m) ↔ P (8578797170651 + 3^29*m) := arm hp d9.1 d9.2 (by norm_num)
  have up5 : P (9*(19791209300059 + 2^44*3^2*m) - 1) ↔ P (11767897354 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q6 : P (17832200896594 + 2^28*3^12*m) ↔ P (9*(17832200896594 + 2^28*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 17832200896594 28 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (17832200896594 + 2^28*3^12*m) ↔ P (77209174535870 + 3^31*m) := arm hp d11.1 d11.2 (by norm_num)
  have up6 : P (9*(17832200896594 + 2^28*3^12*m) - 1) ↔ P (8578797170651 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q7 : P (19042491875419 + 2^17*3^19*m) ↔ P (9*(19042491875419 + 2^17*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 19042491875419 17 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (19042491875419 + 2^17*3^19*m) ↔ P (77209174535870 + 3^31*m) := arm hp d13.1 d13.2 (by norm_num)
  have up7 : P (9*(19042491875419 + 2^17*3^19*m) - 1) ↔ P (953199685628 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have q8 : P (6778308875572 + 2^6*3^25*m) ↔ P (9*(6778308875572 + 2^6*3^25*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 6778308875572 6 25 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (6778308875572 + 2^6*3^25*m) ↔ P (953199685628 + 3^27*m) := arm hp d15.1 d15.2 (by norm_num)
  have up8 : P (9*(6778308875572 + 2^6*3^25*m) - 1) ↔ P (77209174535813 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q9 : P (20061226008658 + 2^25*3^14*m) ↔ P (9*(20061226008658 + 2^25*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 20061226008658 25 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (20061226008658 + 2^25*3^14*m) ↔ P (231627523607482 + 3^32*m) := arm hp d17.1 d17.2 (by norm_num)
  have up9 : P (9*(20061226008658 + 2^25*3^14*m) - 1) ↔ P (77209174535813 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q10 : P (19791209300050 + 2^44*3^2*m) ↔ P (9*(19791209300050 + 2^44*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 19791209300050 44 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo10 : P (19791209300050 + 2^44*3^2*m) ↔ P (25736391511945 + 3^30*m) := arm hp d19.1 d19.2 (by norm_num)
  have up10 : P (9*(19791209300050 + 2^44*3^2*m) - 1) ↔ P (231627523607482 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have q11 : P (21134460321883 + 2^33*3^9*m) ↔ P (9*(21134460321883 + 2^33*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 21134460321883 33 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo11 : P (21134460321883 + 2^33*3^9*m) ↔ P (25736391511945 + 3^30*m) := arm hp d21.1 d21.2 (by norm_num)
  have up11 : P (9*(21134460321883 + 2^33*3^9*m) - 1) ↔ P (317733228544 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have L10 := lab_odd hp 22 (1 + 8*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(1 + 8*m)) ↔ P (35303692061 + 3^24*m) := by
    rw [L10, show 2 + 3^23*(1 + 8*m) = 94143178829 + 2^3*3^23*m by ring]
    exact arm hp d23.1 d23.2 (by norm_num)
  have L20 := lab_odd hp 23 (1 + 8*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(1 + 8*m)) ↔ P (317733228544 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(1 + 8*m) = 282429536483 + 2^3*3^24*m by ring]
    exact arm hp d24.1 d24.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((lo7.symm.trans (q7.trans up7)).trans
    ((lo8.symm.trans (q8.trans up8)).trans
    ((up9.symm.trans (q9.symm.trans lo9)).trans
    ((up10.symm.trans (q10.symm.trans lo10)).trans
    ((lo11.symm.trans (q11.trans up11))))))))))))).trans L2.symm)

/-- The class `n = 5 mod 8` of height 46: 9 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^46*(5 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(5 + 8*m)) ↔ P (1 + 2^47*(5 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^46*5 + 2^49*m := by rw [h]; ring
  have q1 : P (111325552312852 + 2^41*3^4*m) ↔ P (9*(111325552312852 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 111325552312852 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (111325552312852 + 2^41*3^4*m) ↔ P (19613162258 + 3^22*m) := arm hp d25.1 d25.2 (by norm_num)
  have up1 : P (9*(111325552312852 + 2^41*3^4*m) - 1) ↔ P (529555380905 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d26.1 d26.2 (by norm_num)
  have q2 : P (11145125560564 + 2^25*3^12*m) ↔ P (9*(11145125560564 + 2^25*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 11145125560564 25 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (11145125560564 + 2^25*3^12*m) ↔ P (19613162258 + 3^22*m) := arm hp d27.1 d27.2 (by norm_num)
  have up2 : P (9*(11145125560564 + 2^25*3^12*m) - 1) ↔ P (529555380914 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q3 : P (74217034876276 + 2^42*3^3*m) ↔ P (9*(74217034876276 + 2^42*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 74217034876276 42 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (74217034876276 + 2^42*3^3*m) ↔ P (726413417 + 3^19*m) := arm hp d29.1 d29.2 (by norm_num)
  have up3 : P (9*(74217034876276 + 2^42*3^3*m) - 1) ↔ P (529555380914 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have q4 : P (928760461867 + 2^23*3^11*m) ↔ P (9*(928760461867 + 2^23*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 928760461867 23 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (928760461867 + 2^23*3^11*m) ↔ P (726413417 + 3^19*m) := arm hp d31.1 d31.2 (by norm_num)
  have up4 : P (9*(928760461867 + 2^23*3^11*m) - 1) ↔ P (19613162225 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q5 : P (30576476107 + 2^26*3^6*m) ↔ P (9*(30576476107 + 2^26*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 30576476107 26 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (30576476107 + 2^26*3^6*m) ↔ P (58839486767 + 3^23*m) := arm hp d33.1 d33.2 (by norm_num)
  have up5 : P (9*(30576476107 + 2^26*3^6*m) - 1) ↔ P (19613162225 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have q6 : P (52836150804571 + 2^32*3^9*m) ↔ P (9*(52836150804571 + 2^32*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 52836150804571 32 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (52836150804571 + 2^32*3^9*m) ↔ P (1158137618034451 + 3^32*m) := arm hp d35.1 d35.2 (by norm_num)
  have up6 : P (9*(52836150804571 + 2^32*3^9*m) - 1) ↔ P (58839486767 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have q7 : P (49478023250002 + 2^43*3^2*m) ↔ P (9*(49478023250002 + 2^43*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 49478023250002 43 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (49478023250002 + 2^43*3^2*m) ↔ P (1158137618034451 + 3^32*m) := arm hp d37.1 d37.2 (by norm_num)
  have up7 : P (9*(49478023250002 + 2^43*3^2*m) - 1) ↔ P (42893985853126 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d38.1 d38.2 (by norm_num)
  have q8 : P (50153065021522 + 2^24*3^14*m) ↔ P (9*(50153065021522 + 2^24*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 50153065021522 24 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (50153065021522 + 2^24*3^14*m) ↔ P (42893985853126 + 3^29*m) := arm hp d39.1 d39.2 (by norm_num)
  have up8 : P (9*(50153065021522 + 2^24*3^14*m) - 1) ↔ P (128681957559368 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q9 : P (56422198149211 + 2^21*3^16*m) ↔ P (9*(56422198149211 + 2^21*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 56422198149211 21 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (56422198149211 + 2^21*3^16*m) ↔ P (128681957559368 + 3^30*m) := arm hp d41.1 d41.2 (by norm_num)
  have up9 : P (9*(56422198149211 + 2^21*3^16*m) - 1) ↔ P (4765998428126 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have L10 := lab_odd hp 22 (5 + 8*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(5 + 8*m)) ↔ P (529555380905 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(5 + 8*m) = 470715894137 + 2^3*3^23*m by ring]
    exact arm hp d43.1 d43.2 (by norm_num)
  have L20 := lab_odd hp 23 (5 + 8*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(5 + 8*m)) ↔ P (4765998428126 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(5 + 8*m) = 1412147682407 + 2^3*3^24*m by ring]
    exact arm hp d44.1 d44.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((lo7.symm.trans (q7.trans up7)).trans
    ((lo8.symm.trans (q8.trans up8)).trans
    ((lo9.symm.trans (q9.trans up9))))))))))).trans L2.symm)

/-- The class `n = 15 mod 16` of height 46: 8 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^46*(15 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(15 + 16*m)) ↔ P (1 + 2^47*(15 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^46*15 + 2^50*m := by rw [h]; ring
  have q1 : P (333976656937492 + 2^42*3^4*m) ↔ P (9*(333976656937492 + 2^42*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 333976656937492 42 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (333976656937492 + 2^42*3^4*m) ↔ P (3268860376 + 3^20*m) := arm hp d45.1 d45.2 (by norm_num)
  have up1 : P (9*(333976656937492 + 2^42*3^4*m) - 1) ↔ P (2382999214063 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have q2 : P (250482492702964 + 2^40*3^5*m) ↔ P (9*(250482492702964 + 2^40*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 250482492702964 40 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (250482492702964 + 2^40*3^5*m) ↔ P (3268860376 + 3^20*m) := arm hp d47.1 d47.2 (by norm_num)
  have up2 : P (9*(250482492702964 + 2^40*3^5*m) - 1) ↔ P (193022936338931 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q3 : P (83494164234322 + 2^40*3^4*m) ↔ P (9*(83494164234322 + 2^40*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 83494164234322 40 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (83494164234322 + 2^40*3^4*m) ↔ P (193022936338936 + 3^30*m) := arm hp d49.1 d49.2 (by norm_num)
  have up3 : P (9*(83494164234322 + 2^40*3^4*m) - 1) ↔ P (193022936338931 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have q4 : P (89161004482651 + 2^29*3^11*m) ↔ P (9*(89161004482651 + 2^29*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 89161004482651 29 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (89161004482651 + 2^29*3^11*m) ↔ P (193022936338936 + 3^30*m) := arm hp d51.1 d51.2 (by norm_num)
  have up4 : P (9*(89161004482651 + 2^29*3^11*m) - 1) ↔ P (794333071354 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have q5 : P (158508452413531 + 2^33*3^9*m) ↔ P (9*(158508452413531 + 2^33*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 158508452413531 33 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (158508452413531 + 2^33*3^9*m) ↔ P (579068809016542 + 3^31*m) := arm hp d53.1 d53.2 (by norm_num)
  have up5 : P (9*(158508452413531 + 2^33*3^9*m) - 1) ↔ P (794333071354 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d54.1 d54.2 (by norm_num)
  have q6 : P (148434069749842 + 2^44*3^2*m) ↔ P (9*(148434069749842 + 2^44*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 148434069749842 44 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (148434069749842 + 2^44*3^2*m) ↔ P (579068809016542 + 3^31*m) := arm hp d55.1 d55.2 (by norm_num)
  have up6 : P (9*(148434069749842 + 2^44*3^2*m) - 1) ↔ P (1737206427049604 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d56.1 d56.2 (by norm_num)
  have q7 : P (150459195064402 + 2^25*3^14*m) ↔ P (9*(150459195064402 + 2^25*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 150459195064402 25 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (150459195064402 + 2^25*3^14*m) ↔ P (1737206427049604 + 3^32*m) := arm hp d57.1 d57.2 (by norm_num)
  have up7 : P (9*(150459195064402 + 2^25*3^14*m) - 1) ↔ P (579068809016519 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d58.1 d58.2 (by norm_num)
  have q8 : P (169266594447451 + 2^22*3^16*m) ↔ P (9*(169266594447451 + 2^22*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 169266594447451 22 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (169266594447451 + 2^22*3^16*m) ↔ P (579068809016519 + 3^31*m) := arm hp d59.1 d59.2 (by norm_num)
  have up8 : P (9*(169266594447451 + 2^22*3^16*m) - 1) ↔ P (2382999214060 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d60.1 d60.2 (by norm_num)
  have L10 := lab_odd hp 22 (15 + 16*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(15 + 16*m)) ↔ P (2382999214063 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(15 + 16*m) = 1412147682407 + 2^4*3^23*m by ring]
    exact arm hp d61.1 d61.2 (by norm_num)
  have L20 := lab_odd hp 23 (15 + 16*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(15 + 16*m)) ↔ P (2382999214060 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(15 + 16*m) = 4236443047217 + 2^4*3^24*m by ring]
    exact arm hp d62.1 d62.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((lo6.symm.trans (q6.trans up6)).trans
    ((lo7.symm.trans (q7.trans up7)).trans
    ((lo8.symm.trans (q8.trans up8)))))))))).trans L2.symm)

/-- The class `n = 3 mod 32` of height 46: 4 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^46*(3 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(3 + 32*m)) ↔ P (1 + 2^47*(3 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^46*3 + 2^51*m := by rw [h]; ring
  have q1 : P (66795331387924 + 2^43*3^4*m) ↔ P (9*(66795331387924 + 2^43*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 66795331387924 43 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (66795331387924 + 2^43*3^4*m) ↔ P (980658113 + 3^21*m) := arm hp d63.1 d63.2 (by norm_num)
  have up1 : P (9*(66795331387924 + 2^43*3^4*m) - 1) ↔ P (79433307136 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d64.1 d64.2 (by norm_num)
  have q2 : P (59373627900148 + 2^46*3^2*m) ↔ P (9*(59373627900148 + 2^46*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 59373627900148 46 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (59373627900148 + 2^46*3^2*m) ↔ P (980658113 + 3^21*m) := arm hp d65.1 d65.2 (by norm_num)
  have up2 : P (9*(59373627900148 + 2^46*3^2*m) - 1) ↔ P (173720642705612 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d66.1 d66.2 (by norm_num)
  have q3 : P (20061226008658 + 2^27*3^13*m) ↔ P (9*(20061226008658 + 2^27*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 20061226008658 27 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (20061226008658 + 2^27*3^13*m) ↔ P (173720642705612 + 3^32*m) := arm hp d67.1 d67.2 (by norm_num)
  have up3 : P (9*(20061226008658 + 2^27*3^13*m) - 1) ↔ P (57906880901860 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d68.1 d68.2 (by norm_num)
  have q4 : P (6778308875572 + 2^8*3^24*m) ↔ P (9*(6778308875572 + 2^8*3^24*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 6778308875572 8 24 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (6778308875572 + 2^8*3^24*m) ↔ P (238299921407 + 3^26*m) := arm hp d69.1 d69.2 (by norm_num)
  have up4 : P (9*(6778308875572 + 2^8*3^24*m) - 1) ↔ P (57906880901860 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d70.1 d70.2 (by norm_num)
  have L10 := lab_odd hp 22 (3 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(3 + 32*m)) ↔ P (79433307136 + 3^25*m) := by
    rw [L10, show 2 + 3^23*(3 + 32*m) = 282429536483 + 2^5*3^23*m by ring]
    exact arm hp d71.1 d71.2 (by norm_num)
  have L20 := lab_odd hp 23 (3 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(3 + 32*m)) ↔ P (238299921407 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(3 + 32*m) = 847288609445 + 2^5*3^24*m by ring]
    exact arm hp d72.1 d72.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)))))).trans L2.symm)

/-- The class `n = 27 mod 32` of height 46: 2 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^46*(27 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(27 + 32*m)) ↔ P (1 + 2^47*(27 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^46*27 + 2^51*m := by rw [h]; ring
  have q1 : P (190210142896219 + 2^35*3^8*m) ↔ P (9*(190210142896219 + 2^35*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 190210142896219 35 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (190210142896219 + 2^35*3^8*m) ↔ P (173720642704946 + 3^30*m) := arm hp d73.1 d73.2 (by norm_num)
  have up1 : P (9*(190210142896219 + 2^35*3^8*m) - 1) ↔ P (2144699292655 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d74.1 d74.2 (by norm_num)
  have q2 : P (481469424206059 + 2^30*3^12*m) ↔ P (9*(481469424206059 + 2^30*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 481469424206059 30 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (481469424206059 + 2^30*3^12*m) ↔ P (6434097877961 + 3^27*m) := arm hp d75.1 d75.2 (by norm_num)
  have up2 : P (9*(481469424206059 + 2^30*3^12*m) - 1) ↔ P (173720642704946 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d76.1 d76.2 (by norm_num)
  have L10 := lab_odd hp 22 (27 + 32*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(27 + 32*m)) ↔ P (2144699292655 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(27 + 32*m) = 2541865828331 + 2^5*3^23*m by ring]
    exact arm hp d77.1 d77.2 (by norm_num)
  have L20 := lab_odd hp 23 (27 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(27 + 32*m)) ↔ P (6434097877961 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(27 + 32*m) = 7625597484989 + 2^5*3^24*m by ring]
    exact arm hp d78.1 d78.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 19 mod 64` of height 46: 3 parents link the two labels. -/
theorem cls6 (i m : ℕ) (h : 272 + 432*i = 2^46*(19 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(19 + 64*m)) ↔ P (1 + 2^47*(19 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*19 + 2^52*m := by rw [h]; ring
  have q1 : P (100388686528603 + 2^34*3^9*m) ↔ P (9*(100388686528603 + 2^34*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 100388686528603 34 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (100388686528603 + 2^34*3^9*m) ↔ P (4951038317093126 + 3^34*m) := arm hp d79.1 d79.2 (by norm_num)
  have up1 : P (9*(100388686528603 + 2^34*3^9*m) - 1) ↔ P (2263849253360 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d80.1 d80.2 (by norm_num)
  have q2 : P (254108862775531 + 2^29*3^13*m) ↔ P (9*(254108862775531 + 2^29*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 254108862775531 29 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (254108862775531 + 2^29*3^13*m) ↔ P (6791547760073 + 3^28*m) := arm hp d81.1 d81.2 (by norm_num)
  have up2 : P (9*(254108862775531 + 2^29*3^13*m) - 1) ↔ P (4951038317093126 + 3^34*m) :=
    up hp (by norm_num) (by norm_num) d82.1 d82.2 (by norm_num)
  have q3 : P (401554746114427 + 2^36*3^9*m) ↔ P (9*(401554746114427 + 2^36*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 401554746114427 36 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (401554746114427 + 2^36*3^9*m) ↔ P (754616417786 + 3^26*m) := arm hp d83.1 d83.2 (by norm_num)
  have up3 : P (9*(401554746114427 + 2^36*3^9*m) - 1) ↔ P (6791547760073 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d84.1 d84.2 (by norm_num)
  have L10 := lab_odd hp 22 (19 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(19 + 64*m)) ↔ P (2263849253360 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(19 + 64*m) = 1788720397715 + 2^6*3^23*m by ring]
    exact arm hp d85.1 d85.2 (by norm_num)
  have L20 := lab_odd hp 23 (19 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(19 + 64*m)) ↔ P (754616417786 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(19 + 64*m) = 5366161193141 + 2^6*3^24*m by ring]
    exact arm hp d86.1 d86.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The class `n = 51 mod 64` of height 46: 7 parents link the two labels. -/
theorem cls7 (i m : ℕ) (h : 272 + 432*i = 2^46*(51 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(51 + 64*m)) ↔ P (1 + 2^47*(51 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*51 + 2^52*m := by rw [h]; ring
  have q1 : P (851640475189780 + 2^42*3^5*m) ↔ P (9*(851640475189780 + 2^42*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 851640475189780 42 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (851640475189780 + 2^42*3^5*m) ↔ P (75020345630 + 3^23*m) := arm hp d87.1 d87.2 (by norm_num)
  have up1 : P (9*(851640475189780 + 2^42*3^5*m) - 1) ↔ P (2025549331951 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d88.1 d88.2 (by norm_num)
  have q2 : P (8420761534708 + 2^29*3^9*m) ↔ P (9*(8420761534708 + 2^29*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 8420761534708 29 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (8420761534708 + 2^29*3^9*m) ↔ P (2778531320 + 3^20*m) := arm hp d89.1 d89.2 (by norm_num)
  have up2 : P (9*(8420761534708 + 2^29*3^9*m) - 1) ↔ P (75020345630 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d90.1 d90.2 (by norm_num)
  have q3 : P (33683046136075 + 2^31*3^9*m) ↔ P (9*(33683046136075 + 2^31*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33683046136075 31 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (33683046136075 + 2^31*3^9*m) ↔ P (2778531320 + 3^20*m) := arm hp d91.1 d91.2 (by norm_num)
  have up3 : P (9*(33683046136075 + 2^31*3^9*m) - 1) ↔ P (6076647995534 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d92.1 d92.2 (by norm_num)
  have q4 : P (11828339932564 + 2^39*3^3*m) ↔ P (9*(11828339932564 + 2^39*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 11828339932564 39 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (11828339932564 + 2^39*3^3*m) ↔ P (18229943987549 + 3^28*m) := arm hp d93.1 d93.2 (by norm_num)
  have up4 : P (9*(11828339932564 + 2^39*3^3*m) - 1) ↔ P (6076647995534 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d94.1 d94.2 (by norm_num)
  have q5 : P (767341894828114 + 2^26*3^15*m) ↔ P (9*(767341894828114 + 2^26*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 767341894828114 26 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (767341894828114 + 2^26*3^15*m) ↔ P (164069495887942 + 3^30*m) := arm hp d95.1 d95.2 (by norm_num)
  have up5 : P (9*(767341894828114 + 2^26*3^15*m) - 1) ↔ P (18229943987549 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d96.1 d96.2 (by norm_num)
  have q6 : P (757013755723858 + 2^45*3^3*m) ↔ P (9*(757013755723858 + 2^45*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 757013755723858 45 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (757013755723858 + 2^45*3^3*m) ↔ P (4429876388974445 + 3^33*m) := arm hp d97.1 d97.2 (by norm_num)
  have up6 : P (9*(757013755723858 + 2^45*3^3*m) - 1) ↔ P (164069495887942 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d98.1 d98.2 (by norm_num)
  have q7 : P (808393107308635 + 2^34*3^10*m) ↔ P (9*(808393107308635 + 2^34*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 808393107308635 34 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (808393107308635 + 2^34*3^10*m) ↔ P (4429876388974445 + 3^33*m) := arm hp d99.1 d99.2 (by norm_num)
  have up7 : P (9*(808393107308635 + 2^34*3^10*m) - 1) ↔ P (675183110650 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d100.1 d100.2 (by norm_num)
  have L10 := lab_odd hp 22 (51 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(51 + 64*m)) ↔ P (2025549331951 + 3^26*m) := by
    rw [L10, show 2 + 3^23*(51 + 64*m) = 4801302120179 + 2^6*3^23*m by ring]
    exact arm hp d101.1 d101.2 (by norm_num)
  have L20 := lab_odd hp 23 (51 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(51 + 64*m)) ↔ P (675183110650 + 3^25*m) := by
    rw [L20, show 2 + 3^24*(51 + 64*m) = 14403906360533 + 2^6*3^24*m by ring]
    exact arm hp d102.1 d102.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((lo7.symm.trans (q7.trans up7))))))))).trans L2.symm)

/-- The class `n = 11 mod 64` of height 46: 4 parents link the two labels. -/
theorem cls8 (i m : ℕ) (h : 272 + 432*i = 2^46*(11 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(11 + 64*m)) ↔ P (1 + 2^47*(11 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*11 + 2^52*m := by rw [h]; ring
  have q1 : P (345191655700 + 2^6*3^22*m) ↔ P (9*(345191655700 + 2^6*3^22*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 345191655700 6 22 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (345191655700 + 2^6*3^22*m) ↔ P (16180858861 + 3^23*m) := arm hp d103.1 d103.2 (by norm_num)
  have up1 : P (9*(345191655700 + 2^6*3^22*m) - 1) ↔ P (1310649567736 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d104.1 d104.2 (by norm_num)
  have q2 : P (196154209861876 + 2^31*3^12*m) ↔ P (9*(196154209861876 + 2^31*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 196154209861876 31 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (196154209861876 + 2^31*3^12*m) ↔ P (16180858861 + 3^23*m) := arm hp d105.1 d105.2 (by norm_num)
  have up2 : P (9*(196154209861876 + 2^31*3^12*m) - 1) ↔ P (11795846109605 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d106.1 d106.2 (by norm_num)
  have q3 : P (65384736620626 + 2^31*3^11*m) ↔ P (9*(65384736620626 + 2^31*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 65384736620626 31 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (65384736620626 + 2^31*3^11*m) ↔ P (955463534878004 + 3^33*m) := arm hp d107.1 d107.2 (by norm_num)
  have up3 : P (9*(65384736620626 + 2^31*3^11*m) - 1) ↔ P (11795846109605 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d108.1 d108.2 (by norm_num)
  have q4 : P (69822470209627 + 2^20*3^18*m) ↔ P (9*(69822470209627 + 2^20*3^18*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 69822470209627 20 18 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (69822470209627 + 2^20*3^18*m) ↔ P (955463534878004 + 3^33*m) := arm hp d109.1 d109.2 (by norm_num)
  have up4 : P (9*(69822470209627 + 2^20*3^18*m) - 1) ↔ P (1310649567734 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d110.1 d110.2 (by norm_num)
  have L10 := lab_odd hp 22 (11 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(11 + 64*m)) ↔ P (1310649567736 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(11 + 64*m) = 1035574967099 + 2^6*3^23*m by ring]
    exact arm hp d111.1 d111.2 (by norm_num)
  have L20 := lab_odd hp 23 (11 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(11 + 64*m)) ↔ P (1310649567734 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(11 + 64*m) = 3106724901293 + 2^6*3^24*m by ring]
    exact arm hp d112.1 d112.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 43 mod 64` of height 46: 4 parents link the two labels. -/
theorem cls9 (i m : ℕ) (h : 272 + 432*i = 2^46*(43 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(43 + 64*m)) ↔ P (1 + 2^47*(43 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*43 + 2^52*m := by rw [h]; ring
  have q1 : P (1349385563188 + 2^6*3^22*m) ↔ P (9*(1349385563188 + 2^6*3^22*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1349385563188 6 22 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1349385563188 + 2^6*3^22*m) ↔ P (189757344824 + 3^24*m) := arm hp d113.1 d113.2 (by norm_num)
  have up1 : P (9*(1349385563188 + 2^6*3^22*m) - 1) ↔ P (15370344930689 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d114.1 d114.2 (by norm_num)
  have q2 : P (319133249962516 + 2^44*3^3*m) ↔ P (9*(319133249962516 + 2^44*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 319133249962516 44 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (319133249962516 + 2^44*3^3*m) ↔ P (7028049809 + 3^21*m) := arm hp d115.1 d115.2 (by norm_num)
  have up2 : P (9*(319133249962516 + 2^44*3^3*m) - 1) ↔ P (189757344824 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d116.1 d116.2 (by norm_num)
  have q3 : P (7479685544203 + 2^37*3^4*m) ↔ P (9*(7479685544203 + 2^37*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7479685544203 37 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (7479685544203 + 2^37*3^4*m) ↔ P (7028049809 + 3^21*m) := arm hp d117.1 d117.2 (by norm_num)
  have up3 : P (9*(7479685544203 + 2^37*3^4*m) - 1) ↔ P (63252448262 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d118.1 d118.2 (by norm_num)
  have q4 : P (103884521428 + 2^34*3^2*m) ↔ P (9*(103884521428 + 2^34*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 103884521428 34 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (103884521428 + 2^34*3^2*m) ↔ P (1707816103409 + 3^26*m) := arm hp d119.1 d119.2 (by norm_num)
  have up4 : P (9*(103884521428 + 2^34*3^2*m) - 1) ↔ P (63252448262 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d120.1 d120.2 (by norm_num)
  have L10 := lab_odd hp 22 (43 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(43 + 64*m)) ↔ P (15370344930689 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(43 + 64*m) = 4048156689563 + 2^6*3^23*m by ring]
    exact arm hp d121.1 d121.2 (by norm_num)
  have L20 := lab_odd hp 23 (43 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(43 + 64*m)) ↔ P (1707816103409 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(43 + 64*m) = 12144470068685 + 2^6*3^24*m by ring]
    exact arm hp d122.1 d122.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)))))).trans L2.symm)

/-- The class `n = 7 mod 64` of height 46: 7 parents link the two labels. -/
theorem cls10 (i m : ℕ) (h : 272 + 432*i = 2^46*(7 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(7 + 64*m)) ↔ P (1 + 2^47*(7 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*7 + 2^52*m := by rw [h]; ring
  have q1 : P (147941222253076 + 2^36*3^9*m) ↔ P (9*(147941222253076 + 2^36*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 147941222253076 36 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (147941222253076 + 2^36*3^9*m) ↔ P (30890730554 + 3^24*m) := arm hp d123.1 d123.2 (by norm_num)
  have up1 : P (9*(147941222253076 + 2^36*3^9*m) - 1) ↔ P (834049724924 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d124.1 d124.2 (by norm_num)
  have q2 : P (138538465097851 + 2^47*3^2*m) ↔ P (9*(138538465097851 + 2^47*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 138538465097851 47 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (138538465097851 + 2^47*3^2*m) ↔ P (30890730554 + 3^24*m) := arm hp d125.1 d125.2 (by norm_num)
  have up2 : P (9*(138538465097851 + 2^47*3^2*m) - 1) ↔ P (834049724909 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d126.1 d126.2 (by norm_num)
  have q3 : P (116891829926155 + 2^42*3^5*m) ↔ P (9*(116891829926155 + 2^42*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 116891829926155 42 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (116891829926155 + 2^42*3^5*m) ↔ P (834049724921 + 3^27*m) := arm hp d127.1 d127.2 (by norm_num)
  have up3 : P (9*(116891829926155 + 2^42*3^5*m) - 1) ↔ P (834049724909 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d128.1 d128.2 (by norm_num)
  have q4 : P (157982154817627 + 2^25*3^16*m) ↔ P (9*(157982154817627 + 2^25*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 157982154817627 25 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (157982154817627 + 2^25*3^16*m) ↔ P (22519342572866 + 3^30*m) := arm hp d129.1 d129.2 (by norm_num)
  have up4 : P (9*(157982154817627 + 2^25*3^16*m) - 1) ↔ P (834049724921 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d130.1 d130.2 (by norm_num)
  have q5 : P (140428582060114 + 2^28*3^14*m) ↔ P (9*(140428582060114 + 2^28*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 140428582060114 28 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (140428582060114 + 2^28*3^14*m) ↔ P (1824066748402159 + 3^34*m) := arm hp d131.1 d131.2 (by norm_num)
  have up5 : P (9*(140428582060114 + 2^28*3^14*m) - 1) ↔ P (22519342572866 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d132.1 d132.2 (by norm_num)
  have q6 : P (138538465099858 + 2^47*3^2*m) ↔ P (9*(138538465099858 + 2^47*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 138538465099858 47 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (138538465099858 + 2^47*3^2*m) ↔ P (1824066748402186 + 3^34*m) := arm hp d133.1 d133.2 (by norm_num)
  have up6 : P (9*(138538465099858 + 2^47*3^2*m) - 1) ↔ P (1824066748402159 + 3^34*m) :=
    up hp (by norm_num) (by norm_num) d134.1 d134.2 (by norm_num)
  have q7 : P (147941222252635 + 2^36*3^9*m) ↔ P (9*(147941222252635 + 2^36*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 147941222252635 36 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (147941222252635 + 2^36*3^9*m) ↔ P (1824066748402186 + 3^34*m) := arm hp d135.1 d135.2 (by norm_num)
  have up7 : P (9*(147941222252635 + 2^36*3^9*m) - 1) ↔ P (7506447524297 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d136.1 d136.2 (by norm_num)
  have L10 := lab_odd hp 22 (7 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(7 + 64*m)) ↔ P (834049724924 + 3^27*m) := by
    rw [L10, show 2 + 3^23*(7 + 64*m) = 659002251791 + 2^6*3^23*m by ring]
    exact arm hp d137.1 d137.2 (by norm_num)
  have L20 := lab_odd hp 23 (7 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(7 + 64*m)) ↔ P (7506447524297 + 3^29*m) := by
    rw [L20, show 2 + 3^24*(7 + 64*m) = 1977006755369 + 2^6*3^24*m by ring]
    exact arm hp d138.1 d138.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((lo7.symm.trans (q7.trans up7))))))))).trans L2.symm)

/-- The class `n = 39 mod 64` of height 46: 12 parents link the two labels. -/
theorem cls11 (i m : ℕ) (h : 272 + 432*i = 2^46*(39 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(39 + 64*m)) ↔ P (1 + 2^47*(39 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*39 + 2^52*m := by rw [h]; ring
  have q1 : P (868339308036628 + 2^44*3^4*m) ↔ P (9*(868339308036628 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 868339308036628 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (868339308036628 + 2^44*3^4*m) ↔ P (19122833200 + 3^22*m) := arm hp d139.1 d139.2 (by norm_num)
  have up1 : P (9*(868339308036628 + 2^44*3^4*m) - 1) ↔ P (13940545402253 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d140.1 d140.2 (by norm_num)
  have q2 : P (385928581350763 + 2^46*3^2*m) ↔ P (9*(385928581350763 + 2^46*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 385928581350763 46 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (385928581350763 + 2^46*3^2*m) ↔ P (57368499598 + 3^23*m) := arm hp d141.1 d141.2 (by norm_num)
  have up2 : P (9*(385928581350763 + 2^46*3^2*m) - 1) ↔ P (19122833200 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d142.1 d142.2 (by norm_num)
  have q3 : P (782387814334708 + 2^28*3^14*m) ↔ P (9*(782387814334708 + 2^28*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 782387814334708 28 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (782387814334708 + 2^28*3^14*m) ↔ P (57368499598 + 3^23*m) := arm hp d143.1 d143.2 (by norm_num)
  have up3 : P (9*(782387814334708 + 2^28*3^14*m) - 1) ↔ P (125464908620218 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d144.1 d144.2 (by norm_num)
  have q4 : P (347727917482075 + 2^30*3^12*m) ↔ P (9*(347727917482075 + 2^30*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 347727917482075 30 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (347727917482075 + 2^30*3^12*m) ↔ P (376394725860632 + 3^31*m) := arm hp d145.1 d145.2 (by norm_num)
  have up4 : P (9*(347727917482075 + 2^30*3^12*m) - 1) ↔ P (125464908620218 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d146.1 d146.2 (by norm_num)
  have q5 : P (325627240513618 + 2^41*3^5*m) ↔ P (9*(325627240513618 + 2^41*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 325627240513618 41 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (325627240513618 + 2^41*3^5*m) ↔ P (376394725860632 + 3^31*m) := arm hp d147.1 d147.2 (by norm_num)
  have up5 : P (9*(325627240513618 + 2^41*3^5*m) - 1) ↔ P (41821636206737 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d148.1 d148.2 (by norm_num)
  have q6 : P (391193907167323 + 2^27*3^14*m) ↔ P (9*(391193907167323 + 2^27*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 391193907167323 27 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (391193907167323 + 2^27*3^14*m) ↔ P (376394725860620 + 3^31*m) := arm hp d149.1 d149.2 (by norm_num)
  have up6 : P (9*(391193907167323 + 2^27*3^14*m) - 1) ↔ P (41821636206737 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d150.1 d150.2 (by norm_num)
  have q7 : P (366330645577810 + 2^38*3^7*m) ↔ P (9*(366330645577810 + 2^38*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 366330645577810 38 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (366330645577810 + 2^38*3^7*m) ↔ P (376394725860620 + 3^31*m) := arm hp d151.1 d151.2 (by norm_num)
  have up7 : P (9*(366330645577810 + 2^38*3^7*m) - 1) ↔ P (125464908620206 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d152.1 d152.2 (by norm_num)
  have q8 : P (371328591568978 + 2^19*3^19*m) ↔ P (9*(371328591568978 + 2^19*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 371328591568978 19 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (371328591568978 + 2^19*3^19*m) ↔ P (125464908620206 + 3^30*m) := arm hp d153.1 d153.2 (by norm_num)
  have up8 : P (9*(371328591568978 + 2^19*3^19*m) - 1) ↔ P (376394725860614 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d154.1 d154.2 (by norm_num)
  have q9 : P (88118015382091 + 2^9*3^24*m) ↔ P (9*(88118015382091 + 2^9*3^24*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 88118015382091 9 24 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (88118015382091 + 2^9*3^24*m) ↔ P (4646848467415 + 3^27*m) := arm hp d155.1 d155.2 (by norm_num)
  have up9 : P (9*(88118015382091 + 2^9*3^24*m) - 1) ↔ P (376394725860614 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d156.1 d156.2 (by norm_num)
  have q10 : P (586790860750939 + 2^26*3^15*m) ↔ P (9*(586790860750939 + 2^26*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 586790860750939 26 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo10 : P (586790860750939 + 2^26*3^15*m) ↔ P (3387552532745312 + 3^33*m) := arm hp d157.1 d157.2 (by norm_num)
  have up10 : P (9*(586790860750939 + 2^26*3^15*m) - 1) ↔ P (4646848467415 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d158.1 d158.2 (by norm_num)
  have q11 : P (549495968366674 + 2^37*3^8*m) ↔ P (9*(549495968366674 + 2^37*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 549495968366674 37 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo11 : P (549495968366674 + 2^37*3^8*m) ↔ P (3387552532745312 + 3^33*m) := arm hp d159.1 d159.2 (by norm_num)
  have up11 : P (9*(549495968366674 + 2^37*3^8*m) - 1) ↔ P (13940545402244 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d160.1 d160.2 (by norm_num)
  have q12 : P (7343167948507 + 2^7*3^23*m) ↔ P (9*(7343167948507 + 2^7*3^23*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7343167948507 7 23 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo12 : P (7343167948507 + 2^7*3^23*m) ↔ P (13940545402246 + 3^28*m) := arm hp d161.1 d161.2 (by norm_num)
  have up12 : P (9*(7343167948507 + 2^7*3^23*m) - 1) ↔ P (13940545402244 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d162.1 d162.2 (by norm_num)
  have L10 := lab_odd hp 22 (39 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(39 + 64*m)) ↔ P (13940545402253 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(39 + 64*m) = 3671583974255 + 2^6*3^23*m by ring]
    exact arm hp d163.1 d163.2 (by norm_num)
  have L20 := lab_odd hp 23 (39 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(39 + 64*m)) ↔ P (13940545402246 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(39 + 64*m) = 11014751922761 + 2^6*3^24*m by ring]
    exact arm hp d164.1 d164.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((lo7.symm.trans (q7.trans up7)).trans
    ((lo8.symm.trans (q8.trans up8)).trans
    ((up9.symm.trans (q9.symm.trans lo9)).trans
    ((up10.symm.trans (q10.symm.trans lo10)).trans
    ((lo11.symm.trans (q11.trans up11)).trans
    ((up12.symm.trans (q12.symm.trans lo12)))))))))))))).trans L2.symm)

/-- The class `n = 23 mod 64` of height 46: 3 parents link the two labels. -/
theorem cls12 (i m : ℕ) (h : 272 + 432*i = 2^46*(23 + 64*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(23 + 64*m)) ↔ P (1 + 2^47*(23 + 64*m)) := by
  have hsrc : 272 + 432*i = 2^46*23 + 2^52*m := by rw [h]; ring
  have q1 : P (86514037162075 + 2^24*3^15*m) ↔ P (9*(86514037162075 + 2^24*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 86514037162075 24 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (86514037162075 + 2^24*3^15*m) ↔ P (221976376789783 + 3^31*m) := arm hp d165.1 d165.2 (by norm_num)
  have up1 : P (9*(86514037162075 + 2^24*3^15*m) - 1) ↔ P (24664041865538 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d166.1 d166.2 (by norm_num)
  have q2 : P (512097540637195 + 2^44*3^4*m) ↔ P (9*(512097540637195 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 512097540637195 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (512097540637195 + 2^44*3^4*m) ↔ P (221976376789783 + 3^31*m) := arm hp d167.1 d167.2 (by norm_num)
  have up2 : P (9*(512097540637195 + 2^44*3^4*m) - 1) ↔ P (101498114674 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d168.1 d168.2 (by norm_num)
  have q3 : P (486092587401460 + 2^36*3^9*m) ↔ P (9*(486092587401460 + 2^36*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 486092587401460 36 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (486092587401460 + 2^36*3^9*m) ↔ P (101498114674 + 3^24*m) := arm hp d169.1 d169.2 (by norm_num)
  have up3 : P (9*(486092587401460 + 2^36*3^9*m) - 1) ↔ P (8221347288506 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d170.1 d170.2 (by norm_num)
  have L10 := lab_odd hp 22 (23 + 64*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(23 + 64*m)) ↔ P (24664041865538 + 3^29*m) := by
    rw [L10, show 2 + 3^23*(23 + 64*m) = 2165293113023 + 2^6*3^23*m by ring]
    exact arm hp d171.1 d171.2 (by norm_num)
  have L20 := lab_odd hp 23 (23 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(23 + 64*m)) ↔ P (8221347288506 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(23 + 64*m) = 6495879339065 + 2^6*3^24*m by ring]
    exact arm hp d172.1 d172.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 55 mod 128` of height 46: 5 parents link the two labels. -/
theorem cls13 (i m : ℕ) (h : 272 + 432*i = 2^46*(55 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(55 + 128*m)) ↔ P (1 + 2^47*(55 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^46*55 + 2^53*m := by rw [h]; ring
  have q1 : P (1224581075436052 + 2^45*3^4*m) ↔ P (9*(1224581075436052 + 2^45*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1224581075436052 45 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1224581075436052 + 2^45*3^4*m) ↔ P (4494683017 + 3^21*m) := arm hp d173.1 d173.2 (by norm_num)
  have up1 : P (9*(1224581075436052 + 2^45*3^4*m) - 1) ↔ P (29489615273990 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d174.1 d174.2 (by norm_num)
  have q2 : P (1009023713236 + 2^30*3^7*m) ↔ P (9*(1009023713236 + 2^30*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1009023713236 30 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (1009023713236 + 2^30*3^7*m) ↔ P (9829871757992 + 3^28*m) := arm hp d175.1 d175.2 (by norm_num)
  have up2 : P (9*(1009023713236 + 2^30*3^7*m) - 1) ↔ P (4494683017 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d176.1 d176.2 (by norm_num)
  have q3 : P (871796488274002 + 2^35*3^10*m) ↔ P (9*(871796488274002 + 2^35*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 871796488274002 35 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (871796488274002 + 2^35*3^10*m) ↔ P (2388658837192066 + 3^33*m) := arm hp d177.1 d177.2 (by norm_num)
  have up3 : P (9*(871796488274002 + 2^35*3^10*m) - 1) ↔ P (9829871757992 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d178.1 d178.2 (by norm_num)
  have q4 : P (930966269460571 + 2^24*3^17*m) ↔ P (9*(930966269460571 + 2^24*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 930966269460571 24 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (930966269460571 + 2^24*3^17*m) ↔ P (2388658837192066 + 3^33*m) := arm hp d179.1 d179.2 (by norm_num)
  have up4 : P (9*(930966269460571 + 2^24*3^17*m) - 1) ↔ P (88468845821930 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d180.1 d180.2 (by norm_num)
  have q5 : P (10355749670971 + 2^8*3^23*m) ↔ P (9*(10355749670971 + 2^8*3^23*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10355749670971 8 23 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (10355749670971 + 2^8*3^23*m) ↔ P (3276623919331 + 3^27*m) := arm hp d181.1 d181.2 (by norm_num)
  have up5 : P (9*(10355749670971 + 2^8*3^23*m) - 1) ↔ P (88468845821930 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d182.1 d182.2 (by norm_num)
  have L10 := lab_odd hp 22 (55 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(55 + 128*m)) ↔ P (29489615273990 + 3^29*m) := by
    rw [L10, show 2 + 3^23*(55 + 128*m) = 5177874835487 + 2^7*3^23*m by ring]
    exact arm hp d183.1 d183.2 (by norm_num)
  have L20 := lab_odd hp 23 (55 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(55 + 128*m)) ↔ P (3276623919331 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(55 + 128*m) = 15533624506457 + 2^7*3^24*m by ring]
    exact arm hp d184.1 d184.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5))))))).trans L2.symm)

/-- The class `n = 119 mod 128` of height 46: 2 parents link the two labels. -/
theorem cls14 (i m : ℕ) (h : 272 + 432*i = 2^46*(119 + 128*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^45*(119 + 128*m)) ↔ P (1 + 2^47*(119 + 128*m)) := by
  have hsrc : 272 + 432*i = 2^46*119 + 2^53*m := by rw [h]; ring
  have q1 : P (838333592764507 + 2^37*3^8*m) ↔ P (9*(838333592764507 + 2^37*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 838333592764507 37 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (838333592764507 + 2^37*3^8*m) ↔ P (1722729706823389 + 3^32*m) := arm hp d185.1 d185.2 (by norm_num)
  have up1 : P (9*(838333592764507 + 2^37*3^8*m) - 1) ↔ P (21268267985477 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d186.1 d186.2 (by norm_num)
  have q2 : P (2122031906685163 + 2^32*3^12*m) ↔ P (9*(2122031906685163 + 2^32*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2122031906685163 32 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (2122031906685163 + 2^32*3^12*m) ↔ P (21268267985474 + 3^28*m) := arm hp d187.1 d187.2 (by norm_num)
  have up2 : P (9*(2122031906685163 + 2^32*3^12*m) - 1) ↔ P (1722729706823389 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d188.1 d188.2 (by norm_num)
  have L10 := lab_odd hp 22 (119 + 128*m)
  rw [show 2*22+1 = 45 by norm_num, show 22+1 = 23 by norm_num] at L10
  have L1 : P (1 + 2^45*(119 + 128*m)) ↔ P (21268267985477 + 3^28*m) := by
    rw [L10, show 2 + 3^23*(119 + 128*m) = 11203038280415 + 2^7*3^23*m by ring]
    exact arm hp d189.1 d189.2 (by norm_num)
  have L20 := lab_odd hp 23 (119 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(119 + 128*m)) ↔ P (21268267985474 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(119 + 128*m) = 33609114841241 + 2^7*3^24*m by ring]
    exact arm hp d190.1 d190.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 46, every physical cofactor.** -/
theorem q303_a46 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^46*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 46 n (by norm_num) h, show 46-1 = 45 by norm_num,
    show 46+1 = 47 by norm_num]
  rcases (show n % 8 = 1 ∨ n % 8 = 5 ∨ n % 16 = 15 ∨ n % 32 = 3 ∨ n % 32 = 27 ∨ n % 64 = 19 ∨ n % 64 = 51 ∨ n % 64 = 11 ∨ n % 64 = 43 ∨ n % 64 = 7 ∨ n % 64 = 39 ∨ n % 64 = 23 ∨ n % 128 = 55 ∨ n % 128 = 119 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls3 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls4 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 27 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls5 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls6 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 51 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls7 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls8 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 43 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls9 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls10 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 39 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls11 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls12 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 55 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls13 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 119 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls14 hp i m h below

end CollatzConjecture.ThreeSplit303A46
