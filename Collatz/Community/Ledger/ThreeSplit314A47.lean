import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 47, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `47` as
`X_47(n) ↔ X_51(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 11 dyadic classes `n = r mod 2^t` below, which partition them.
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^47 r`
(or `9c ≤ 1 + 2^51 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_314_47_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A47
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `115` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[42] 89060441849947 = 463255047213448 ∧ oddc 42 89060441849947 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[45] 2137450604398658 = 5719198113746 ∧ oddc 45 2137450604398658 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d100 : shortcutStep^[44] 233783659854379 = 101337041577836 ∧ oddc 44 233783659854379 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d101 : shortcutStep^[44] 2104052938689410 = 46336095829 ∧ oddc 44 2104052938689410 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d102 : shortcutStep^[35] 8987429251842130 = 24624901103414158 ∧ oddc 35 8987429251842130 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d103 : shortcutStep^[35] 80886863266579169 = 101337041577836 ∧ oddc 35 80886863266579169 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d104 : shortcutStep^[24] 9597415905165403 = 24624901103414158 ∧ oddc 24 9597415905165403 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d105 : shortcutStep^[24] 86376743146488626 = 912033374200526 ∧ oddc 24 86376743146488626 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d106 : shortcutStep^[8] 106758364789819 = 33779013859279 ∧ oddc 8 106758364789819 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d107 : shortcutStep^[8] 960825283108370 = 912033374200526 ∧ oddc 8 960825283108370 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d108 : shortcutStep^[7] 17793060798305 = 33779013859286 ∧ oddc 7 17793060798305 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d109 : shortcutStep^[7] 160137547184729 = 33779013859279 ∧ oddc 7 160137547184729 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[2] 282429536483 = 635466457088 ∧ oddc 2 282429536483 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d110 : shortcutStep^[40] 7157537228980891 = 22698067513909 ∧ oddc 40 7157537228980891 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d111 : shortcutStep^[40] 64417835060828018 = 22698067513913 ∧ oddc 40 64417835060828018 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d112 : shortcutStep^[40] 21472611686940916 = 22698067513913 ∧ oddc 40 21472611686940916 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d113 : shortcutStep^[40] 193253505182468243 = 204282607625162 ∧ oddc 40 193253505182468243 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d114 : shortcutStep^[7] 35868551133089 = 22698067513909 ∧ oddc 7 35868551133089 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d115 : shortcutStep^[7] 322816960197785 = 204282607625162 ∧ oddc 7 322816960197785 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[2] 2541865828331 = 5719198113746 ∧ oddc 2 2541865828331 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[48] 1108307720798587 = 3336198899687 ∧ oddc 48 1108307720798587 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[48] 9974769487187282 = 270232110874322 ∧ oddc 48 9974769487187282 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[21] 1066379545018738 = 3336198899683 ∧ oddc 21 1066379545018738 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[21] 9597415905168641 = 270232110874322 ∧ oddc 21 9597415905168641 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[33] 665735500136539 = 2432088997868383 ∧ oddc 33 665735500136539 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[33] 5991619501228850 = 3336198899683 ∧ oddc 33 5991619501228850 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[44] 623423092949074 = 2432088997868383 ∧ oddc 44 623423092949074 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[42] 801543976649522 = 635466457088 ∧ oddc 42 801543976649522 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[44] 5610807836541665 = 7296266993605127 ∧ oddc 44 5610807836541665 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[25] 631928619270226 = 7296266993605127 ∧ oddc 25 631928619270226 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[25] 5687357573432033 = 2432088997868360 ∧ oddc 25 5687357573432033 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[22] 710919696679003 = 2432088997868360 ∧ oddc 22 710919696679003 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[22] 6398277270111026 = 10008596699047 ∧ oddc 22 6398277270111026 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[4] 1977006755369 = 3336198899687 ∧ oddc 4 1977006755369 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[4] 17793060798305 = 10008596699047 ∧ oddc 4 17793060798305 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[48] 712483534800235 = 238299921407 ∧ oddc 48 712483534800235 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[48] 6412351813202114 = 79433307136 ∧ oddc 48 6412351813202114 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[38] 507227047723252 = 79433307136 ∧ oddc 38 507227047723252 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[37] 225434243432683 = 1389765141640385 ∧ oddc 37 225434243432683 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[38] 4565043429509267 = 6434097877961 ∧ oddc 38 4565043429509267 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[5] 847288609445 = 238299921407 ∧ oddc 5 847288609445 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[5] 7625597484989 = 6434097877961 ∧ oddc 5 7625597484989 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[48] 2612439627596155 = 873766378489 ∧ oddc 48 2612439627596155 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[48] 23511956648365394 = 1910927069753744 ∧ oddc 48 23511956648365394 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[19] 628402231885915 = 1910927069753744 ∧ oddc 19 628402231885915 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[19] 5655620086973234 = 7863897406394 ∧ oddc 19 5655620086973234 = 6 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[5] 3106724901293 = 873766378489 ∧ oddc 5 3106724901293 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[5] 27960524111621 = 7863897406394 ∧ oddc 5 27960524111621 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[41] 1352605460595355 = 6434097877961 ∧ oddc 41 1352605460595355 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[37] 2028908190894146 = 463255047213448 ∧ oddc 37 2028908190894146 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[41] 12173449145358194 = 238299921407 ∧ oddc 41 12173449145358194 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[41] 4057816381784596 = 238299921407 ∧ oddc 41 4057816381784596 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[41] 36520347436061363 = 19302293633876 ∧ oddc 41 36520347436061363 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[38] 4565043429507163 = 126642348531845606 ∧ oddc 38 4565043429507163 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[38] 41085390865564466 = 19302293633876 ∧ oddc 38 41085390865564466 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[49] 4274901208793170 = 126642348531845606 ∧ oddc 49 4274901208793170 = 34 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[49] 38474110879138529 = 14071372059093950 ∧ oddc 49 38474110879138529 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[19] 4627325525704795 = 14071372059093950 ∧ oddc 19 4627325525704795 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[19] 41645929731343154 = 521161928114591 ∧ oddc 19 41645929731343154 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[24] 5484237660094555 = 4690457353031303 ∧ oddc 24 5484237660094555 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[26] 80244904034386 = 1389765141640385 ∧ oddc 26 80244904034386 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[24] 49358138940850994 = 521161928114591 ∧ oddc 24 49358138940850994 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[27] 4874877920084050 = 4690457353031306 ∧ oddc 27 4874877920084050 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[27] 43873901280756449 = 4690457353031303 ∧ oddc 27 43873901280756449 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[46] 4809263859892306 = 4690457353031308 ∧ oddc 46 4809263859892306 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[46] 43283374739030753 = 4690457353031306 ∧ oddc 46 43283374739030753 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[35] 5135673858195547 = 4690457353031308 ∧ oddc 35 5135673858195547 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[35] 46221064723759922 = 6434097877958 ∧ oddc 35 46221064723759922 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[5] 68630377364885 = 6434097877958 ∧ oddc 5 68630377364885 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[45] 1335906627747931 = 23452286765157760 ∧ oddc 45 1335906627747931 = 31 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[45] 12023159649731378 = 1191499607030 ∧ oddc 45 12023159649731378 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[26] 722204136309473 = 51472783023716 ∧ oddc 26 722204136309473 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[40] 3381513651486955 = 7817428921719269 ∧ oddc 40 3381513651486955 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[40] 30433622863382594 = 23452286765157760 ∧ oddc 40 30433622863382594 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[29] 1203673560514642 = 7817428921719269 ∧ oddc 29 1203673560514642 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[29] 10833062044631777 = 289534404508121 ∧ oddc 29 10833062044631777 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[10] 1220095597598002 = 289534404508121 ∧ oddc 10 1220095597598002 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d65 : shortcutStep^[10] 10980860378382017 = 868603213524359 ∧ oddc 10 10980860378382017 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d66 : shortcutStep^[18] 1285368201584722 = 868603213524359 ∧ oddc 18 1285368201584722 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d67 : shortcutStep^[18] 11568313814262497 = 868603213524356 ∧ oddc 18 11568313814262497 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d68 : shortcutStep^[8] 305023899399499 = 32170489389791 ∧ oddc 8 305023899399499 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d69 : shortcutStep^[8] 2745215094595490 = 868603213524356 ∧ oddc 8 2745215094595490 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[18] 228509902504171 = 51472783023716 ∧ oddc 18 228509902504171 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d70 : shortcutStep^[25] 2031199133368411 = 7817428921719064 ∧ oddc 25 2031199133368411 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d71 : shortcutStep^[25] 18280792200315698 = 32170489389791 ∧ oddc 25 18280792200315698 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d72 : shortcutStep^[36] 1902101428961362 = 7817428921719064 ∧ oddc 36 1902101428961362 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d73 : shortcutStep^[36] 17118912860652257 = 96511468169371 ∧ oddc 36 17118912860652257 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d74 : shortcutStep^[6] 25418658283291 = 96511468169375 ∧ oddc 6 25418658283291 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d75 : shortcutStep^[6] 228767924549618 = 96511468169371 ∧ oddc 6 228767924549618 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d76 : shortcutStep^[5] 4236443047217 = 1191499607030 ∧ oddc 5 4236443047217 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d77 : shortcutStep^[5] 38127987424937 = 96511468169375 ∧ oddc 5 38127987424937 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d78 : shortcutStep^[44] 1269111296360980 = 27948756215 ∧ oddc 44 1269111296360980 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d79 : shortcutStep^[44] 11422001667248819 = 754616417786 ∧ oddc 44 11422001667248819 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[18] 2056589122537538 = 463255047213439 ∧ oddc 18 2056589122537538 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d80 : shortcutStep^[47] 376032976697467 = 27948756215 ∧ oddc 47 376032976697467 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d81 : shortcutStep^[47] 3384296790277202 = 2263849253344 ∧ oddc 47 3384296790277202 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d82 : shortcutStep^[45] 282024732522763 = 6791547760067 ∧ oddc 45 282024732522763 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d83 : shortcutStep^[45] 2538222592704866 = 2263849253344 ∧ oddc 45 2538222592704866 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d84 : shortcutStep^[6] 5366161193141 = 754616417786 ∧ oddc 6 5366161193141 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d85 : shortcutStep^[6] 48295450738253 = 6791547760067 ∧ oddc 6 48295450738253 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d86 : shortcutStep^[49] 12112220091580795 = 675183110650 ∧ oddc 49 12112220091580795 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d87 : shortcutStep^[49] 109009980824227154 = 39868887500766665 ∧ oddc 49 109009980824227154 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d88 : shortcutStep^[20] 2913501256925275 = 39868887500766665 ∧ oddc 20 2913501256925275 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d89 : shortcutStep^[20] 26221511312327474 = 54689831962643 ∧ oddc 20 26221511312327474 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[45] 237494511599851 = 463255047213439 ∧ oddc 45 237494511599851 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d90 : shortcutStep^[6] 14403906360533 = 675183110650 ∧ oddc 6 14403906360533 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d91 : shortcutStep^[6] 129635157244781 = 54689831962643 ∧ oddc 6 129635157244781 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d92 : shortcutStep^[39] 1747115386602139 = 3693648781792 ∧ oddc 39 1747115386602139 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d93 : shortcutStep^[39] 15724038479419250 = 1231216260598 ∧ oddc 39 15724038479419250 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d94 : shortcutStep^[36] 5896514429780212 = 1231216260598 ∧ oddc 36 5896514429780212 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d95 : shortcutStep^[36] 53068629868021907 = 99728517108350 ∧ oddc 36 53068629868021907 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d96 : shortcutStep^[6] 8755315630913 = 3693648781792 ∧ oddc 6 8755315630913 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d97 : shortcutStep^[6] 78797840678201 = 99728517108350 ∧ oddc 6 78797840678201 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d98 : shortcutStep^[38] 7988826001638772 = 46336095829 ∧ oddc 38 7988826001638772 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d99 : shortcutStep^[38] 71899434014748947 = 33779013859286 ∧ oddc 38 71899434014748947 = 17 := by decide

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

/-! ## The classes -/

/-- The class `n = 1 mod 4` of height 47: 5 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^47*(1 + 4*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(1 + 4*m)) ↔ P (1 + 2^51*(1 + 4*m)) := by
  have hsrc : 736 + 2592*k = 2^51*1 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (89060441849947 + 2^42*3^4*m) ↔ P (9*(89060441849947 + 2^42*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 89060441849947 42 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (89060441849947 + 2^42*3^4*m) ↔ P (463255047213448 + 3^32*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(89060441849947 + 2^42*3^4*m) - 1) ↔ P (635466457088 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (225434243432683 + 2^37*3^8*m) ↔ P (9*(225434243432683 + 2^37*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 225434243432683 37 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (225434243432683 + 2^37*3^8*m) ↔ P (1389765141640385 + 3^33*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(225434243432683 + 2^37*3^8*m) - 1) ↔ P (463255047213448 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (80244904034386 + 2^26*3^14*m) ↔ P (9*(80244904034386 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 80244904034386 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (80244904034386 + 2^26*3^14*m) ↔ P (1389765141640385 + 3^33*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(80244904034386 + 2^26*3^14*m) - 1) ↔ P (51472783023716 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (228509902504171 + 2^18*3^20*m) ↔ P (9*(228509902504171 + 2^18*3^20*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 228509902504171 18 20 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (228509902504171 + 2^18*3^20*m) ↔ P (51472783023716 + 3^30*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(228509902504171 + 2^18*3^20*m) - 1) ↔ P (463255047213439 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have q5 : P (237494511599851 + 2^45*3^3*m) ↔ P (9*(237494511599851 + 2^45*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 237494511599851 45 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (237494511599851 + 2^45*3^3*m) ↔ P (463255047213439 + 3^32*m) := arm hp d9.1 d9.2 (by norm_num)
  have up5 : P (9*(237494511599851 + 2^45*3^3*m) - 1) ↔ P (5719198113746 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have L10 := lab_odd hp 23 (1 + 4*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(1 + 4*m)) ↔ P (635466457088 + 3^26*m) := by
    rw [L10, show 2 + 3^24*(1 + 4*m) = 282429536483 + 2^2*3^24*m by ring]
    exact arm hp d11.1 d11.2 (by norm_num)
  have L20 := lab_odd hp 25 (1 + 4*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(1 + 4*m)) ↔ P (5719198113746 + 3^28*m) := by
    rw [L20, show 2 + 3^26*(1 + 4*m) = 2541865828331 + 2^2*3^26*m by ring]
    exact arm hp d12.1 d12.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- The class `n = 7 mod 16` of height 47: 6 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^47*(7 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(7 + 16*m)) ↔ P (1 + 2^51*(7 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^51*7 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (1108307720798587 + 2^48*3^2*m) ↔ P (9*(1108307720798587 + 2^48*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1108307720798587 48 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1108307720798587 + 2^48*3^2*m) ↔ P (3336198899687 + 3^27*m) := arm hp d13.1 d13.2 (by norm_num)
  have up1 : P (9*(1108307720798587 + 2^48*3^2*m) - 1) ↔ P (270232110874322 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have q2 : P (1066379545018738 + 2^21*3^19*m) ↔ P (9*(1066379545018738 + 2^21*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1066379545018738 21 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (1066379545018738 + 2^21*3^19*m) ↔ P (3336198899683 + 3^27*m) := arm hp d15.1 d15.2 (by norm_num)
  have up2 : P (9*(1066379545018738 + 2^21*3^19*m) - 1) ↔ P (270232110874322 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q3 : P (665735500136539 + 2^33*3^11*m) ↔ P (9*(665735500136539 + 2^33*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 665735500136539 33 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (665735500136539 + 2^33*3^11*m) ↔ P (2432088997868383 + 3^33*m) := arm hp d17.1 d17.2 (by norm_num)
  have up3 : P (9*(665735500136539 + 2^33*3^11*m) - 1) ↔ P (3336198899683 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q4 : P (623423092949074 + 2^44*3^4*m) ↔ P (9*(623423092949074 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 623423092949074 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (623423092949074 + 2^44*3^4*m) ↔ P (2432088997868383 + 3^33*m) := arm hp d19.1 d19.2 (by norm_num)
  have up4 : P (9*(623423092949074 + 2^44*3^4*m) - 1) ↔ P (7296266993605127 + 3^34*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have q5 : P (631928619270226 + 2^25*3^16*m) ↔ P (9*(631928619270226 + 2^25*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 631928619270226 25 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (631928619270226 + 2^25*3^16*m) ↔ P (7296266993605127 + 3^34*m) := arm hp d21.1 d21.2 (by norm_num)
  have up5 : P (9*(631928619270226 + 2^25*3^16*m) - 1) ↔ P (2432088997868360 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q6 : P (710919696679003 + 2^22*3^18*m) ↔ P (9*(710919696679003 + 2^22*3^18*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 710919696679003 22 18 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (710919696679003 + 2^22*3^18*m) ↔ P (2432088997868360 + 3^33*m) := arm hp d23.1 d23.2 (by norm_num)
  have up6 : P (9*(710919696679003 + 2^22*3^18*m) - 1) ↔ P (10008596699047 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have L10 := lab_odd hp 23 (7 + 16*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(7 + 16*m)) ↔ P (3336198899687 + 3^27*m) := by
    rw [L10, show 2 + 3^24*(7 + 16*m) = 1977006755369 + 2^4*3^24*m by ring]
    exact arm hp d25.1 d25.2 (by norm_num)
  have L20 := lab_odd hp 25 (7 + 16*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(7 + 16*m)) ↔ P (10008596699047 + 3^28*m) := by
    rw [L20, show 2 + 3^26*(7 + 16*m) = 17793060798305 + 2^4*3^26*m by ring]
    exact arm hp d26.1 d26.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((lo6.symm.trans (q6.trans up6)))))))).trans L2.symm)

/-- The class `n = 3 mod 32` of height 47: 2 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^47*(3 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(3 + 32*m)) ↔ P (1 + 2^51*(3 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^51*3 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (712483534800235 + 2^48*3^3*m) ↔ P (9*(712483534800235 + 2^48*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 712483534800235 48 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (712483534800235 + 2^48*3^3*m) ↔ P (238299921407 + 3^26*m) := arm hp d27.1 d27.2 (by norm_num)
  have up1 : P (9*(712483534800235 + 2^48*3^3*m) - 1) ↔ P (79433307136 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q2 : P (507227047723252 + 2^38*3^9*m) ↔ P (9*(507227047723252 + 2^38*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 507227047723252 38 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (507227047723252 + 2^38*3^9*m) ↔ P (79433307136 + 3^25*m) := arm hp d29.1 d29.2 (by norm_num)
  have up2 : P (9*(507227047723252 + 2^38*3^9*m) - 1) ↔ P (6434097877961 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have L10 := lab_odd hp 23 (3 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(3 + 32*m)) ↔ P (238299921407 + 3^26*m) := by
    rw [L10, show 2 + 3^24*(3 + 32*m) = 847288609445 + 2^5*3^24*m by ring]
    exact arm hp d31.1 d31.2 (by norm_num)
  have L20 := lab_odd hp 25 (3 + 32*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(3 + 32*m)) ↔ P (6434097877961 + 3^29*m) := by
    rw [L20, show 2 + 3^26*(3 + 32*m) = 7625597484989 + 2^5*3^26*m by ring]
    exact arm hp d32.1 d32.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)))).trans L2.symm)

/-- The class `n = 11 mod 32` of height 47: 2 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^47*(11 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(11 + 32*m)) ↔ P (1 + 2^51*(11 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^51*11 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (2612439627596155 + 2^48*3^3*m) ↔ P (9*(2612439627596155 + 2^48*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2612439627596155 48 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (2612439627596155 + 2^48*3^3*m) ↔ P (873766378489 + 3^26*m) := arm hp d33.1 d33.2 (by norm_num)
  have up1 : P (9*(2612439627596155 + 2^48*3^3*m) - 1) ↔ P (1910927069753744 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have q2 : P (628402231885915 + 2^19*3^20*m) ↔ P (9*(628402231885915 + 2^19*3^20*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 628402231885915 19 20 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (628402231885915 + 2^19*3^20*m) ↔ P (1910927069753744 + 3^33*m) := arm hp d35.1 d35.2 (by norm_num)
  have up2 : P (9*(628402231885915 + 2^19*3^20*m) - 1) ↔ P (7863897406394 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have L10 := lab_odd hp 23 (11 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(11 + 32*m)) ↔ P (873766378489 + 3^26*m) := by
    rw [L10, show 2 + 3^24*(11 + 32*m) = 3106724901293 + 2^5*3^24*m by ring]
    exact arm hp d37.1 d37.2 (by norm_num)
  have L20 := lab_odd hp 25 (11 + 32*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(11 + 32*m)) ↔ P (7863897406394 + 3^28*m) := by
    rw [L20, show 2 + 3^26*(11 + 32*m) = 27960524111621 + 2^5*3^26*m by ring]
    exact arm hp d38.1 d38.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)))).trans L2.symm)

/-- The class `n = 27 mod 32` of height 47: 9 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^47*(27 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(27 + 32*m)) ↔ P (1 + 2^51*(27 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^51*27 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (1352605460595355 + 2^41*3^6*m) ↔ P (9*(1352605460595355 + 2^41*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1352605460595355 41 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1352605460595355 + 2^41*3^6*m) ↔ P (6434097877961 + 3^27*m) := arm hp d39.1 d39.2 (by norm_num)
  have up1 : P (9*(1352605460595355 + 2^41*3^6*m) - 1) ↔ P (238299921407 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q2 : P (4057816381784596 + 2^41*3^7*m) ↔ P (9*(4057816381784596 + 2^41*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4057816381784596 41 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (4057816381784596 + 2^41*3^7*m) ↔ P (238299921407 + 3^24*m) := arm hp d41.1 d41.2 (by norm_num)
  have up2 : P (9*(4057816381784596 + 2^41*3^7*m) - 1) ↔ P (19302293633876 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have q3 : P (4565043429507163 + 2^38*3^9*m) ↔ P (9*(4565043429507163 + 2^38*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4565043429507163 38 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (4565043429507163 + 2^38*3^9*m) ↔ P (126642348531845606 + 3^36*m) := arm hp d43.1 d43.2 (by norm_num)
  have up3 : P (9*(4565043429507163 + 2^38*3^9*m) - 1) ↔ P (19302293633876 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d44.1 d44.2 (by norm_num)
  have q4 : P (4274901208793170 + 2^49*3^2*m) ↔ P (9*(4274901208793170 + 2^49*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4274901208793170 49 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (4274901208793170 + 2^49*3^2*m) ↔ P (126642348531845606 + 3^36*m) := arm hp d45.1 d45.2 (by norm_num)
  have up4 : P (9*(4274901208793170 + 2^49*3^2*m) - 1) ↔ P (14071372059093950 + 3^34*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have q5 : P (4627325525704795 + 2^19*3^21*m) ↔ P (9*(4627325525704795 + 2^19*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4627325525704795 19 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (4627325525704795 + 2^19*3^21*m) ↔ P (14071372059093950 + 3^34*m) := arm hp d47.1 d47.2 (by norm_num)
  have up5 : P (9*(4627325525704795 + 2^19*3^21*m) - 1) ↔ P (521161928114591 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q6 : P (5484237660094555 + 2^24*3^18*m) ↔ P (9*(5484237660094555 + 2^24*3^18*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 5484237660094555 24 18 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (5484237660094555 + 2^24*3^18*m) ↔ P (4690457353031303 + 3^33*m) := arm hp d49.1 d49.2 (by norm_num)
  have up6 : P (9*(5484237660094555 + 2^24*3^18*m) - 1) ↔ P (521161928114591 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have q7 : P (4874877920084050 + 2^27*3^16*m) ↔ P (9*(4874877920084050 + 2^27*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4874877920084050 27 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (4874877920084050 + 2^27*3^16*m) ↔ P (4690457353031306 + 3^33*m) := arm hp d51.1 d51.2 (by norm_num)
  have up7 : P (9*(4874877920084050 + 2^27*3^16*m) - 1) ↔ P (4690457353031303 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have q8 : P (4809263859892306 + 2^46*3^4*m) ↔ P (9*(4809263859892306 + 2^46*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4809263859892306 46 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (4809263859892306 + 2^46*3^4*m) ↔ P (4690457353031308 + 3^33*m) := arm hp d53.1 d53.2 (by norm_num)
  have up8 : P (9*(4809263859892306 + 2^46*3^4*m) - 1) ↔ P (4690457353031306 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d54.1 d54.2 (by norm_num)
  have q9 : P (5135673858195547 + 2^35*3^11*m) ↔ P (9*(5135673858195547 + 2^35*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 5135673858195547 35 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (5135673858195547 + 2^35*3^11*m) ↔ P (4690457353031308 + 3^33*m) := arm hp d55.1 d55.2 (by norm_num)
  have up9 : P (9*(5135673858195547 + 2^35*3^11*m) - 1) ↔ P (6434097877958 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d56.1 d56.2 (by norm_num)
  have L10 := lab_odd hp 23 (27 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(27 + 32*m)) ↔ P (6434097877961 + 3^27*m) := by
    rw [L10, show 2 + 3^24*(27 + 32*m) = 7625597484989 + 2^5*3^24*m by ring]
    exact arm hp d32.1 d32.2 (by norm_num)
  have L20 := lab_odd hp 25 (27 + 32*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(27 + 32*m)) ↔ P (6434097877958 + 3^27*m) := by
    rw [L20, show 2 + 3^26*(27 + 32*m) = 68630377364885 + 2^5*3^26*m by ring]
    exact arm hp d57.1 d57.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((up7.symm.trans (q7.symm.trans lo7)).trans
    ((up8.symm.trans (q8.symm.trans lo8)).trans
    ((lo9.symm.trans (q9.trans up9))))))))))).trans L2.symm)

/-- The class `n = 15 mod 32` of height 47: 9 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^47*(15 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(15 + 32*m)) ↔ P (1 + 2^51*(15 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^51*15 + 2^56*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (1335906627747931 + 2^45*3^4*m) ↔ P (9*(1335906627747931 + 2^45*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1335906627747931 45 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1335906627747931 + 2^45*3^4*m) ↔ P (23452286765157760 + 3^35*m) := arm hp d58.1 d58.2 (by norm_num)
  have up1 : P (9*(1335906627747931 + 2^45*3^4*m) - 1) ↔ P (1191499607030 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d59.1 d59.2 (by norm_num)
  have q2 : P (3381513651486955 + 2^40*3^8*m) ↔ P (9*(3381513651486955 + 2^40*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 3381513651486955 40 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (3381513651486955 + 2^40*3^8*m) ↔ P (7817428921719269 + 3^34*m) := arm hp d60.1 d60.2 (by norm_num)
  have up2 : P (9*(3381513651486955 + 2^40*3^8*m) - 1) ↔ P (23452286765157760 + 3^35*m) :=
    up hp (by norm_num) (by norm_num) d61.1 d61.2 (by norm_num)
  have q3 : P (1203673560514642 + 2^29*3^14*m) ↔ P (9*(1203673560514642 + 2^29*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1203673560514642 29 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (1203673560514642 + 2^29*3^14*m) ↔ P (7817428921719269 + 3^34*m) := arm hp d62.1 d62.2 (by norm_num)
  have up3 : P (9*(1203673560514642 + 2^29*3^14*m) - 1) ↔ P (289534404508121 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d63.1 d63.2 (by norm_num)
  have q4 : P (1220095597598002 + 2^10*3^26*m) ↔ P (9*(1220095597598002 + 2^10*3^26*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1220095597598002 10 26 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (1220095597598002 + 2^10*3^26*m) ↔ P (289534404508121 + 3^31*m) := arm hp d64.1 d64.2 (by norm_num)
  have up4 : P (9*(1220095597598002 + 2^10*3^26*m) - 1) ↔ P (868603213524359 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d65.1 d65.2 (by norm_num)
  have q5 : P (1285368201584722 + 2^18*3^21*m) ↔ P (9*(1285368201584722 + 2^18*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1285368201584722 18 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (1285368201584722 + 2^18*3^21*m) ↔ P (868603213524359 + 3^32*m) := arm hp d66.1 d66.2 (by norm_num)
  have up5 : P (9*(1285368201584722 + 2^18*3^21*m) - 1) ↔ P (868603213524356 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d67.1 d67.2 (by norm_num)
  have q6 : P (305023899399499 + 2^8*3^26*m) ↔ P (9*(305023899399499 + 2^8*3^26*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 305023899399499 8 26 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (305023899399499 + 2^8*3^26*m) ↔ P (32170489389791 + 3^29*m) := arm hp d68.1 d68.2 (by norm_num)
  have up6 : P (9*(305023899399499 + 2^8*3^26*m) - 1) ↔ P (868603213524356 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d69.1 d69.2 (by norm_num)
  have q7 : P (2031199133368411 + 2^25*3^17*m) ↔ P (9*(2031199133368411 + 2^25*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2031199133368411 25 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (2031199133368411 + 2^25*3^17*m) ↔ P (7817428921719064 + 3^34*m) := arm hp d70.1 d70.2 (by norm_num)
  have up7 : P (9*(2031199133368411 + 2^25*3^17*m) - 1) ↔ P (32170489389791 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d71.1 d71.2 (by norm_num)
  have q8 : P (1902101428961362 + 2^36*3^10*m) ↔ P (9*(1902101428961362 + 2^36*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1902101428961362 36 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (1902101428961362 + 2^36*3^10*m) ↔ P (7817428921719064 + 3^34*m) := arm hp d72.1 d72.2 (by norm_num)
  have up8 : P (9*(1902101428961362 + 2^36*3^10*m) - 1) ↔ P (96511468169371 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d73.1 d73.2 (by norm_num)
  have q9 : P (25418658283291 + 2^6*3^25*m) ↔ P (9*(25418658283291 + 2^6*3^25*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 25418658283291 6 25 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (25418658283291 + 2^6*3^25*m) ↔ P (96511468169375 + 3^30*m) := arm hp d74.1 d74.2 (by norm_num)
  have up9 : P (9*(25418658283291 + 2^6*3^25*m) - 1) ↔ P (96511468169371 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d75.1 d75.2 (by norm_num)
  have L10 := lab_odd hp 23 (15 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(15 + 32*m)) ↔ P (1191499607030 + 3^26*m) := by
    rw [L10, show 2 + 3^24*(15 + 32*m) = 4236443047217 + 2^5*3^24*m by ring]
    exact arm hp d76.1 d76.2 (by norm_num)
  have L20 := lab_odd hp 25 (15 + 32*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(15 + 32*m)) ↔ P (96511468169375 + 3^30*m) := by
    rw [L20, show 2 + 3^26*(15 + 32*m) = 38127987424937 + 2^5*3^26*m by ring]
    exact arm hp d77.1 d77.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((up7.symm.trans (q7.symm.trans lo7)).trans
    ((lo8.symm.trans (q8.trans up8)).trans
    ((up9.symm.trans (q9.symm.trans lo9))))))))))).trans L2.symm)

/-- The class `n = 19 mod 64` of height 47: 3 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^47*(19 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(19 + 64*m)) ↔ P (1 + 2^51*(19 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^51*19 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (1269111296360980 + 2^44*3^5*m) ↔ P (9*(1269111296360980 + 2^44*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1269111296360980 44 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1269111296360980 + 2^44*3^5*m) ↔ P (27948756215 + 3^23*m) := arm hp d78.1 d78.2 (by norm_num)
  have up1 : P (9*(1269111296360980 + 2^44*3^5*m) - 1) ↔ P (754616417786 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d79.1 d79.2 (by norm_num)
  have q2 : P (376032976697467 + 2^47*3^2*m) ↔ P (9*(376032976697467 + 2^47*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 376032976697467 47 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (376032976697467 + 2^47*3^2*m) ↔ P (27948756215 + 3^23*m) := arm hp d80.1 d80.2 (by norm_num)
  have up2 : P (9*(376032976697467 + 2^47*3^2*m) - 1) ↔ P (2263849253344 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d81.1 d81.2 (by norm_num)
  have q3 : P (282024732522763 + 2^45*3^3*m) ↔ P (9*(282024732522763 + 2^45*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 282024732522763 45 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (282024732522763 + 2^45*3^3*m) ↔ P (6791547760067 + 3^28*m) := arm hp d82.1 d82.2 (by norm_num)
  have up3 : P (9*(282024732522763 + 2^45*3^3*m) - 1) ↔ P (2263849253344 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d83.1 d83.2 (by norm_num)
  have L10 := lab_odd hp 23 (19 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(19 + 64*m)) ↔ P (754616417786 + 3^26*m) := by
    rw [L10, show 2 + 3^24*(19 + 64*m) = 5366161193141 + 2^6*3^24*m by ring]
    exact arm hp d84.1 d84.2 (by norm_num)
  have L20 := lab_odd hp 25 (19 + 64*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(19 + 64*m)) ↔ P (6791547760067 + 3^28*m) := by
    rw [L20, show 2 + 3^26*(19 + 64*m) = 48295450738253 + 2^6*3^26*m by ring]
    exact arm hp d85.1 d85.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The class `n = 51 mod 64` of height 47: 2 parents link the two labels. -/
theorem cls8 (k m : ℕ) (h : 46 + 162*k = 2^47*(51 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(51 + 64*m)) ↔ P (1 + 2^51*(51 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^51*51 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (12112220091580795 + 2^49*3^3*m) ↔ P (9*(12112220091580795 + 2^49*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 12112220091580795 49 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (12112220091580795 + 2^49*3^3*m) ↔ P (675183110650 + 3^25*m) := arm hp d86.1 d86.2 (by norm_num)
  have up1 : P (9*(12112220091580795 + 2^49*3^3*m) - 1) ↔ P (39868887500766665 + 3^35*m) :=
    up hp (by norm_num) (by norm_num) d87.1 d87.2 (by norm_num)
  have q2 : P (2913501256925275 + 2^20*3^20*m) ↔ P (9*(2913501256925275 + 2^20*3^20*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2913501256925275 20 20 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (2913501256925275 + 2^20*3^20*m) ↔ P (39868887500766665 + 3^35*m) := arm hp d88.1 d88.2 (by norm_num)
  have up2 : P (9*(2913501256925275 + 2^20*3^20*m) - 1) ↔ P (54689831962643 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d89.1 d89.2 (by norm_num)
  have L10 := lab_odd hp 23 (51 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(51 + 64*m)) ↔ P (675183110650 + 3^25*m) := by
    rw [L10, show 2 + 3^24*(51 + 64*m) = 14403906360533 + 2^6*3^24*m by ring]
    exact arm hp d90.1 d90.2 (by norm_num)
  have L20 := lab_odd hp 25 (51 + 64*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(51 + 64*m)) ↔ P (54689831962643 + 3^29*m) := by
    rw [L20, show 2 + 3^26*(51 + 64*m) = 129635157244781 + 2^6*3^26*m by ring]
    exact arm hp d91.1 d91.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)))).trans L2.symm)

/-- The class `n = 31 mod 64` of height 47: 2 parents link the two labels. -/
theorem cls9 (k m : ℕ) (h : 46 + 162*k = 2^47*(31 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(31 + 64*m)) ↔ P (1 + 2^51*(31 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^51*31 + 2^57*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (1747115386602139 + 2^39*3^8*m) ↔ P (9*(1747115386602139 + 2^39*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1747115386602139 39 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1747115386602139 + 2^39*3^8*m) ↔ P (3693648781792 + 3^27*m) := arm hp d92.1 d92.2 (by norm_num)
  have up1 : P (9*(1747115386602139 + 2^39*3^8*m) - 1) ↔ P (1231216260598 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d93.1 d93.2 (by norm_num)
  have q2 : P (5896514429780212 + 2^36*3^11*m) ↔ P (9*(5896514429780212 + 2^36*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 5896514429780212 36 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (5896514429780212 + 2^36*3^11*m) ↔ P (1231216260598 + 3^26*m) := arm hp d94.1 d94.2 (by norm_num)
  have up2 : P (9*(5896514429780212 + 2^36*3^11*m) - 1) ↔ P (99728517108350 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d95.1 d95.2 (by norm_num)
  have L10 := lab_odd hp 23 (31 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(31 + 64*m)) ↔ P (3693648781792 + 3^27*m) := by
    rw [L10, show 2 + 3^24*(31 + 64*m) = 8755315630913 + 2^6*3^24*m by ring]
    exact arm hp d96.1 d96.2 (by norm_num)
  have L20 := lab_odd hp 25 (31 + 64*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(31 + 64*m)) ↔ P (99728517108350 + 3^30*m) := by
    rw [L20, show 2 + 3^26*(31 + 64*m) = 78797840678201 + 2^6*3^26*m by ring]
    exact arm hp d97.1 d97.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)))).trans L2.symm)

/-- The class `n = 63 mod 128` of height 47: 5 parents link the two labels. -/
theorem cls10 (k m : ℕ) (h : 46 + 162*k = 2^47*(63 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(63 + 128*m)) ↔ P (1 + 2^51*(63 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^51*63 + 2^58*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (7988826001638772 + 2^38*3^10*m) ↔ P (9*(7988826001638772 + 2^38*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7988826001638772 38 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (7988826001638772 + 2^38*3^10*m) ↔ P (46336095829 + 3^23*m) := arm hp d98.1 d98.2 (by norm_num)
  have up1 : P (9*(7988826001638772 + 2^38*3^10*m) - 1) ↔ P (33779013859286 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d99.1 d99.2 (by norm_num)
  have q2 : P (233783659854379 + 2^44*3^3*m) ↔ P (9*(233783659854379 + 2^44*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 233783659854379 44 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (233783659854379 + 2^44*3^3*m) ↔ P (101337041577836 + 3^30*m) := arm hp d100.1 d100.2 (by norm_num)
  have up2 : P (9*(233783659854379 + 2^44*3^3*m) - 1) ↔ P (46336095829 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d101.1 d101.2 (by norm_num)
  have q3 : P (8987429251842130 + 2^35*3^12*m) ↔ P (9*(8987429251842130 + 2^35*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 8987429251842130 35 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (8987429251842130 + 2^35*3^12*m) ↔ P (24624901103414158 + 3^35*m) := arm hp d102.1 d102.2 (by norm_num)
  have up3 : P (9*(8987429251842130 + 2^35*3^12*m) - 1) ↔ P (101337041577836 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d103.1 d103.2 (by norm_num)
  have q4 : P (9597415905165403 + 2^24*3^19*m) ↔ P (9*(9597415905165403 + 2^24*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 9597415905165403 24 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (9597415905165403 + 2^24*3^19*m) ↔ P (24624901103414158 + 3^35*m) := arm hp d104.1 d104.2 (by norm_num)
  have up4 : P (9*(9597415905165403 + 2^24*3^19*m) - 1) ↔ P (912033374200526 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d105.1 d105.2 (by norm_num)
  have q5 : P (106758364789819 + 2^8*3^25*m) ↔ P (9*(106758364789819 + 2^8*3^25*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 106758364789819 8 25 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (106758364789819 + 2^8*3^25*m) ↔ P (33779013859279 + 3^29*m) := arm hp d106.1 d106.2 (by norm_num)
  have up5 : P (9*(106758364789819 + 2^8*3^25*m) - 1) ↔ P (912033374200526 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d107.1 d107.2 (by norm_num)
  have L10 := lab_odd hp 23 (63 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(63 + 128*m)) ↔ P (33779013859286 + 3^29*m) := by
    rw [L10, show 2 + 3^24*(63 + 128*m) = 17793060798305 + 2^7*3^24*m by ring]
    exact arm hp d108.1 d108.2 (by norm_num)
  have L20 := lab_odd hp 25 (63 + 128*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(63 + 128*m)) ↔ P (33779013859279 + 3^29*m) := by
    rw [L20, show 2 + 3^26*(63 + 128*m) = 160137547184729 + 2^7*3^26*m by ring]
    exact arm hp d109.1 d109.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5))))))).trans L2.symm)

/-- The class `n = 127 mod 128` of height 47: 2 parents link the two labels. -/
theorem cls11 (k m : ℕ) (h : 46 + 162*k = 2^47*(127 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^47*(127 + 128*m)) ↔ P (1 + 2^51*(127 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^51*127 + 2^58*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (7157537228980891 + 2^40*3^8*m) ↔ P (9*(7157537228980891 + 2^40*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7157537228980891 40 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (7157537228980891 + 2^40*3^8*m) ↔ P (22698067513909 + 3^28*m) := arm hp d110.1 d110.2 (by norm_num)
  have up1 : P (9*(7157537228980891 + 2^40*3^8*m) - 1) ↔ P (22698067513913 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d111.1 d111.2 (by norm_num)
  have q2 : P (21472611686940916 + 2^40*3^9*m) ↔ P (9*(21472611686940916 + 2^40*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 21472611686940916 40 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (21472611686940916 + 2^40*3^9*m) ↔ P (22698067513913 + 3^28*m) := arm hp d112.1 d112.2 (by norm_num)
  have up2 : P (9*(21472611686940916 + 2^40*3^9*m) - 1) ↔ P (204282607625162 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d113.1 d113.2 (by norm_num)
  have L10 := lab_odd hp 23 (127 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(127 + 128*m)) ↔ P (22698067513909 + 3^28*m) := by
    rw [L10, show 2 + 3^24*(127 + 128*m) = 35868551133089 + 2^7*3^24*m by ring]
    exact arm hp d114.1 d114.2 (by norm_num)
  have L20 := lab_odd hp 25 (127 + 128*m)
  rw [show 2*25+1 = 51 by norm_num, show 25+1 = 26 by norm_num] at L20
  have L2 : P (1 + 2^51*(127 + 128*m)) ↔ P (204282607625162 + 3^30*m) := by
    rw [L20, show 2 + 3^26*(127 + 128*m) = 322816960197785 + 2^7*3^26*m by ring]
    exact arm hp d115.1 d115.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 47, every physical cofactor.** -/
theorem q314_a47 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^47*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 47 n h]
  rcases (show n % 4 = 1 ∨ n % 16 = 7 ∨ n % 32 = 3 ∨ n % 32 = 11 ∨ n % 32 = 27 ∨ n % 32 = 15 ∨ n % 64 = 19 ∨ n % 64 = 51 ∨ n % 64 = 31 ∨ n % 128 = 63 ∨ n % 128 = 127 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 4*m := ⟨n/4, by clear h below hp; omega⟩
    exact cls1 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls2 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls3 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls4 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 27 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls5 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls6 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 19 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls7 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 51 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls8 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 31 + 64*m := ⟨n/64, by clear h below hp; omega⟩
    exact cls9 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 63 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls10 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 127 + 128*m := ⟨n/128, by clear h below hp; omega⟩
    exact cls11 hp k m h below

end CollatzConjecture.ThreeSplit314A47
