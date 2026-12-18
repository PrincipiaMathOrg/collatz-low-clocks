-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior2
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_193 (z : Nat) :
    Floor LowDonors (1530100100329181012595250 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568762643) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_195 (z : Nat) :
    Floor LowDonors (4482715137683145658930 + 11346476987588284514304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3710981158483) (alpha := 9393093476352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_196 (z : Nat) :
    Floor LowDonors (3223914614685348621018418 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705403068) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_198 (z : Nat) :
    Floor LowDonors (573787537623444867625522 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264589) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_199 (z : Nat) :
    Floor LowDonors (100747331708917544748082 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411728) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_200 (z : Nat) :
    Floor LowDonors (4298552819580462032523826 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803602043) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_203 (z : Nat) :
    Floor LowDonors (604483990253503200188722 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058797) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_204 (z : Nat) :
    Floor LowDonors (968266469739559705104178 + 2450839029319069455089664 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3206287720930441) (alpha := 8115632763568128)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_205 (z : Nat) :
    Floor LowDonors (537319102447557702095410 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450254) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_206 (z : Nat) :
    Floor LowDonors (1813451970760510114236466 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918578458) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_207 (z : Nat) :
    Floor LowDonors (8395610975768690237746 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056370) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_208 (z : Nat) :
    Floor LowDonors (3626903941532073711145522 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459298379) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_209 (z : Nat) :
    Floor LowDonors (47815628135432618619442 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056370) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_210 (z : Nat) :
    Floor LowDonors (537319102449204544538674 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901806474) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_211 (z : Nat) :
    Floor LowDonors (50373665854611979493170 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 162896292277) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_214 (z : Nat) :
    Floor LowDonors (268659551223524047283506 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449831) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_215 (z : Nat) :
    Floor LowDonors (170011122258634030890802 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4398199891530) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_216 (z : Nat) :
    Floor LowDonors (226681496344845331351858 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174739) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_218 (z : Nat) :
    Floor LowDonors (2040133467103608043620658 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940526) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_219 (z : Nat) :
    Floor LowDonors (1208967980505841718940466 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823419) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_220 (z : Nat) :
    Floor LowDonors (18890124695403775805746 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117564) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_221 (z : Nat) :
    Floor LowDonors (4080266934207219489620530 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396783) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_222 (z : Nat) :
    Floor LowDonors (50373665854410034287154 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823420) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_223 (z : Nat) :
    Floor LowDonors (604483990252921191753010 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762110) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_225 (z : Nat) :
    Floor LowDonors (2295150150491559562413106 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 475005588285531) (alpha := 1202315964973056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_226 (z : Nat) :
    Floor LowDonors (4298552819576325073048114 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598619) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_227 (z : Nat) :
    Floor LowDonors (21251390282329256757298 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264522) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_228 (z : Nat) :
    Floor LowDonors (302241995126460541978930 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881054) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_229 (z : Nat) :
    Floor LowDonors (453362992689690956304946 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410791) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_230 (z : Nat) :
    Floor LowDonors (765050050164212088571954 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137524034) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_232 (z : Nat) :
    Floor LowDonors (1360088978069709625528882 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232903) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_234 (z : Nat) :
    Floor LowDonors (18890124695412642768178 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117578) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_236 (z : Nat) :
    Floor LowDonors (3223914614683757697602098 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700217) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_237 (z : Nat) :
    Floor LowDonors (906725985379806783038770 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643870) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_238 (z : Nat) :
    Floor LowDonors (2149276409789171300190514 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600288) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_239 (z : Nat) :
    Floor LowDonors (26896290826085578925362 + 68078861925529707085824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 44531773901787) (alpha := 112717121716224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_241 (z : Nat) :
    Floor LowDonors (1721362612869476953956658 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116450) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_242 (z : Nat) :
    Floor LowDonors (680044489035191306832178 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646921) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_243 (z : Nat) :
    Floor LowDonors (484133234869779731165746 + 1225419514659534727544832 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19791899511914) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_244 (z : Nat) :
    Floor LowDonors (1530100100329180408615474 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568762642) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_248 (z : Nat) :
    Floor LowDonors (4080266934207266364887602 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697169) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_250 (z : Nat) :
    Floor LowDonors (3223914614682283986948658 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698997) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_253 (z : Nat) :
    Floor LowDonors (85005561129316987748914 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945764) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_254 (z : Nat) :
    Floor LowDonors (37780249390807550150962 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235130) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_255 (z : Nat) :
    Floor LowDonors (63754170846987749034034 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 211113594793569) (alpha := 534362651099136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_256 (z : Nat) :
    Floor LowDonors (191262512540963134280242 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095176) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_257 (z : Nat) :
    Floor LowDonors (1074638204894080916508466 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598617) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_258 (z : Nat) :
    Floor LowDonors (1813451970758761501200946 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643166) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_260 (z : Nat) :
    Floor LowDonors (1074638204894080868207410 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899652) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_261 (z : Nat) :
    Floor LowDonors (3223914614682242545764658 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705397926) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_262 (z : Nat) :
    Floor LowDonors (268659551223515784300850 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449818) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_264 (z : Nat) :
    Floor LowDonors (33582443902939440598834 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862453) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_265 (z : Nat) :
    Floor LowDonors (805978653670547349981490 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349458) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_266 (z : Nat) :
    Floor LowDonors (2149276409788127088134962 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799278) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_267 (z : Nat) :
    Floor LowDonors (4080266934207147278585650 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066788285) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_268 (z : Nat) :
    Floor LowDonors (805978653670939493009458 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700217) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_269 (z : Nat) :
    Floor LowDonors (3060200200656848381841970 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137524034) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_270 (z : Nat) :
    Floor LowDonors (1721362612869477214603570 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2850033529714538) (alpha := 7213895789838336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_271 (z : Nat) :
    Floor LowDonors (1020066733552282798166578 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174676) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_275 (z : Nat) :
    Floor LowDonors (537319102447029975173938 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449816) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_276 (z : Nat) :
    Floor LowDonors (1208967980505817468932658 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762091) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_279 (z : Nat) :
    Floor LowDonors (4590300300983025600632626 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566128) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_281 (z : Nat) :
    Floor LowDonors (4080266934207133716504370 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058086) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_282 (z : Nat) :
    Floor LowDonors (3060200200655350409711410 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550091180) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_283 (z : Nat) :
    Floor LowDonors (573787537622878212923698 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705390) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_286 (z : Nat) :
    Floor LowDonors (680044489037261717709106 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737725803) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_287 (z : Nat) :
    Floor LowDonors (226681496345753907719986 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 162896292277) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_288 (z : Nat) :
    Floor LowDonors (16791221951537341883698 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215723) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_290 (z : Nat) :
    Floor LowDonors (113340748172876991318322 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528706146) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_291 (z : Nat) :
    Floor LowDonors (340022244518630888608306 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793059221) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_293 (z : Nat) :
    Floor LowDonors (201494663418442630302514 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352946) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_294 (z : Nat) :
    Floor LowDonors (906725985383008439145010 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114824585) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_295 (z : Nat) :
    Floor LowDonors (3223914614695145448409906 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901647174) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_296 (z : Nat) :
    Floor LowDonors (201494663418448998655282 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606588707) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_297 (z : Nat) :
    Floor LowDonors (75560498781917459288626 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235381) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_298 (z : Nat) :
    Floor LowDonors (33582443903074683767602 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215723) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_300 (z : Nat) :
    Floor LowDonors (3626903941532042346514738 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475451606) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_301 (z : Nat) :
    Floor LowDonors (134329775612295099174706 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475451597) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_303 (z : Nat) :
    Floor LowDonors (2040133467111731770834738 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797397203) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_304 (z : Nat) :
    Floor LowDonors (340022244518628170699314 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793059219) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_307 (z : Nat) :
    Floor LowDonors (14167593521609674887730 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044133) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_308 (z : Nat) :
    Floor LowDonors (4298552819593576092815410 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862902) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_309 (z : Nat) :
    Floor LowDonors (2295150150500769256418098 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267963) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_310 (z : Nat) :
    Floor LowDonors (1611957307347591977226034 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705419353) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_312 (z : Nat) :
    Floor LowDonors (2149276409796789214679602 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901806450) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_313 (z : Nat) :
    Floor LowDonors (4197805487868272366386 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108597528185) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_314 (z : Nat) :
    Floor LowDonors (2361265586925994807858 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1954755507347) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_315 (z : Nat) :
    Floor LowDonors (680044489034703610219570 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945764) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_316 (z : Nat) :
    Floor LowDonors (18890124695408347370290 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13574691021) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_317 (z : Nat) :
    Floor LowDonors (8198838843493206322 + 20752587082923245568 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13574691021) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_322 (z : Nat) :
    Floor LowDonors (63754170847019636695858 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_7858)
    .b41472_7858Path
    (r := Row314JointInterior.b41472_7858[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3298649918650) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_324 (z : Nat) :
    Floor LowDonors (67164887805907904483122 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737725004) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_325 (z : Nat) :
    Floor LowDonors (127508341694040264280114 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587354) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_327 (z : Nat) :
    Floor LowDonors (885474595097522882866 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108597528184) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_330 (z : Nat) :
    Floor LowDonors (402989326835419001426482 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587484) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_331 (z : Nat) :
    Floor LowDonors (2149276409789001036346162 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862498) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_332 (z : Nat) :
    Floor LowDonors (8395610975739777009970 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607813) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_334 (z : Nat) :
    Floor LowDonors (28335187043122340991538 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088187) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_337 (z : Nat) :
    Floor LowDonors (2720177956139005413549874 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_6834)
    .b41472_6834Path
    (r := Row314JointInterior.b41472_6834[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 651585169114) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_340 (z : Nat) :
    Floor LowDonors (75560498781644460429874 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235155) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_341 (z : Nat) :
    Floor LowDonors (33582443902950946871602 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 868780225487) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_342 (z : Nat) :
    Floor LowDonors (1074638204894433060983602 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901950) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_343 (z : Nat) :
    Floor LowDonors (67164887805909516718642 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431251) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_344 (z : Nat) :
    Floor LowDonors (16791221951475475695922 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215621) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_345 (z : Nat) :
    Floor LowDonors (1360088978069666440974898 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232867) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_347 (z : Nat) :
    Floor LowDonors (170011122258688538194738 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783066) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_348 (z : Nat) :
    Floor LowDonors (100747331708855180774194 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646869) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_349 (z : Nat) :
    Floor LowDonors (67164887805914581977394 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862512) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_350 (z : Nat) :
    Floor LowDonors (100747331708852052354610 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_6834)
    .b41472_6834Path
    (r := Row314JointInterior.b41472_6834[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 651585169114) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_351 (z : Nat) :
    Floor LowDonors (21251390282338526859826 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566137) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_352 (z : Nat) :
    Floor LowDonors (1530100100328374741911858 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705476) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_353 (z : Nat) :
    Floor LowDonors (1530100100328519697058098 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705493) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_354 (z : Nat) :
    Floor LowDonors (604483990253242390287154 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1954755507346) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_355 (z : Nat) :
    Floor LowDonors (805978653670976862292786 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411719) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_356 (z : Nat) :
    Floor LowDonors (537319102447328389484338 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800261) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_357 (z : Nat) :
    Floor LowDonors (1074638204894657307084850 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600526) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_358 (z : Nat) :
    Floor LowDonors (1074638204894446928252722 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599829) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_359 (z : Nat) :
    Floor LowDonors (2417935961012911470676018 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558100962) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_360 (z : Nat) :
    Floor LowDonors (2149276409789251504607794 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800209) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_361 (z : Nat) :
    Floor LowDonors (1074638204894625506562610 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900104) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_362 (z : Nat) :
    Floor LowDonors (537319102447328413906738 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900129) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_363 (z : Nat) :
    Floor LowDonors (75560498781646876348978 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235157) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_364 (z : Nat) :
    Floor LowDonors (3223914614683647628953394 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646877) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_365 (z : Nat) :
    Floor LowDonors (590316396731625132082 + 1494186269970473680896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15271527400) (alpha := 38654705664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_366 (z : Nat) :
    Floor LowDonors (604483990253185697678386 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470316) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_367 (z : Nat) :
    Floor LowDonors (8395610975738789022514 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_368 (z : Nat) :
    Floor LowDonors (4197805487869394511154 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_369 (z : Nat) :
    Floor LowDonors (23907814067631362445874 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19791899511905) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_370 (z : Nat) :
    Floor LowDonors (2417935961012791688810290 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558100565) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_371 (z : Nat) :
    Floor LowDonors (3626903941519217556102706 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088183) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_372 (z : Nat) :
    Floor LowDonors (134329775611822889275954 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862507) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_373 (z : Nat) :
    Floor LowDonors (15938542711751871697714 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51541404976) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_374 (z : Nat) :
    Floor LowDonors (1992317838969099667762 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3298649918648) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_377 (z : Nat) :
    Floor LowDonors (382525025082107332017970 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19791899511904) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_378 (z : Nat) :
    Floor LowDonors (382525025082038273788210 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1236993719491) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_380 (z : Nat) :
    Floor LowDonors (67164887805900773133106 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_382 (z : Nat) :
    Floor LowDonors (25186832927216980759090 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411719) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_383 (z : Nat) :
    Floor LowDonors (6296708231804261325106 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 162896292278) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_384 (z : Nat) :
    Floor LowDonors (7083796760778950037298 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088181) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_385 (z : Nat) :
    Floor LowDonors (537319102447272953067058 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803905) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_386 (z : Nat) :
    Floor LowDonors (4722531173852313159730 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058786) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_387 (z : Nat) :
    Floor LowDonors (12593416463606562868018 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705856) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_388 (z : Nat) :
    Floor LowDonors (25186832927213034391858 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 162896292277) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_389 (z : Nat) :
    Floor LowDonors (226681496344918141735474 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705455) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_390 (z : Nat) :
    Floor LowDonors (16791221951475094750258 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901950) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_392 (z : Nat) :
    Floor LowDonors (33582443902951059186994 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431244) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_193
end CollatzConjecture.R201ReceiptsInterior2
