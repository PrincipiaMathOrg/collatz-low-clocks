-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior3
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_395 (z : Nat) :
    Floor LowDonors (3626903941519227101996338 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918575488) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_396 (z : Nat) :
    Floor LowDonors (537319102447202523203890 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431244) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_397 (z : Nat) :
    Floor LowDonors (67164887805908912738866 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431251) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_398 (z : Nat) :
    Floor LowDonors (2720177956139418577048114 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344465806) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_399 (z : Nat) :
    Floor LowDonors (537319102447209507754546 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449966) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_400 (z : Nat) :
    Floor LowDonors (2149276409788794718800178 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599664) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_401 (z : Nat) :
    Floor LowDonors (3223914614683214719783474 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699767) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_402 (z : Nat) :
    Floor LowDonors (134329775611809801424690 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449990) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_403 (z : Nat) :
    Floor LowDonors (805978653670943225007922 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700229) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_404 (z : Nat) :
    Floor LowDonors (2149276409789188060629298 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600316) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_406 (z : Nat) :
    Floor LowDonors (268659551223647310055474 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900074) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_407 (z : Nat) :
    Floor LowDonors (1074638204894593797624370 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900078) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_408 (z : Nat) :
    Floor LowDonors (4298552819578255694402098 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600217) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_409 (z : Nat) :
    Floor LowDonors (537319102447292897649970 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900070) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_411 (z : Nat) :
    Floor LowDonors (17930860550719724097586 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945764) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_412 (z : Nat) :
    Floor LowDonors (63754170847003172258866 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13574691021) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_413 (z : Nat) :
    Floor LowDonors (28335187043112521007154 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13574691021) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_414 (z : Nat) :
    Floor LowDonors (12593416463605564913458 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13574691021) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_415 (z : Nat) :
    Floor LowDonors (11346872692252274477362 + 28720769874832845176832 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18786842114811) (alpha := 47552535724032)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_416 (z : Nat) :
    Floor LowDonors (3873065878955443021599538 + 9803356117276277820358656 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100196491279003) (alpha := 253613523861504)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_417 (z : Nat) :
    Floor LowDonors (1530100100328076231298866 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275046917) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_418 (z : Nat) :
    Floor LowDonors (3060200200656152494853938 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550093836) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_420 (z : Nat) :
    Floor LowDonors (680044489034700571632946 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232646) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_421 (z : Nat) :
    Floor LowDonors (1611957307341512316800818 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399221) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_422 (z : Nat) :
    Floor LowDonors (4298552819577366265612594 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607198962) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_423 (z : Nat) :
    Floor LowDonors (344661258027163081056562 + 872393384948047672246272 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7045065793053) (alpha := 17832200896512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_424 (z : Nat) :
    Floor LowDonors (919096688072434882818610 + 2326382359861460459323392 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 112721052688877) (alpha := 285315214344192)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_425 (z : Nat) :
    Floor LowDonors (215170326608635799310898 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 178127095607117) (alpha := 450868486864896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_426 (z : Nat) :
    Floor LowDonors (860681306434543447612978 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5566471737720) (alpha := 14089640214528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_427 (z : Nat) :
    Floor LowDonors (340022244517350451483186 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058161) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_428 (z : Nat) :
    Floor LowDonors (25186832927211140665138 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646861) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_429 (z : Nat) :
    Floor LowDonors (510033366776025750737458 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587241) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_430 (z : Nat) :
    Floor LowDonors (8395610975737049806642 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607808) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_432 (z : Nat) :
    Floor LowDonors (2417935961012269270726450 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279049416) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_442 (z : Nat) :
    Floor LowDonors (31877085423510817491250 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014695) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_443 (z : Nat) :
    Floor LowDonors (100747331708873714673202 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108597528184) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_446 (z : Nat) :
    Floor LowDonors (484133234869570481496370 + 1225419514659534727544832 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566139) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_448 (z : Nat) :
    Floor LowDonors (787088528997322887730 + 1992248359960631574528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 651585169133) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_449 (z : Nat) :
    Floor LowDonors (9445062348079375993138 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044059406) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_450 (z : Nat) :
    Floor LowDonors (201494663425676783948338 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803300337) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_451 (z : Nat) :
    Floor LowDonors (33582443904286509369394 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868866914) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_452 (z : Nat) :
    Floor LowDonors (2149276409874931663523890 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934433472) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_454 (z : Nat) :
    Floor LowDonors (4080266934208991530393906 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646877) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_458 (z : Nat) :
    Floor LowDonors (453362992689887857181746 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352736) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_459 (z : Nat) :
    Floor LowDonors (2040133467104496455553586 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758349298) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_460 (z : Nat) :
    Floor LowDonors (268659551223641248719922 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_463 (z : Nat) :
    Floor LowDonors (113340748172473591280434 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522044) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_464 (z : Nat) :
    Floor LowDonors (860681306434721463177778 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 712508382428619) (alpha := 1803473947459584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_467 (z : Nat) :
    Floor LowDonors (382525025082098634756658 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 316670392190497) (alpha := 801543976648704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_468 (z : Nat) :
    Floor LowDonors (4080266934209047266623794 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783067) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_469 (z : Nat) :
    Floor LowDonors (382525025082098368190770 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39583799023810) (alpha := 100192997081088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_471 (z : Nat) :
    Floor LowDonors (805978653670923395961394 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175040) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_472 (z : Nat) :
    Floor LowDonors (2295150150492590332856626 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3800044706285975) (alpha := 9618527719784448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_473 (z : Nat) :
    Floor LowDonors (7969271355877187012914 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088183) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_475 (z : Nat) :
    Floor LowDonors (11953907033813919652402 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 824662479660) (alpha := 2087354105856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_476 (z : Nat) :
    Floor LowDonors (7969271355875935848754 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51541404976) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_477 (z : Nat) :
    Floor LowDonors (430340653217300689262386 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2783235868859) (alpha := 7044820107264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_479 (z : Nat) :
    Floor LowDonors (28335187043114458770226 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676462) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_480 (z : Nat) :
    Floor LowDonors (1813451970759322991219506 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235149) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_482 (z : Nat) :
    Floor LowDonors (1147575075246134764816690 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 118751397071419) (alpha := 300578991243264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_483 (z : Nat) :
    Floor LowDonors (996158919484484225074 + 2521439330575174336512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3298649918649) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_484 (z : Nat) :
    Floor LowDonors (3223914614683217895301426 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646865) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_487 (z : Nat) :
    Floor LowDonors (1020066733552111703951410 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516698146) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_490 (z : Nat) :
    Floor LowDonors (805978653670804261358386 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174940) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_492 (z : Nat) :
    Floor LowDonors (268659551223603127947826 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724981) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_494 (z : Nat) :
    Floor LowDonors (1494238379226636372274 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2473987438985) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_498 (z : Nat) :
    Floor LowDonors (113340748172450094894898 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410881) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_502 (z : Nat) :
    Floor LowDonors (2720177956138803585479218 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116323) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_503 (z : Nat) :
    Floor LowDonors (1721362612869086508257842 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1425016764856945) (alpha := 3606947894919168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_504 (z : Nat) :
    Floor LowDonors (2178599556912438081636658 + 5514387815967906273951744 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3607073686044144) (alpha := 9130086859014144)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_505 (z : Nat) :
    Floor LowDonors (2582043919303630331351602 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2137525147285419) (alpha := 5410421842378752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_507 (z : Nat) :
    Floor LowDonors (2417935961012907368816434 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117579) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_508 (z : Nat) :
    Floor LowDonors (2295150150492721103636530 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412572386) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_509 (z : Nat) :
    Floor LowDonors (3626903941519367402200882 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176370) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_511 (z : Nat) :
    Floor LowDonors (170011122258720106254898 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529117) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_512 (z : Nat) :
    Floor LowDonors (85005561129360094807858 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945766) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_513 (z : Nat) :
    Floor LowDonors (255016683388080289483570 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6597299837300) (alpha := 16698832846848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_514 (z : Nat) :
    Floor LowDonors (25186832927217808865074 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823440) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_516 (z : Nat) :
    Floor LowDonors (226681496344960118329906 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705490) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_517 (z : Nat) :
    Floor LowDonors (1936532939478235510014514 + 4901678058638138910179328 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6262280704937) (alpha := 15850845241344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_518 (z : Nat) :
    Floor LowDonors (573787537623180920037682 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705489) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_519 (z : Nat) :
    Floor LowDonors (1020066733552322401309234 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174710) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_520 (z : Nat) :
    Floor LowDonors (604483990253241523554610 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235164) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_522 (z : Nat) :
    Floor LowDonors (127508341694043192594994 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396840) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_524 (z : Nat) :
    Floor LowDonors (255016683389946270880306 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 211113594795221) (alpha := 534362651099136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_525 (z : Nat) :
    Floor LowDonors (268659551225611228354354 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450987) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_526 (z : Nat) :
    Floor LowDonors (56670374086657432130098 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176717) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_528 (z : Nat) :
    Floor LowDonors (100747331709613329450034 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411872) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_529 (z : Nat) :
    Floor LowDonors (16791221951600722543666 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901976) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_530 (z : Nat) :
    Floor LowDonors (226681496346629978889778 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1466066630520) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_531 (z : Nat) :
    Floor LowDonors (860681306468662802253874 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2850033529826874) (alpha := 7213895789838336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_532 (z : Nat) :
    Floor LowDonors (16791221952139732240690 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560451044) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_533 (z : Nat) :
    Floor LowDonors (10625695141588429588786 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088118811) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_534 (z : Nat) :
    Floor LowDonors (560339392210114744882 + 1418309623448535564288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 463872644809) (alpha := 1174136684544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_535 (z : Nat) :
    Floor LowDonors (453362992689830027272498 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044088) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_536 (z : Nat) :
    Floor LowDonors (2149276409788823683600690 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803903) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_537 (z : Nat) :
    Floor LowDonors (680044489034745093101362 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676462) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_538 (z : Nat) :
    Floor LowDonors (113340748172443353893170 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108597528185) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_539 (z : Nat) :
    Floor LowDonors (255016683389937670833970 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6597299837349) (alpha := 16698832846848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_540 (z : Nat) :
    Floor LowDonors (33582443903201710794034 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431659) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_541 (z : Nat) :
    Floor LowDonors (8510154519253636387378 + 21540577406124633882624 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7045065793107) (alpha := 17832200896512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_543 (z : Nat) :
    Floor LowDonors (544649889228235800184882 + 1378596953991976568487936 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1803536843022490) (alpha := 4565043429507072)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_546 (z : Nat) :
    Floor LowDonors (1074638204894588565012274 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_547 (z : Nat) :
    Floor LowDonors (393544264487765411890 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338231) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_551 (z : Nat) :
    Floor LowDonors (4080266934209151989748274 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516698730) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_552 (z : Nat) :
    Floor LowDonors (3626903941519244473492786 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088183) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_553 (z : Nat) :
    Floor LowDonors (3626903941519243670753842 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287758) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_554 (z : Nat) :
    Floor LowDonors (402989326835471781087538 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175056) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_555 (z : Nat) :
    Floor LowDonors (2417935961012831049781810 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639525173) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_556 (z : Nat) :
    Floor LowDonors (1208967980506415710900786 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762586) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_557 (z : Nat) :
    Floor LowDonors (2149276409789175747613234 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800147) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_558 (z : Nat) :
    Floor LowDonors (9445062348139197228850 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6787345509) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_559 (z : Nat) :
    Floor LowDonors (268659551235895800242482 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_115378)
    .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560451053) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_560 (z : Nat) :
    Floor LowDonors (3626903941684726012660018 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044625) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_561 (z : Nat) :
    Floor LowDonors (805978653707681460799282 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725412669) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_563 (z : Nat) :
    Floor LowDonors (268659551223656662583602 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450051) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_564 (z : Nat) :
    Floor LowDonors (201494663417742501334834 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175078) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_565 (z : Nat) :
    Floor LowDonors (2417935961012909951568178 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050477) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_566 (z : Nat) :
    Floor LowDonors (1208967980506454969586226 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762618) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_567 (z : Nat) :
    Floor LowDonors (402989326835484732935986 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426350157) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_568 (z : Nat) :
    Floor LowDonors (2417935961012910404553010 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050478) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_569 (z : Nat) :
    Floor LowDonors (1611957307341940338758194 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426350159) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_570 (z : Nat) :
    Floor LowDonors (4298552819578505656021042 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900104) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_571 (z : Nat) :
    Floor LowDonors (604483990253227602233650 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762618) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_572 (z : Nat) :
    Floor LowDonors (4298552819578509667897906 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600427) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_574 (z : Nat) :
    Floor LowDonors (537319102447282185031474 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800108) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_576 (z : Nat) :
    Floor LowDonors (2149276409789129500693042 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800108) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_578 (z : Nat) :
    Floor LowDonors (40344436240969353695794 + 102118292888294560628736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33398830427865) (alpha := 84537841287168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_579 (z : Nat) :
    Floor LowDonors (453362992710591072473650 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057428093) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_580 (z : Nat) :
    Floor LowDonors (1208967980561574767923762 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819808249) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_582 (z : Nat) :
    Floor LowDonors (1813451970759201141928498 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724965) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_585 (z : Nat) :
    Floor LowDonors (2149276409788682598126130 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799739) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_586 (z : Nat) :
    Floor LowDonors (1611957307341512117097010 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349804) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_587 (z : Nat) :
    Floor LowDonors (906725985379600634661682 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821763) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_588 (z : Nat) :
    Floor LowDonors (2149276409788682900116018 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799739) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_589 (z : Nat) :
    Floor LowDonors (1611957307341417081866290 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705398906) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_590 (z : Nat) :
    Floor LowDonors (2098902743934136183090 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108597528185) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_591 (z : Nat) :
    Floor LowDonors (2417935961012124593147698 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558098356) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_592 (z : Nat) :
    Floor LowDonors (1813451970759094898037298 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643442) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_593 (z : Nat) :
    Floor LowDonors (268659551223601407592498 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899922) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_595 (z : Nat) :
    Floor LowDonors (4298552819577623629566514 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599694) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_596 (z : Nat) :
    Floor LowDonors (3626903941518621167308594 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837148973) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_597 (z : Nat) :
    Floor LowDonors (1611957307341608534296882 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699768) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_599 (z : Nat) :
    Floor LowDonors (1611957307341608651575090 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399540) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_600 (z : Nat) :
    Floor LowDonors (295158198365772878386 + 747093134985236840448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 244344438417) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_601 (z : Nat) :
    Floor LowDonors (3223914614683216925296690 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410799081) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_395
end CollatzConjecture.R201ReceiptsInterior3
