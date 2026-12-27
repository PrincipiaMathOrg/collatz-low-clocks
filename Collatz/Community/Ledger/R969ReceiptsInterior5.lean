-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior5
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_368 (z : Nat) :
    Floor LowDonors (12095117223234830092594 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_73906)
    .b124416_73906Path
    (r := Row314JointInterior.b124416_73906[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39112693444) (alpha := 41278242816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_369 (z : Nat) :
    Floor LowDonors (101937448860857065031986 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_73906)
    .b124416_73906Path
    (r := Row314JointInterior.b124416_73906[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136535) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_370 (z : Nat) :
    Floor LowDonors (20619051384374896446687538 + 21760664753063325144711168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_73906)
    .b124416_73906Path
    (r := Row314JointInterior.b124416_73906[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66677041741056) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_371 (z : Nat) :
    Floor LowDonors (1133917239678489195058 + 1196698744784701882368 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 234676160678) (alpha := 247669456896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_372 (z : Nat) :
    Floor LowDonors (921743425044345394 + 972777519512027136 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 190764545) (alpha := 201326592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_373 (z : Nat) :
    Floor LowDonors (1343901913693014848050 + 1418309623448535564288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 278134708952) (alpha := 293534171136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_374 (z : Nat) :
    Floor LowDonors (22121842200865272370 + 23346660468288651264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4578349117) (alpha := 4831838208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_375 (z : Nat) :
    Floor LowDonors (33979149620248344392242 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7032344246126) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_376 (z : Nat) :
    Floor LowDonors (120814754205319908422194 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652895) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_377 (z : Nat) :
    Floor LowDonors (241629508410641698910770 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305792) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_378 (z : Nat) :
    Floor LowDonors (54428027504444884477234 + 57441539749665690353664 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 352014241016) (alpha := 371504185344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_379 (z : Nat) :
    Floor LowDonors (258029167428743415031090 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1668808253717) (alpha := 1761205026816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_380 (z : Nat) :
    Floor LowDonors (78655438936324007218 + 83010348331692982272 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 508705455) (alpha := 536870912)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_381 (z : Nat) :
    Floor LowDonors (943865267258902537522 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6104465489) (alpha := 6442450944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_382 (z : Nat) :
    Floor LowDonors (3775461068901324252466 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_383 (z : Nat) :
    Floor LowDonors (20135792367571818603826 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_384 (z : Nat) :
    Floor LowDonors (543666393923945306088754 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123061) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_385 (z : Nat) :
    Floor LowDonors (40271584735047335634226 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_386 (z : Nat) :
    Floor LowDonors (120814754205258641401138 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582900) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_387 (z : Nat) :
    Floor LowDonors (80543169470152988517682 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388599) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_388 (z : Nat) :
    Floor LowDonors (483259016821209517352242 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331609) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_389 (z : Nat) :
    Floor LowDonors (11598216403710833569654066 + 12240373923598120393900032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 75011671958688) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_390 (z : Nat) :
    Floor LowDonors (132731053208267986738 + 140079962809731907584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 508705455) (alpha := 536870912)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_391 (z : Nat) :
    Floor LowDonors (9556635830637227954482 + 10085757322300697346048 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13735047353) (alpha := 14495514624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_392 (z : Nat) :
    Floor LowDonors (72570703338896072841010 + 76588719666220920471552 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 78225386890) (alpha := 82556485632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_393 (z : Nat) :
    Floor LowDonors (12742181107516303939378 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13735047353) (alpha := 14495514624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_394 (z : Nat) :
    Floor LowDonors (271833196961972599068466 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_395 (z : Nat) :
    Floor LowDonors (543666393924283648382770 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687175) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_396 (z : Nat) :
    Floor LowDonors (6047558611605477480754 + 6382393305518410039296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 156450773785) (alpha := 165112971264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_397 (z : Nat) :
    Floor LowDonors (597289739413964806450 + 630359832643793584128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15451928274) (alpha := 16307453952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_398 (z : Nat) :
    Floor LowDonors (86009722476244074846514 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2225077671625) (alpha := 2348273369088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_399 (z : Nat) :
    Floor LowDonors (30203688551331840219442 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582902) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_400 (z : Nat) :
    Floor LowDonors (20135792367555426998578 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_401 (z : Nat) :
    Floor LowDonors (6523996727087350295910706 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 168776261907053) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_402 (z : Nat) :
    Floor LowDonors (15101844275636446890034 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_403 (z : Nat) :
    Floor LowDonors (979704495080962630488370 + 1033947715493982426365952 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3168128169168) (alpha := 3343537668096)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_404 (z : Nat) :
    Floor LowDonors (5033948091851188080946 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_405 (z : Nat) :
    Floor LowDonors (30203688551272893780274 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_406 (z : Nat) :
    Floor LowDonors (4349331151391624748470578 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14064688492252) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_407 (z : Nat) :
    Floor LowDonors (114679629968764539073330 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36626792946) (alpha := 38654705664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_408 (z : Nat) :
    Floor LowDonors (7167476873047307272498 + 7564317991725523009536 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46355784823) (alpha := 48922361856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_409 (z : Nat) :
    Floor LowDonors (38226543322747485897010 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_410 (z : Nat) :
    Floor LowDonors (5663191603395779707186 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36626792946) (alpha := 38654705664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_411 (z : Nat) :
    Floor LowDonors (16989574810120085389618 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 109880378843) (alpha := 115964116992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_412 (z : Nat) :
    Floor LowDonors (50968724430293002436914 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136534) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_413 (z : Nat) :
    Floor LowDonors (3775461068915958956338 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_414 (z : Nat) :
    Floor LowDonors (11326383206680623137074 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_89266)
    .b124416_89266Path
    (r := Row314JointInterior.b124416_89266[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73253585894) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_415 (z : Nat) :
    Floor LowDonors (96760937785812960706354 + 102118292888294560628736 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_9906)
    .b124416_9906Path
    (r := Row314JointInterior.b124416_9906[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 625803095143) (alpha := 660451885056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_416 (z : Nat) :
    Floor LowDonors (14334953746039671914290 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_9906)
    .b124416_9906Path
    (r := Row314JointInterior.b124416_9906[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 92711569649) (alpha := 97844723712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_417 (z : Nat) :
    Floor LowDonors (8494787405094195068722 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_9906)
    .b124416_9906Path
    (r := Row314JointInterior.b124416_9906[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189421) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_418 (z : Nat) :
    Floor LowDonors (80543169470223616868146 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_9906)
    .b124416_9906Path
    (r := Row314JointInterior.b124416_9906[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388600) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_419 (z : Nat) :
    Floor LowDonors (15464288538281046874816306 + 16320498564797493858533376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_9906)
    .b124416_9906Path
    (r := Row314JointInterior.b124416_9906[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100015562611585) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_420 (z : Nat) :
    Floor LowDonors (163284082513477239518002 + 172324619248997071060992 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1056042723054) (alpha := 1114512556032)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_421 (z : Nat) :
    Floor LowDonors (8494787405049518306098 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189420) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_422 (z : Nat) :
    Floor LowDonors (271833196961969446007602 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1758086061529) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_423 (z : Nat) :
    Floor LowDonors (322172677880812857406258 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554405) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_424 (z : Nat) :
    Floor LowDonors (398193159616549502770 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 572293637) (alpha := 603979776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_425 (z : Nat) :
    Floor LowDonors (7167476873048423546674 + 7564317991725523009536 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10301285514) (alpha := 10871635968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_426 (z : Nat) :
    Floor LowDonors (86009722476508145663794 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123615426199) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_427 (z : Nat) :
    Floor LowDonors (67958299240457886646066 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_428 (z : Nat) :
    Floor LowDonors (4031705741056023209266 + 4254928870345606692864 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6867523675) (alpha := 7247757312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_429 (z : Nat) :
    Floor LowDonors (4031705741083712851762 + 4254928870345606692864 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23177892410) (alpha := 24461180928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_430 (z : Nat) :
    Floor LowDonors (1791869218262105886514 + 1891079497931380752384 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10301285514) (alpha := 10871635968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_431 (z : Nat) :
    Floor LowDonors (1194579478831414284082 + 1260719665287587168256 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6867523675) (alpha := 7247757312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_432 (z : Nat) :
    Floor LowDonors (2831595801689762205490 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_433 (z : Nat) :
    Floor LowDonors (16989574810114471661362 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_434 (z : Nat) :
    Floor LowDonors (101937448860662728396594 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687174) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_435 (z : Nat) :
    Floor LowDonors (45305532826963890573106 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_436 (z : Nat) :
    Floor LowDonors (283479309919766852146 + 299174686196175470592 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4889086678) (alpha := 5159780352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_437 (z : Nat) :
    Floor LowDonors (49774144957063508530 + 52529986053649465344 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 858440457) (alpha := 905969664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_438 (z : Nat) :
    Floor LowDonors (597289739420701962802 + 630359832643793584128 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10301285514) (alpha := 10871635968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_439 (z : Nat) :
    Floor LowDonors (3583738436516177916466 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_440 (z : Nat) :
    Floor LowDonors (6371090553801423335986 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 109880378843) (alpha := 115964116992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_441 (z : Nat) :
    Floor LowDonors (1415797900849875923506 + 1494186269970473680896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_442 (z : Nat) :
    Floor LowDonors (943865267229920735794 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_443 (z : Nat) :
    Floor LowDonors (5663191603371490554418 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_444 (z : Nat) :
    Floor LowDonors (33979149620220909466162 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687174) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_445 (z : Nat) :
    Floor LowDonors (15101844275654630191666 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_446 (z : Nat) :
    Floor LowDonors (8698662302783100943479346 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 150023343917378) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_447 (z : Nat) :
    Floor LowDonors (15464288538281082556133938 + 16320498564797493858533376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 266708166964230) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_448 (z : Nat) :
    Floor LowDonors (23623275826647237682 + 24931223849681289216 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4889086678) (alpha := 5159780352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_449 (z : Nat) :
    Floor LowDonors (251981608817564681266 + 265933054396600418304 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52150257926) (alpha := 55037657088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_450 (z : Nat) :
    Floor LowDonors (4147845413088625714 + 4377498837804122112 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 858440457) (alpha := 905969664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_451 (z : Nat) :
    Floor LowDonors (2765230275114927154 + 2918332558536081408 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 572293637) (alpha := 603979776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_452 (z : Nat) :
    Floor LowDonors (49774144951725163570 + 52529986053649465344 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10301285514) (alpha := 10871635968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_453 (z : Nat) :
    Floor LowDonors (33182763300872619058 + 35019990702432976896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6867523675) (alpha := 7247757312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_454 (z : Nat) :
    Floor LowDonors (298644869709681493042 + 315179916321896792064 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_455 (z : Nat) :
    Floor LowDonors (32253645928594552226866 + 34039430962764853542912 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6675233014876) (alpha := 7044820107264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_456 (z : Nat) :
    Floor LowDonors (530924212816785278002 + 560319851238927630336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 109880378843) (alpha := 115964116992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_457 (z : Nat) :
    Floor LowDonors (117983158404156326962 + 124515522497539473408 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_458 (z : Nat) :
    Floor LowDonors (78655438935826727986 + 83010348331692982272 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_459 (z : Nat) :
    Floor LowDonors (471932633614290879538 + 498062089990157893632 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_368
end CollatzConjecture.R969ReceiptsInterior5
