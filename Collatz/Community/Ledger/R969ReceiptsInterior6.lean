-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior6
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_460 (z : Nat) :
    Floor LowDonors (2831595801685075788850 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687174) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_461 (z : Nat) :
    Floor LowDonors (1258487022971219182642 + 1328165573307087716352 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_462 (z : Nat) :
    Floor LowDonors (60407377102662478693426 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326446) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_463 (z : Nat) :
    Floor LowDonors (40271584735104820413490 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_464 (z : Nat) :
    Floor LowDonors (1288690711523423546344498 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 266708166964230) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_465 (z : Nat) :
    Floor LowDonors (145141406678747912244274 + 153177439332441840943104 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 469352321356) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_466 (z : Nat) :
    Floor LowDonors (290282813357216958417970 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 938704642714) (alpha := 990677827584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_467 (z : Nat) :
    Floor LowDonors (322172677880814851492914 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777201) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_468 (z : Nat) :
    Floor LowDonors (12095117223225396671026 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 494461704803) (alpha := 521838526464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_469 (z : Nat) :
    Floor LowDonors (199096579806922125874 + 210119944214597861376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_470 (z : Nat) :
    Floor LowDonors (4778317915351627444786 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895723) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_471 (z : Nat) :
    Floor LowDonors (2831595801698448013618 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_472 (z : Nat) :
    Floor LowDonors (580565626714718765180722 + 612709757329767363772416 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 417202063427) (alpha := 440301256704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_473 (z : Nat) :
    Floor LowDonors (2123696851378612070194 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1526116370) (alpha := 1610612736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_474 (z : Nat) :
    Floor LowDonors (6192700018289301016405810 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4450155343249) (alpha := 4696546738176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_475 (z : Nat) :
    Floor LowDonors (4128466678859969489921842 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2966770228832) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_476 (z : Nat) :
    Floor LowDonors (271833196962225916864306 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895723) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_477 (z : Nat) :
    Floor LowDonors (580565626711509964197682 + 612709757329767363772416 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 69533677235) (alpha := 73383542784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_478 (z : Nat) :
    Floor LowDonors (1741696880143900898266930 + 1838129271989302091317248 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 208601031712) (alpha := 220150628352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_479 (z : Nat) :
    Floor LowDonors (2064233339430212301262642 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_480 (z : Nat) :
    Floor LowDonors (17397324605565131251027762 + 18360560885397180590850048 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554405) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_481 (z : Nat) :
    Floor LowDonors (850437929751023798578 + 897524058588526411776 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2750111255) (alpha := 2902376448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_482 (z : Nat) :
    Floor LowDonors (9071337917424051767602 + 9573589958277615058944 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29334520082) (alpha := 30958682112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_483 (z : Nat) :
    Floor LowDonors (88487368811398383922 + 93386641873154605056 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 286146817) (alpha := 301989888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_484 (z : Nat) :
    Floor LowDonors (21502430618944813484338 + 22692953975176569028608 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 69533677235) (alpha := 73383542784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_485 (z : Nat) :
    Floor LowDonors (258029167428782813956402 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 834404126857) (alpha := 880602513408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_486 (z : Nat) :
    Floor LowDonors (471932633639691569458 + 498062089990157893632 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1526116370) (alpha := 1610612736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_487 (z : Nat) :
    Floor LowDonors (76453086645563418560818 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_488 (z : Nat) :
    Floor LowDonors (152906173291145755445554 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 494461704803) (alpha := 521838526464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_489 (z : Nat) :
    Floor LowDonors (2516974045954176010546 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_490 (z : Nat) :
    Floor LowDonors (60407377102716870412594 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895723) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_491 (z : Nat) :
    Floor LowDonors (543666393923984705014066 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1758086061529) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_492 (z : Nat) :
    Floor LowDonors (4892997545315395216427314 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15822774553783) (alpha := 16698832846848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_493 (z : Nat) :
    Floor LowDonors (362444262616086576449842 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_494 (z : Nat) :
    Floor LowDonors (1087332787847988328352050 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123061) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_495 (z : Nat) :
    Floor LowDonors (483259016821248916277554 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_496 (z : Nat) :
    Floor LowDonors (966518033642516750879026 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331609) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_497 (z : Nat) :
    Floor LowDonors (644345355761671527811378 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554405) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_498 (z : Nat) :
    Floor LowDonors (17397324605566241602619698 + 18360560885397180590850048 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 56258753969015) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_499 (z : Nat) :
    Floor LowDonors (2577381423046742866217266 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_500 (z : Nat) :
    Floor LowDonors (7732144269140575672944946 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652894) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_501 (z : Nat) :
    Floor LowDonors (29495789603912378674 + 31128880624384868352 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1526116372) (alpha := 1610612736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_502 (z : Nat) :
    Floor LowDonors (25484362215187919104306 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1318564546148) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_503 (z : Nat) :
    Floor LowDonors (16989574810125362489650 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030765) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_504 (z : Nat) :
    Floor LowDonors (10067896183776662481202 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_505 (z : Nat) :
    Floor LowDonors (543666393923939773991218 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_506 (z : Nat) :
    Floor LowDonors (244926123770264906289970 + 258486928873495606591488 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6336256338341) (alpha := 6687075336192)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_507 (z : Nat) :
    Floor LowDonors (387043751143125787530034 + 408473171553178242514944 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10012849522317) (alpha := 10567230160896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_508 (z : Nat) :
    Floor LowDonors (20135792367553324962610 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_509 (z : Nat) :
    Floor LowDonors (120814754205317457171250 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331611) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_510 (z : Nat) :
    Floor LowDonors (966518033642574822429490 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652896) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_511 (z : Nat) :
    Floor LowDonors (55995913071036838450 + 59096234310355648512 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2289174557) (alpha := 2415919104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_512 (z : Nat) :
    Floor LowDonors (188986206611667955762 + 199449790797450313728 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39112693444) (alpha := 41278242816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_513 (z : Nat) :
    Floor LowDonors (11060921100451721266 + 11673330234144325632 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2289174557) (alpha := 2415919104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_514 (z : Nat) :
    Floor LowDonors (398193159612291362866 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 82410284132) (alpha := 86973087744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_515 (z : Nat) :
    Floor LowDonors (707898950421763076146 + 747093134985236840448 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_516 (z : Nat) :
    Floor LowDonors (50968724430372001820722 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10548516369189) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_517 (z : Nat) :
    Floor LowDonors (203874897721478693531698 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42194065476761) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_518 (z : Nat) :
    Floor LowDonors (30203688551330733633586 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663222) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_519 (z : Nat) :
    Floor LowDonors (181222131307981763784754 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37505835979343) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_520 (z : Nat) :
    Floor LowDonors (12443536237876964146 + 13132496513412366336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1144587277) (alpha := 1207959552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_521 (z : Nat) :
    Floor LowDonors (265462106407338470194 + 280159925619463815168 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_522 (z : Nat) :
    Floor LowDonors (1592772638448251399986 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1144587277) (alpha := 1207959552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_523 (z : Nat) :
    Floor LowDonors (33979149620139324174130 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_524 (z : Nat) :
    Floor LowDonors (353949475210722533170 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1144587277) (alpha := 1207959552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_525 (z : Nat) :
    Floor LowDonors (229359259936636466356018 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 741692557206) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_526 (z : Nat) :
    Floor LowDonors (152906173291054129471282 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 494461704803) (alpha := 521838526464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_527 (z : Nat) :
    Floor LowDonors (1376155559620062281981746 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4450155343250) (alpha := 4696546738176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_528 (z : Nat) :
    Floor LowDonors (7550922137808738705202 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_529 (z : Nat) :
    Floor LowDonors (67958299240544527441714 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_530 (z : Nat) :
    Floor LowDonors (611624693164548150779698 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1977846819221) (alpha := 2087354105856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_531 (z : Nat) :
    Floor LowDonors (10067896183781833039666 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32557149285) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_532 (z : Nat) :
    Floor LowDonors (120814754205361033174834 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791449) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_533 (z : Nat) :
    Floor LowDonors (1933036067285270031753010 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663222) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_534 (z : Nat) :
    Floor LowDonors (159457111829449689394 + 168285760985348702208 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 264010680762) (alpha := 278628139008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_535 (z : Nat) :
    Floor LowDonors (157310877871507917106 + 166020696663385964544 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_536 (z : Nat) :
    Floor LowDonors (629243511486027286834 + 664082786653543858176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_537 (z : Nat) :
    Floor LowDonors (5663191603374233897266 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994834) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_538 (z : Nat) :
    Floor LowDonors (5033948091888208070962 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217630) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_539 (z : Nat) :
    Floor LowDonors (1288690711523424380274994 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2133665335713862) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_540 (z : Nat) :
    Floor LowDonors (241629508410634665093682 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582901) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_541 (z : Nat) :
    Floor LowDonors (2831595801681169893682 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73253585895) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_542 (z : Nat) :
    Floor LowDonors (30203688551329333135666 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582901) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_543 (z : Nat) :
    Floor LowDonors (199096579806155131186 + 210119944214597861376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136535) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_544 (z : Nat) :
    Floor LowDonors (39327719467878074674 + 41505174165846491136 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_545 (z : Nat) :
    Floor LowDonors (629243511486178281778 + 664082786653543858176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_546 (z : Nat) :
    Floor LowDonors (1887730534458229934386 + 1992248359960631574528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331610) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_547 (z : Nat) :
    Floor LowDonors (20135792367553582876978 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870527) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_548 (z : Nat) :
    Floor LowDonors (8494787405161436755762 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9156698235) (alpha := 9663676416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_549 (z : Nat) :
    Floor LowDonors (12742181107742155133746 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9156698235) (alpha := 9663676416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_550 (z : Nat) :
    Floor LowDonors (90611065653991084053298 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_551 (z : Nat) :
    Floor LowDonors (12742181107593928395058 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136535) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_460
end CollatzConjecture.R969ReceiptsInterior6
