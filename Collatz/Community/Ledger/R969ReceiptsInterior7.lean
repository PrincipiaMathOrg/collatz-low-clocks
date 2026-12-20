-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior7
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_552 (z : Nat) :
    Floor LowDonors (40271584735115410032946 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_553 (z : Nat) :
    Floor LowDonors (566958619838141731378 + 598349372392350941184 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 469352321357) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_554 (z : Nat) :
    Floor LowDonors (41996934803035558450 + 44322175732766736384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 34766838618) (alpha := 36691771392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_555 (z : Nat) :
    Floor LowDonors (1133917239677119402546 + 1196698744784701882368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 938704642716) (alpha := 990677827584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_556 (z : Nat) :
    Floor LowDonors (49774144951721693746 + 52529986053649465344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41205142066) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_557 (z : Nat) :
    Floor LowDonors (4031705741074191127090 + 4254928870345606692864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3337616507438) (alpha := 3522410053632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_558 (z : Nat) :
    Floor LowDonors (12095117223223037301298 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10012849522317) (alpha := 10567230160896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_559 (z : Nat) :
    Floor LowDonors (99548289903071367730 + 105059972107298930688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 82410284133) (alpha := 86973087744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_560 (z : Nat) :
    Floor LowDonors (2687803827382918091314 + 2836619246897071128576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2225077671625) (alpha := 2348273369088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_561 (z : Nat) :
    Floor LowDonors (22121842200703439410 + 23346660468288651264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18313396473) (alpha := 19327352832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_562 (z : Nat) :
    Floor LowDonors (597289739418984026674 + 630359832643793584128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 494461704805) (alpha := 521838526464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_563 (z : Nat) :
    Floor LowDonors (398193159612377371186 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136536) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_564 (z : Nat) :
    Floor LowDonors (176974737605439296050 + 186773283746309210112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171793) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_565 (z : Nat) :
    Floor LowDonors (353949475210506572338 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343587) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_566 (z : Nat) :
    Floor LowDonors (1061848425633191596594 + 1120639702477855260672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030765) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_567 (z : Nat) :
    Floor LowDonors (157310877871274496562 + 166020696663385964544 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597149) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_568 (z : Nat) :
    Floor LowDonors (114679629968331598762546 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 94936647322716) (alpha := 100192997081088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_569 (z : Nat) :
    Floor LowDonors (1258487022972423672370 + 1328165573307087716352 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777203) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_570 (z : Nat) :
    Floor LowDonors (11326383206748836893234 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994835) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_571 (z : Nat) :
    Floor LowDonors (67958299240493577179698 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 56258753969017) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_572 (z : Nat) :
    Floor LowDonors (30203688551330819641906 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652896) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_573 (z : Nat) :
    Floor LowDonors (7167476873015833881394 + 7564317991725523009536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_574 (z : Nat) :
    Floor LowDonors (76453086645562747087666 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2344114748707) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_575 (z : Nat) :
    Floor LowDonors (141739654959168661810 + 149587343098087735296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 458351874) (alpha := 483729408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_576 (z : Nat) :
    Floor LowDonors (1376155559619964179491122 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4450155343250) (alpha := 4696546738176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_577 (z : Nat) :
    Floor LowDonors (67958299240446424951090 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_578 (z : Nat) :
    Floor LowDonors (20135792367576107886898 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_579 (z : Nat) :
    Floor LowDonors (398193159611396579122 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27470094709) (alpha := 28991029248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_580 (z : Nat) :
    Floor LowDonors (4247393702527045656370 + 4482558809911421042688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_581 (z : Nat) :
    Floor LowDonors (64507291857046245818674 + 68078861925529707085824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27470094709) (alpha := 28991029248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_582 (z : Nat) :
    Floor LowDonors (57339814984041107395378 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27470094709) (alpha := 28991029248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_583 (z : Nat) :
    Floor LowDonors (2123696851260781754674 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27470094709) (alpha := 28991029248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_584 (z : Nat) :
    Floor LowDonors (33979149620279191927090 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515381) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_585 (z : Nat) :
    Floor LowDonors (40271584735070713654066 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_586 (z : Nat) :
    Floor LowDonors (80543169470330985360178 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_587 (z : Nat) :
    Floor LowDonors (129014583714425766707506 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 278134708951) (alpha := 293534171136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_588 (z : Nat) :
    Floor LowDonors (917437039746703705538866 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1977846819221) (alpha := 2087354105856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_589 (z : Nat) :
    Floor LowDonors (30203688551392794935602 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_590 (z : Nat) :
    Floor LowDonors (60407377102606070481202 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_591 (z : Nat) :
    Floor LowDonors (120814754205496478040370 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_592 (z : Nat) :
    Floor LowDonors (290282813355027272601394 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20602571031) (alpha := 21743271936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_593 (z : Nat) :
    Floor LowDonors (956742670977533024050 + 1009714565912092213248 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6187750328) (alpha := 6530347008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_594 (z : Nat) :
    Floor LowDonors (12095117223269411395378 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 78225386891) (alpha := 82556485632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_595 (z : Nat) :
    Floor LowDonors (8063411482097747564338 + 8509857740691213385728 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52150257926) (alpha := 55037657088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_596 (z : Nat) :
    Floor LowDonors (3185545276872727271218 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20602571031) (alpha := 21743271936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_597 (z : Nat) :
    Floor LowDonors (57339814984173100799794 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 370846278602) (alpha := 391378894848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_598 (z : Nat) :
    Floor LowDonors (917437039746587843696434 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5933540457667) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_599 (z : Nat) :
    Floor LowDonors (30203688551276933093170 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895723) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_600 (z : Nat) :
    Floor LowDonors (101937448862255451462706 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12208930981) (alpha := 12884901888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_601 (z : Nat) :
    Floor LowDonors (8494787405187954288946 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12208930981) (alpha := 12884901888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_602 (z : Nat) :
    Floor LowDonors (181222131308004198885682 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_603 (z : Nat) :
    Floor LowDonors (15101844275690338502962 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447861) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_604 (z : Nat) :
    Floor LowDonors (40271584735112044202290 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_605 (z : Nat) :
    Floor LowDonors (120814754205323349969202 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582901) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_606 (z : Nat) :
    Floor LowDonors (167987739213712398898 + 177288702931066945536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1931491032) (alpha := 2038431744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_607 (z : Nat) :
    Floor LowDonors (66365526601636583986 + 70039981404865953792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_608 (z : Nat) :
    Floor LowDonors (14334953745953502139186 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_609 (z : Nat) :
    Floor LowDonors (20998467401299075378 + 22161087866383368192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_610 (z : Nat) :
    Floor LowDonors (20998467401415920434 + 22161087866383368192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 543231851) (alpha := 573308928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_611 (z : Nat) :
    Floor LowDonors (74661217428316621618 + 78794979080474198016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1931491032) (alpha := 2038431744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_612 (z : Nat) :
    Floor LowDonors (29495789600727370546 + 31128880624384868352 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_613 (z : Nat) :
    Floor LowDonors (580565626714665670413106 + 612709757329767363772416 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15019274283474) (alpha := 15850845241344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_614 (z : Nat) :
    Floor LowDonors (14334953746043752418098 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 370846278602) (alpha := 391378894848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_615 (z : Nat) :
    Floor LowDonors (3185545276902770740018 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 82410284132) (alpha := 86973087744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_616 (z : Nat) :
    Floor LowDonors (22652766413503657675570 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687175) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_617 (z : Nat) :
    Floor LowDonors (40271584735122044488498 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_618 (z : Nat) :
    Floor LowDonors (120814754205333350255410 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331610) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_619 (z : Nat) :
    Floor LowDonors (322172677880861614672690 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217630) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_620 (z : Nat) :
    Floor LowDonors (259240338296031538 + 273593677362757632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_621 (z : Nat) :
    Floor LowDonors (199096579806192879922 + 210119944214597861376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687175) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_622 (z : Nat) :
    Floor LowDonors (353949475211041982770 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_623 (z : Nat) :
    Floor LowDonors (3185545276898158201138 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994834) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_624 (z : Nat) :
    Floor LowDonors (2389158957736226718514 + 2521439330575174336512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_625 (z : Nat) :
    Floor LowDonors (117983158406727245362 + 124515522497539473408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 763058184) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_626 (z : Nat) :
    Floor LowDonors (161086338940491995717170 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_627 (z : Nat) :
    Floor LowDonors (1194579478841075582770 + 1260719665287587168256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30903856549) (alpha := 32614907904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_628 (z : Nat) :
    Floor LowDonors (3185545276904726218546 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 82410284133) (alpha := 86973087744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_629 (z : Nat) :
    Floor LowDonors (78655438935678928690 + 83010348331692982272 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2034821829) (alpha := 2147483648)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_630 (z : Nat) :
    Floor LowDonors (76453086645562029262642 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1977846819222) (alpha := 2087354105856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_631 (z : Nat) :
    Floor LowDonors (5663191603380499924786 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171793) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_632 (z : Nat) :
    Floor LowDonors (8698662302783109952849714 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 225035015876070) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_633 (z : Nat) :
    Floor LowDonors (644345355761708793218866 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435263) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_634 (z : Nat) :
    Floor LowDonors (815499590885912691417394 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435263) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_635 (z : Nat) :
    Floor LowDonors (176974737605698818610 + 186773283746309210112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_636 (z : Nat) :
    Floor LowDonors (298644869709165627442 + 315179916321896792064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 988923409610) (alpha := 1043677052928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_637 (z : Nat) :
    Floor LowDonors (14747894800483223602 + 15564440312192434176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48835723930) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_638 (z : Nat) :
    Floor LowDonors (117983158403640461362 + 124515522497539473408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791450) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_639 (z : Nat) :
    Floor LowDonors (353949475210900146226 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_640 (z : Nat) :
    Floor LowDonors (1061848425632679200818 + 1120639702477855260672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123062) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_641 (z : Nat) :
    Floor LowDonors (2831595801687277832242 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994835) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_642 (z : Nat) :
    Floor LowDonors (1887730534458239092786 + 1992248359960631574528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663223) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_643 (z : Nat) :
    Floor LowDonors (1258487022972213266482 + 1328165573307087716352 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108815) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_552
end CollatzConjecture.R969ReceiptsInterior7
