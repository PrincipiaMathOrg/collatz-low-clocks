-- Receipt discharge for kelvinleung's 69-leaf odd-t h=2 forest
-- (n-1c7b7ea2eb; assembly n-5747b5d7cb; part lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: they prove the hfloor input to
-- H2ForestBridge.supports_of_floor; Remaining composition via
-- pay_if_original is separate.
import Collatz.Community.Ledger.H2ReceiptsInteriorCore

namespace CollatzConjecture.H2ReceiptsInterior2
open CollatzConjecture.H2ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_55 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822884693756699954, 174085318024506601157689344) z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 402774427803261) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_56 (z : Nat) :
    Floor LowDonors (H2Forest.eval (11676845216790884138127922, 32640997129594987717066752) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9666586267278329) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_57 (z : Nat) :
    Floor LowDonors (H2Forest.eval (31138253911442357081641522, 87042659012253300578844672) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379408879) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_58 (z : Nat) :
    Floor LowDonors (H2Forest.eval (23353690433581763109407026, 65281994259189975434133504) z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 75520205213109) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_59 (z : Nat) :
    Floor LowDonors (H2Forest.eval (31138253911442348625924658, 87042659012253300578844672) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379408872) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_60 (z : Nat) :
    Floor LowDonors (H2Forest.eval (2919211304197720305291058, 8160249282398746929266688) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9666586267278326) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_61 (z : Nat) :
    Floor LowDonors (H2Forest.eval (273676059768536276177458, 765023370224882524618752) z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 226560615639334) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_62 (z : Nat) :
    Floor LowDonors (H2Forest.eval (6568225434444870015125554, 18360560885397180590850048) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21749819101376234) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_65 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1039113789433639340262706, 2904698108822600835661824) z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 147500400804) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_66 (z : Nat) :
    Floor LowDonors (H2Forest.eval (45612676628088420971314, 127503895037480420769792) z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 147500400804) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_68 (z : Nat) :
    Floor LowDonors (H2Forest.eval (38485695904950565195570, 107581411437874105024512) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 127440346297125) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_69 (z : Nat) :
    Floor LowDonors (H2Forest.eval (923656701718813766109490, 2581953874508978520588288) z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 95580259722844) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_71 (z : Nat) :
    Floor LowDonors (H2Forest.eval (59114028910002597538861618, 165245047968574625317650432) z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48937092978095508) (alpha := 136796838681378816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_73 (z : Nat) :
    Floor LowDonors (H2Forest.eval (105091606951118745743706418, 293768974166354889453600768) z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10874909550688202) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_74 (z : Nat) :
    Floor LowDonors (H2Forest.eval (153942783619800545173810, 430325645751496420098048) z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3146675217211) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_75 (z : Nat) :
    Floor LowDonors (H2Forest.eval (136838029884267500554546, 382511685112441262309376) z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 226560615639332) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_77 (z : Nat) :
    Floor LowDonors (H2Forest.eval (729802826049426730241842, 2040062320599686732316672) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2416646566819569) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_78 (z : Nat) :
    Floor LowDonors (H2Forest.eval (5838422608395420746957362, 16320498564797493858533376) z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 151040410426221) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_79 (z : Nat) :
    Floor LowDonors (H2Forest.eval (31138253911442357118650674, 87042659012253300578844672) z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100693606950813) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_81 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1459605652098877953920818, 4080124641199373464633344) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4833293133639221) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_82 (z : Nat) :
    Floor LowDonors (H2Forest.eval (2919211304197732276766770, 8160249282398746929266688) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9666586267278366) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_83 (z : Nat) :
    Floor LowDonors (H2Forest.eval (8757633912593241805555762, 24480747847196240787800064) z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28999758801835250) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_85 (z : Nat) :
    Floor LowDonors (H2Forest.eval (93414761734327415085468466, 261127977036759901736534016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2416646566819589) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_86 (z : Nat) :
    Floor LowDonors (H2Forest.eval (105091606951115720188119346, 293768974166354889453600768) z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12888781689704164) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_89 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1946140869465132868866610, 5440166188265831286177792) z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1611097711213042) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_92 (z : Nat) :
    Floor LowDonors (H2Forest.eval (29557014455002033847833138, 82622523984287312658825216) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24468546489048362) (alpha := 68398419340689408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_94 (z : Nat) :
    Floor LowDonors (H2Forest.eval (615771134479203581214514, 1721302583005985680392192) z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15930043287138) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_95 (z : Nat) :
    Floor LowDonors (H2Forest.eval (177342086730013729597723186, 495735143905723875952951296) z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146811278934291442) (alpha := 410390516044136448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_96 (z : Nat) :
    Floor LowDonors (H2Forest.eval (39409352606668395705361714, 110163365312383083545100288) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65249457304127339) (alpha := 182395784908505088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_97 (z : Nat) :
    Floor LowDonors (H2Forest.eval (210183213902231456686688050, 587537948332709778907201536) z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5437454775343944) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_98 (z : Nat) :
    Floor LowDonors (H2Forest.eval (35030535650372781185222962, 97922991388784963151200256) z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3624969850229386) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_100 (z : Nat) :
    Floor LowDonors (H2Forest.eval (8757633912593197021309234, 24480747847196240787800064) z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12586700868850) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_101 (z : Nat) :
    Floor LowDonors (H2Forest.eval (3657259354130536909618, 10223359979859933659136) z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3027633953531) (alpha := 8463329722368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_102 (z : Nat) :
    Floor LowDonors (H2Forest.eval (205257044826403055112754, 573767527668661893464064) z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 169920461729501) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_103 (z : Nat) :
    Floor LowDonors (H2Forest.eval (22167760841251530008728114, 61966892988215484494118912) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18351409866786275) (alpha := 51298814505517056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_109 (z : Nat) :
    Floor LowDonors (H2Forest.eval (99754923785632400037629746, 278851018446969680223535104) z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 330325377602154677) (alpha := 923378661099307008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_110 (z : Nat) :
    Floor LowDonors (H2Forest.eval (93414761734327917362956594, 261127977036759901736534016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 154665380276454680) (alpha := 432345564227567616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_111 (z : Nat) :
    Floor LowDonors (H2Forest.eval (93414761734327422319104562, 261127977036759901736534016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 77332690138226930) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_112 (z : Nat) :
    Floor LowDonors (H2Forest.eval (249106031291539768249354546, 696341272098026404630757376) z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1611097711213058) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_114 (z : Nat) :
    Floor LowDonors (H2Forest.eval (93414761734325088239260210, 261127977036759901736534016) z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 77332690138224998) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_116 (z : Nat) :
    Floor LowDonors (H2Forest.eval (60816902170786081016626, 170005193383307227693056) z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 786668804301) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_55
end CollatzConjecture.H2ReceiptsInterior2
