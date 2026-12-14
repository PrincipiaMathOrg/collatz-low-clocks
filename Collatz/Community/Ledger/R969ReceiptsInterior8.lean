-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior8
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_644 (z : Nat) :
    Floor LowDonors (125990804408664625714 + 132966527198300209152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 104300515856) (alpha := 110075314176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_645 (z : Nat) :
    Floor LowDonors (3023779305805736350258 + 3191196652759205019648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2503212380578) (alpha := 2641807540224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_646 (z : Nat) :
    Floor LowDonors (471932633614589399602 + 498062089990157893632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791450) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_647 (z : Nat) :
    Floor LowDonors (1415797900843628139058 + 1494186269970473680896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_648 (z : Nat) :
    Floor LowDonors (38226543322777346937394 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31645549107571) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_649 (z : Nat) :
    Floor LowDonors (2516974045944777314866 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554407) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_650 (z : Nat) :
    Floor LowDonors (5504622238480597256539954 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791450) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_651 (z : Nat) :
    Floor LowDonors (3826970683930712159794 + 4038858263648368852992 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 49502002642) (alpha := 52242776064)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_652 (z : Nat) :
    Floor LowDonors (1592772638447816881714 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20602571032) (alpha := 21743271936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_653 (z : Nat) :
    Floor LowDonors (43004861238125364459058 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417905) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_654 (z : Nat) :
    Floor LowDonors (30203688551333866976818 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791450) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_655 (z : Nat) :
    Floor LowDonors (483259016821311116621362 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663223) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_656 (z : Nat) :
    Floor LowDonors (167987739211932144178 + 177288702931066945536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 139067354476) (alpha := 146767085568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_657 (z : Nat) :
    Floor LowDonors (12742181107592696992306 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10548516369190) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_658 (z : Nat) :
    Floor LowDonors (870848440071940306252594 + 919064635994651045658624 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2816113928149) (alpha := 2972033482752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_659 (z : Nat) :
    Floor LowDonors (38226543322834865894194 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123615426199) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_660 (z : Nat) :
    Floor LowDonors (223983652285268697394 + 236384937241422594048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4578349116) (alpha := 4831838208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_661 (z : Nat) :
    Floor LowDonors (1592772638449800651058 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32557149285) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_662 (z : Nat) :
    Floor LowDonors (14334953746041823633714 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_663 (z : Nat) :
    Floor LowDonors (6371090553802924564786 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_664 (z : Nat) :
    Floor LowDonors (19113271661394947547442 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791449) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_665 (z : Nat) :
    Floor LowDonors (149322434854461728050 + 157589958160948396032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_666 (z : Nat) :
    Floor LowDonors (3583738436510272808242 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5933540457667) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_667 (z : Nat) :
    Floor LowDonors (9831929866891126066 + 10376293541461622784 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_668 (z : Nat) :
    Floor LowDonors (176974737605479982386 + 186773283746309210112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_669 (z : Nat) :
    Floor LowDonors (15101844275544769783090 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_670 (z : Nat) :
    Floor LowDonors (629243511481032074290 + 664082786653543858176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_671 (z : Nat) :
    Floor LowDonors (64507291857127466562610 + 68078861925529707085824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_672 (z : Nat) :
    Floor LowDonors (4247393702496966505522 + 4482558809911421042688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_673 (z : Nat) :
    Floor LowDonors (74661217427245943602 + 78794979080474198016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_674 (z : Nat) :
    Floor LowDonors (19663859733782252338 + 20752587082923245568 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_675 (z : Nat) :
    Floor LowDonors (235966316807179127602 + 249031044995078946816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895723) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_676 (z : Nat) :
    Floor LowDonors (471932633614740802354 + 498062089990157893632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791449) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_677 (z : Nat) :
    Floor LowDonors (25484362215184871377714 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21097032738379) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_678 (z : Nat) :
    Floor LowDonors (2577381423046849583041330 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2133665335713862) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_679 (z : Nat) :
    Floor LowDonors (2389158957673301851954 + 2521439330575174336512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_680 (z : Nat) :
    Floor LowDonors (14334953746055205666610 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 370846278602) (alpha := 391378894848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_681 (z : Nat) :
    Floor LowDonors (80543169470200495914802 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554405) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_682 (z : Nat) :
    Floor LowDonors (4247393702531772579634 + 4482558809911421042688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13735047353) (alpha := 14495514624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_683 (z : Nat) :
    Floor LowDonors (9556635830687148164914 + 10085757322300697346048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852401) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_684 (z : Nat) :
    Floor LowDonors (943865267229266429746 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861964) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_685 (z : Nat) :
    Floor LowDonors (629243511482629637938 + 664082786653543858176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574642) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_686 (z : Nat) :
    Floor LowDonors (101937448860740035430194 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2637129092296) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_687 (z : Nat) :
    Floor LowDonors (7550922137831329646386 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895724) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_688 (z : Nat) :
    Floor LowDonors (5504622238479039312107314 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895724) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_689 (z : Nat) :
    Floor LowDonors (14747894800474065202 + 15564440312192434176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_690 (z : Nat) :
    Floor LowDonors (39327719467576084786 + 41505174165846491136 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298572) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_691 (z : Nat) :
    Floor LowDonors (9556635830694622677298 + 10085757322300697346048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15822774553784) (alpha := 16698832846848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_692 (z : Nat) :
    Floor LowDonors (353949475211377564978 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_693 (z : Nat) :
    Floor LowDonors (3185545276902398084146 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861963) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_694 (z : Nat) :
    Floor LowDonors (21502430619081219355186 + 22692953975176569028608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568266) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_695 (z : Nat) :
    Floor LowDonors (10499233700735914546 + 11080543933191684096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8691709653) (alpha := 9172942848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_696 (z : Nat) :
    Floor LowDonors (307247808340857394 + 324259173170675712 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 254352727) (alpha := 268435456)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_697 (z : Nat) :
    Floor LowDonors (8295690825194312242 + 8754997675608244224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6867523676) (alpha := 7247757312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_698 (z : Nat) :
    Floor LowDonors (199096579806374695474 + 210119944214597861376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568267) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_699 (z : Nat) :
    Floor LowDonors (96760937785779882332722 + 102118292888294560628736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 80102796178541) (alpha := 84537841287168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_700 (z : Nat) :
    Floor LowDonors (19663859733932839474 + 20752587082923245568 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574642) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_701 (z : Nat) :
    Floor LowDonors (1592772638448997405234 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1318564546147) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_702 (z : Nat) :
    Floor LowDonors (3185545276898226770482 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2637129092296) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_703 (z : Nat) :
    Floor LowDonors (8494787405061116695090 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7032344246125) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_704 (z : Nat) :
    Floor LowDonors (7550922137832077955634 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663222) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_705 (z : Nat) :
    Floor LowDonors (15101844275665595830834 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326447) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_706 (z : Nat) :
    Floor LowDonors (30203688551330215662130 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652895) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_707 (z : Nat) :
    Floor LowDonors (483259016821284514075186 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 400062250446348) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_708 (z : Nat) :
    Floor LowDonors (5663191603414066347826 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36626792946) (alpha := 38654705664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_709 (z : Nat) :
    Floor LowDonors (2516974045947698429746 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_710 (z : Nat) :
    Floor LowDonors (203874897721475962847026 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1318564546146) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_711 (z : Nat) :
    Floor LowDonors (241629508410608521396018 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_712 (z : Nat) :
    Floor LowDonors (2577381423046891007459122 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435262) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_713 (z : Nat) :
    Floor LowDonors (152906173291322679610162 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_714 (z : Nat) :
    Floor LowDonors (2831595801691160733490 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_715 (z : Nat) :
    Floor LowDonors (57339814983811163407666 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_716 (z : Nat) :
    Floor LowDonors (25484362215027183733042 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_717 (z : Nat) :
    Floor LowDonors (489852247540638950765362 + 516973857746991213182976 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1584064084583) (alpha := 1671768834048)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_718 (z : Nat) :
    Floor LowDonors (2516974045928610738994 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_719 (z : Nat) :
    Floor LowDonors (10309525692187311892214578 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870526) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_720 (z : Nat) :
    Floor LowDonors (20998467401299513138 + 22161087866383368192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 69533677236) (alpha := 73383542784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_721 (z : Nat) :
    Floor LowDonors (74661217427294244658 + 78794979080474198016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852401) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_722 (z : Nat) :
    Floor LowDonors (16591381650518298418 + 17509995351216488448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189421) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_723 (z : Nat) :
    Floor LowDonors (3686973700123643698 + 3891110078048108544 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12208930981) (alpha := 12884901888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_724 (z : Nat) :
    Floor LowDonors (33182763301068853042 + 35019990702432976896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 109880378844) (alpha := 115964116992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_725 (z : Nat) :
    Floor LowDonors (132731053204070190898 + 140079962809731907584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515381) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_726 (z : Nat) :
    Floor LowDonors (3185545276898124484402 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10548516369189) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_727 (z : Nat) :
    Floor LowDonors (4247393702530944061234 + 4482558809911421042688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14064688492253) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_728 (z : Nat) :
    Floor LowDonors (629243511485993570098 + 664082786653543858176 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554406) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_729 (z : Nat) :
    Floor LowDonors (11326383206738332507954 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73253585895) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_730 (z : Nat) :
    Floor LowDonors (22652766413462638190386 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_731 (z : Nat) :
    Floor LowDonors (30203688551381921193778 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895724) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_732 (z : Nat) :
    Floor LowDonors (5154762846093692214730546 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870527) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_733 (z : Nat) :
    Floor LowDonors (188986206618857391922 + 199449790797450313728 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4889086679) (alpha := 5159780352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_734 (z : Nat) :
    Floor LowDonors (18142675834846305208114 + 19147179916555230117888 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 469352321357) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_735 (z : Nat) :
    Floor LowDonors (132731053205840086834 + 140079962809731907584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3433761837) (alpha := 3623878656)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_644
end CollatzConjecture.R969ReceiptsInterior8
