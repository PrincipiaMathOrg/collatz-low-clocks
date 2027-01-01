-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsCalledCore

namespace CollatzConjecture.R969ReceiptsCalled2
open CollatzConjecture.R969ReceiptsCalled (called_floor direct_floor floor127_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_843 (z : Nat) :
    Floor LowDonors (3261998363543671836524338 + 3442605166011971360784384 * z) :=
  called_floor (f := ⟨796114, 419904⟩)
    (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 168776261907052) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_844 (z : Nat) :
    Floor LowDonors (3499744566906422578 + 3693514644397228032 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_119) .of243_119
    (fg := Row314FootRank.b243_119[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 741692557208) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_845 (z : Nat) :
    Floor LowDonors (777721014870050098 + 820781032088272896 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568268) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_846 (z : Nat) :
    Floor LowDonors (4666326089213117746 + 4924686192529637376 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 988923409612) (alpha := 1043677052928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_847 (z : Nat) :
    Floor LowDonors (9332652178440601138 + 9849372385059274752 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568268) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_848 (z : Nat) :
    Floor LowDonors (1415797900843594208050 + 1494186269970473680896 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4688229497417) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_849 (z : Nat) :
    Floor LowDonors (1223249386328875917038386 + 1290976937254489260294144 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4050630285769289) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_850 (z : Nat) :
    Floor LowDonors (283479309919304759602 + 299174686196175470592 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7509637141738) (alpha := 7925422620672)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_851 (z : Nat) :
    Floor LowDonors (2765230275159341362 + 2918332558536081408 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73253585898) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_852 (z : Nat) :
    Floor LowDonors (777721014867796786 + 820781032088272896 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994837) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_943 (z : Nat) :
    Floor LowDonors (8494787405074358587186 + 8965117619822842085376 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 439521515382) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_944 (z : Nat) :
    Floor LowDonors (33979149620223373725490 + 35860470479291368341504 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 1758086061529) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_945 (z : Nat) :
    Floor LowDonors (815499590885962964649010 + 860651291502992840196096 * z) :=
  called_floor (f := ⟨210898, 139968⟩)
    (gs := Row314JointCheap.book243_123) .of243_123
    (g := Row314JointCheap.book243_123[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305795) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_946 (z : Nat) :
    Floor LowDonors (62995402204805762866 + 66483263599150104576 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417910) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_947 (z : Nat) :
    Floor LowDonors (167987739212068589362 + 177288702931066945536 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1483385114422) (alpha := 1565515579392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_948 (z : Nat) :
    Floor LowDonors (5663191603374136921906 + 5976745079881894723584 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305790) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_949 (z : Nat) :
    Floor LowDonors (12095117223224055630130 + 12764786611036820078592 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20025699044637) (alpha := 21134460321792)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_950 (z : Nat) :
    Floor LowDonors (483259016821286740363570 + 510015580149921683079168 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b19683_7263) .of19683_7263
    (fg := Row314FootRank.b19683_7263[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 800124500892702) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_951 (z : Nat) :
    Floor LowDonors (1032116669715144703205170 + 1089261790808475313373184 * z) :=
  called_floor (f := ⟨567442, 419904⟩)
    (gs := Row314JointCheap.book729_256) .of729_256
    (g := Row314JointCheap.book729_256[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31645549107576) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_952 (z : Nat) :
    Floor LowDonors (39327719467908473650 + 41505174165846491136 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_116) .of243_116
    (fg := Row314FootRank.b243_116[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217637) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1002 (z : Nat) :
    Floor LowDonors (3866072134570491091665970 + 4080124641199373464633344 * z) :=
  called_floor (f := ⟨210898, 139968⟩)
    (gs := Row314JointCheap.book243_123) .of243_123
    (g := Row314JointCheap.book243_123[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305795) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1003 (z : Nat) :
    Floor LowDonors (11326383206750891681074 + 11953490159763789447168 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989675) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1004 (z : Nat) :
    Floor LowDonors (5033948091890633418034 + 5312662293228350865408 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217635) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1005 (z : Nat) :
    Floor LowDonors (7373947400286338098 + 7782220156096217088 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582908) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1006 (z : Nat) :
    Floor LowDonors (44243684401316854834 + 46693320936577302528 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4688229497412) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1007 (z : Nat) :
    Floor LowDonors (58991579201864956978 + 62257761248769736704 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663228) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1008 (z : Nat) :
    Floor LowDonors (271833196961820317073202 + 286883763834330946732032 * z) :=
  called_floor (f := ⟨547858, 419904⟩)
    (gs := Row314JointCheap.book729_222) .of729_222
    (g := Row314JointCheap.book729_222[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7032344246122) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1009 (z : Nat) :
    Floor LowDonors (149322434854255497010 + 157589958160948396032 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1318564546145) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1010 (z : Nat) :
    Floor LowDonors (12443536237899253042 + 13132496513412366336 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2637129092300) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1011 (z : Nat) :
    Floor LowDonors (1007926435268516611378 + 1063732217586401673216 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 213607456476108) (alpha := 225434243432448)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1012 (z : Nat) :
    Floor LowDonors (597289739418371851570 + 630359832643793584128 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 126582196430284) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1013 (z : Nat) :
    Floor LowDonors (19663859733924644146 + 20752587082923245568 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108812) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1014 (z : Nat) :
    Floor LowDonors (33182763300917033266 + 35019990702432976896 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030762) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1015 (z : Nat) :
    Floor LowDonors (353949475211007441202 + 373546567492618420224 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994838) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1016 (z : Nat) :
    Floor LowDonors (78655438935871142194 + 83010348331692982272 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554410) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1017 (z : Nat) :
    Floor LowDonors (471932633614335293746 + 498062089990157893632 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326442) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1074 (z : Nat) :
    Floor LowDonors (7732144269140982183318322 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨210898, 139968⟩)
    (gs := Row314JointCheap.book243_123) .of243_123
    (g := Row314JointCheap.book243_123[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305795) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1075 (z : Nat) :
    Floor LowDonors (2446498772658192603105586 + 2581953874508978520588288 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989675) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1076 (z : Nat) :
    Floor LowDonors (1087332787848376818288946 + 1147535055337323786928128 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217635) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1077 (z : Nat) :
    Floor LowDonors (2687803827382450556722 + 2836619246897071128576 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23734161830676) (alpha := 25048249270272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1078 (z : Nat) :
    Floor LowDonors (30203688551330654097202 + 31875973759370105192448 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 266708166964236) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1167 (z : Nat) :
    Floor LowDonors (241629508410627003309874 + 255007790074960841539584 * z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66677041741053) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_843
end CollatzConjecture.R969ReceiptsCalled2
