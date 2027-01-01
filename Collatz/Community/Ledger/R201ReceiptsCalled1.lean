-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsCalledCore

namespace CollatzConjecture.R201ReceiptsCalled1
open CollatzConjecture.R201ReceiptsCalled (called_floor direct_floor floor127_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_4 (z : Nat) :
    Floor LowDonors (2149276409789034659194162 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_0) .of243_0
    (fg := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600063) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_6 (z : Nat) :
    Floor LowDonors (1074638204894600043920434 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715210812) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_10 (z : Nat) :
    Floor LowDonors (18447387397874159410 + 46693320936577302528 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 162896292278) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_11 (z : Nat) :
    Floor LowDonors (1574177057951829626674 + 3984496719921263149056 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607820) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_12 (z : Nat) :
    Floor LowDonors (510033366776458712664370 + 1290976937254489260294144 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014699) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_15 (z : Nat) :
    Floor LowDonors (6296708231816476004146 + 15937986879685052596224 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_223) .of243_223
    (fg := Row314FootRank.b243_223[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431362) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_17 (z : Nat) :
    Floor LowDonors (268659551223675873579826 + 680020773533228910772224 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900169) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_25 (z : Nat) :
    Floor LowDonors (75560498781614792561458 + 191255842556220631154688 * z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698954) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_34 (z : Nat) :
    Floor LowDonors (906725985379817448443698 + 2295070110674647573856256 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558100748) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_37 (z : Nat) :
    Floor LowDonors (1611957307341904045986610 + 4080124641199373464633344 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate9)
    (beta := 3475120901952) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_39 (z : Nat) :
    Floor LowDonors (1360088978069730297286450 + 3442605166011971360784384 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837151158) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_47 (z : Nat) :
    Floor LowDonors (604483990253544959064370 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16013357116210326) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_49 (z : Nat) :
    Floor LowDonors (151120997563375620624178 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_102) .of243_102
    (fg := Row314FootRank.b243_102[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426350766) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_58 (z : Nat) :
    Floor LowDonors (302241995127672392857906 + 765023370224882524618752 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558129002) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_65 (z : Nat) :
    Floor LowDonors (805978653670558640060722 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821591658) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_68 (z : Nat) :
    Floor LowDonors (15129163589666048015410 + 38294359833110460235776 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1603143860463676) (alpha := 4057816381784064)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_70 (z : Nat) :
    Floor LowDonors (680044489034537253113650 + 1721302583005985680392192 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b6561_600) .of6561_600
    (fg := Row314FootRank.b6561_600[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918572683) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_71 (z : Nat) :
    Floor LowDonors (4080266934207220633535794 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 864721284274465906) (alpha := 2188749418902061056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_73 (z : Nat) :
    Floor LowDonors (402989326835280324645682 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_435) .of729_435
    (fg := Row314FootRank.b729_435[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214394474) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_76 (z : Nat) :
    Floor LowDonors (4298552819576240628704050 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b19683_13242) .of19683_13242
    (fg := Row314FootRank.b19683_13242[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 910982093721228837) (alpha := 2305843009213693952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_79 (z : Nat) :
    Floor LowDonors (805978653670571912478514 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨796114, 419904⟩)
    (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823420) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_99 (z : Nat) :
    Floor LowDonors (151120997563230003188530 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705397923) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_102 (z : Nat) :
    Floor LowDonors (340022244517267698058546 + 860651291502992840196096 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 72060107022872012) (alpha := 182395784908505088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_106 (z : Nat) :
    Floor LowDonors (2295150150491557349522482 + 5809396217645201671323648 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 243202861202193084) (alpha := 615585774066204672)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_111 (z : Nat) :
    Floor LowDonors (805978653670547203018546 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643182711) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_118 (z : Nat) :
    Floor LowDonors (2720177956138202902204210 + 6885210332023942721568768 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24020035674291212) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_121 (z : Nat) :
    Floor LowDonors (805978653670578730007602 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_130) .of243_130
    (fg := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 85404571286368764) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_123 (z : Nat) :
    Floor LowDonors (2149276409788211183715634 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860633676) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_124 (z : Nat) :
    Floor LowDonors (170011122258808257870898 + 430325645751496420098048 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_212) .of243_212
    (fg := Row314FootRank.b243_212[29]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18015026755736483) (alpha := 45598946227126272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_133 (z : Nat) :
    Floor LowDonors (3541898380391817905458 + 8965117619822842085376 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114822348) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_140 (z : Nat) :
    Floor LowDonors (765050050164222099099442 + 1936465405881733890441216 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6755635033397516) (alpha := 17099604835172352)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_143 (z : Nat) :
    Floor LowDonors (2988476758453991717170 + 7564317991725523009536 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_107) .of243_107
    (fg := Row314FootRank.b243_107[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047626) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_145 (z : Nat) :
    Floor LowDonors (1074638204894600813749042 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_146) .of243_146
    (fg := Row314FootRank.b243_146[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 227745523430421788) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_147 (z : Nat) :
    Floor LowDonors (1721362612869501226831666 + 4357047163233901253492736 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 91201072950866551) (alpha := 230844665274826752)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_153 (z : Nat) :
    Floor LowDonors (3626903941521014675902258 + 9180280442698590295425024 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32026714232418401) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_156 (z : Nat) :
    Floor LowDonors (1611957307342676122570546 + 4080124641199373464633344 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214408204) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_165 (z : Nat) :
    Floor LowDonors (2720177956138177237164850 + 6885210332023942721568768 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32795355373965292693) (alpha := 83010348331692982272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_167 (z : Nat) :
    Floor LowDonors (2149276409788161872067634 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 227745523430311612) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_168 (z : Nat) :
    Floor LowDonors (1208967980505840380334898 + 3060093480899530098475008 * z) :=
  called_floor (f := ⟨22502098, 11337408⟩)
    (gs := Row314JointCheap.book19683_19383) .of19683_19383
    (g := Row314JointCheap.book19683_19383[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058781) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_169 (z : Nat) :
    Floor LowDonors (25186832927205035922226 + 63751947518740210384896 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899654) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_171 (z : Nat) :
    Floor LowDonors (2149276409788160487163186 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860622932) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_175 (z : Nat) :
    Floor LowDonors (402989326835280047209522 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643183394) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_176 (z : Nat) :
    Floor LowDonors (1611957307341120484096306 + 4080124641199373464633344 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643183402) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_178 (z : Nat) :
    Floor LowDonors (1074638204894081614578994 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 227745523430311756) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_180 (z : Nat) :
    Floor LowDonors (2149276409788165281252658 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860623948) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_186 (z : Nat) :
    Floor LowDonors (4298552819576314551286066 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715155562) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_188 (z : Nat) :
    Floor LowDonors (1074638204894078050378546 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 227745523430311000) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_194 (z : Nat) :
    Floor LowDonors (1813451970760510618436914 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 384320570789021516) (alpha := 972777519512027136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_197 (z : Nat) :
    Floor LowDonors (3223914614685351736676146 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428816404) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_201 (z : Nat) :
    Floor LowDonors (268659551223778877867314 + 680020773533228910772224 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 56936380857632716) (alpha := 144115188075855872)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_202 (z : Nat) :
    Floor LowDonors (805978653671340895861810 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 85404571286449526) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_212 (z : Nat) :
    Floor LowDonors (906725985383042857796914 + 2295070110674647573856256 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 192160285395101516) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_213 (z : Nat) :
    Floor LowDonors (590316396733744948018 + 1494186269970473680896 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470766) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_217 (z : Nat) :
    Floor LowDonors (255016683387950989759282 + 645488468627244630147072 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174281) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_224 (z : Nat) :
    Floor LowDonors (3626903941517525328297010 + 9180280442698590295425024 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 384320570788651076) (alpha := 972777519512027136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_231 (z : Nat) :
    Floor LowDonors (151120997563301151777586 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32026714232402620) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_233 (z : Nat) :
    Floor LowDonors (3223914614683757904100402 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 341618285145627964) (alpha := 864691128455135232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_235 (z : Nat) :
    Floor LowDonors (573787537623158844259378 + 1452349054411300417830912 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 60800715300576828) (alpha := 153896443516551168)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_240 (z : Nat) :
    Floor LowDonors (4080266934209130080931634 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36030053511452940) (alpha := 91197892454252544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_245 (z : Nat) :
    Floor LowDonors (10625695141207414111282 + 26895352859468526256128 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172236909) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_246 (z : Nat) :
    Floor LowDonors (2582043919303061216857906 + 6535570744850851880239104 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22800268237706124) (alpha := 57711166318706688)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_247 (z : Nat) :
    Floor LowDonors (151120997563233578485042 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32026714232388300) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_249 (z : Nat) :
    Floor LowDonors (3626903941517568739343410 + 9180280442698590295425024 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 384320570788655676) (alpha := 972777519512027136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_251 (z : Nat) :
    Floor LowDonors (3626903941517569503863602 + 9180280442698590295425024 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 43727140498620388501) (alpha := 110680464442257309696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_252 (z : Nat) :
    Floor LowDonors (906725985379392460110130 + 2295070110674647573856256 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24020035674290986) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_259 (z : Nat) :
    Floor LowDonors (453362992689690392711986 + 1147535055337323786928128 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16013357116193784) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_263 (z : Nat) :
    Floor LowDonors (805978653670546347036466 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607197110) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_272 (z : Nat) :
    Floor LowDonors (5385332156675644007218 + 13631146639813244878848 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 64927326348809365) (alpha := 164341563462254592)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_273 (z : Nat) :
    Floor LowDonors (1074638204894059927386418 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428788394) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_274 (z : Nat) :
    Floor LowDonors (453362992689681536875570 + 1147535055337323786928128 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48040071348580416) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_277 (z : Nat) :
    Floor LowDonors (2417935961011634606232370 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 85404571286365176) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_278 (z : Nat) :
    Floor LowDonors (537319102447029941314354 + 1360041547066457821544448 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_452) .of729_452
    (fg := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715153574) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_280 (z : Nat) :
    Floor LowDonors (680044489034522348717362 + 1721302583005985680392192 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 144120214045741260) (alpha := 364791569817010176)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_284 (z : Nat) :
    Floor LowDonors (645510979825737976304434 + 1633892686212712970059776 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22800268237705158) (alpha := 57711166318706688)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_285 (z : Nat) :
    Floor LowDonors (604483990255342170067762 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639532241) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_289 (z : Nat) :
    Floor LowDonors (191262512541730085484850 + 484116351470433472610304 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275066006) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_292 (z : Nat) :
    Floor LowDonors (4197805487884138415410 + 10625324586456701730816 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_201) .of243_201
    (fg := Row314FootRank.b243_201[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950903179) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_299 (z : Nat) :
    Floor LowDonors (136162472307540237420850 + 344649238497994142121984 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_507) .of729_507
    (fg := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 225442105378607) (alpha := 570630428688384)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_302 (z : Nat) :
    Floor LowDonors (2149276409796721277633842 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046862437200) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_305 (z : Nat) :
    Floor LowDonors (805978653673785258638386 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 85404571286708540) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_306 (z : Nat) :
    Floor LowDonors (510033366777942937372978 + 1290976937254489260294144 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379177660) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_311 (z : Nat) :
    Floor LowDonors (1020066733555898009467186 + 2581953874508978520588288 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27022540133685482) (alpha := 68398419340689408)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_318 (z : Nat) :
    Floor LowDonors (4298552819577474351070258 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860745148) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_319 (z : Nat) :
    Floor LowDonors (453362992689811958758450 + 1147535055337323786928128 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48040071348594236) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_320 (z : Nat) :
    Floor LowDonors (2720177956139847274893106 + 6885210332023942721568768 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_1572) .of2187_1572
    (fg := Row314FootRank.b2187_1572[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24020035674305732) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_321 (z : Nat) :
    Floor LowDonors (25186832927213466649906 + 63751947518740210384896 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_78) .of243_78
    (fg := Row314FootRank.b243_78[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399717) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_323 (z : Nat) :
    Floor LowDonors (95631256270541491766578 + 242058175735216736305152 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20266905100195458) (alpha := 51298814505517056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_326 (z : Nat) :
    Floor LowDonors (787088528975571420466 + 1992248359960631574528 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293772) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_328 (z : Nat) :
    Floor LowDonors (402989326835433285887794 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨447634, 419904⟩)
    (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_19) .of81_19
    (fg := Row314FootRank.b81_19[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699976) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_329 (z : Nat) :
    Floor LowDonors (906725985379866672795442 + 2295070110674647573856256 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558101182) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_333 (z : Nat) :
    Floor LowDonors (2417935961013106440545074 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_77) .of243_77
    (fg := Row314FootRank.b243_77[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 512427427718502984) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_335 (z : Nat) :
    Floor LowDonors (3223914614683703173877554 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428801846) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_336 (z : Nat) :
    Floor LowDonors (604483990253231431126834 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705400673) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_338 (z : Nat) :
    Floor LowDonors (1813451970759378824035378 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_239) .of243_239
    (fg := Row314FootRank.b243_239[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 192160285394390828) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_339 (z : Nat) :
    Floor LowDonors (1208967980506258510614322 + 3060093480899530098475008 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410799542) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_346 (z : Nat) :
    Floor LowDonors (805978653670970527896370 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428803426) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_375 (z : Nat) :
    Floor LowDonors (2720177956139433940279090 + 6885210332023942721568768 * z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821939) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_376 (z : Nat) :
    Floor LowDonors (1770949190194636994866 + 4482558809911421042688 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176362) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_379 (z : Nat) :
    Floor LowDonors (12593416463606315973682 + 31875973759370105192448 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349884) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_381 (z : Nat) :
    Floor LowDonors (25186832927212889345842 + 63751947518740210384896 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724982) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_391 (z : Nat) :
    Floor LowDonors (4298552819578358871832882 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_437) .of729_437
    (fg := Row314FootRank.b729_437[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715209718) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_393 (z : Nat) :
    Floor LowDonors (402989326835425247722546 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643198780) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_394 (z : Nat) :
    Floor LowDonors (3223914614683305972212530 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 683236570291160152) (alpha := 1729382256910270464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_405 (z : Nat) :
    Floor LowDonors (3223914614683790519008306 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 341618285145631420) (alpha := 864691128455135232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_410 (z : Nat) :
    Floor LowDonors (1074638204894593845508402 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428802538) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_419 (z : Nat) :
    Floor LowDonors (604483990253067148627762 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399222) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_4
end CollatzConjecture.R201ReceiptsCalled1
