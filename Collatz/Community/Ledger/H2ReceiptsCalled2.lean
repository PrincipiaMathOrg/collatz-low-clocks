-- Receipt discharge for kelvinleung's 69-leaf odd-t h=2 forest
-- (n-1c7b7ea2eb; assembly n-5747b5d7cb; part lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: they prove the hfloor input to
-- H2ForestBridge.supports_of_floor; Remaining composition via
-- pay_if_original is separate.
import Collatz.Community.Ledger.H2ReceiptsCalledCore

namespace CollatzConjecture.H2ReceiptsCalled2
open CollatzConjecture.H2ReceiptsCalled (called_floor direct_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_93 (z : Nat) :
    Floor LowDonors (H2Forest.eval (5838422608395410454401842, 16320498564797493858533376) z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 206220507035269929) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_99 (z : Nat) :
    Floor LowDonors (H2Forest.eval (46707380867163716018210098, 130563988518379950868267008) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9898584337693048268) (alpha := 27670116110564327424)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_104 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1094704239074149643046706, 3060093480899530098475008) z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 57999517603670206) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_105 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1385485052578220664128818, 3872930811763467780882432) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293622557868580428) (alpha := 820781032088272896)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_106 (z : Nat) :
    Floor LowDonors (H2Forest.eval (224448578517672078421054258, 627414791505681780502953984) z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7927809062451683270) (alpha := 22161087866383368192)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_107 (z : Nat) :
    Floor LowDonors (H2Forest.eval (29557014455002084416589618, 82622523984287312658825216) z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260997829216516321) (alpha := 729583139634020352)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_108 (z : Nat) :
    Floor LowDonors (H2Forest.eval (3117341368301012189613874, 8714094326467802506985472) z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27527114800179553) (alpha := 76948221758275584)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_113 (z : Nat) :
    Floor LowDonors (H2Forest.eval (249106031291540729008716850, 696341272098026404630757376) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26396224900514891836) (alpha := 73786976294838206464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_115 (z : Nat) :
    Floor LowDonors (H2Forest.eval (3117341368300984104554290, 8714094326467802506985472) z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27527114800179305) (alpha := 76948221758275584)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_124 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601490212038562610, 391691965555139852604801024) z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 463996140829358537) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_127 (z : Nat) :
    Floor LowDonors (H2Forest.eval (31138253911442295467509042, 87042659012253300578844672) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6599056225128660300) (alpha := 18446744073709551616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_128 (z : Nat) :
    Floor LowDonors (H2Forest.eval (23353690433581703111168818, 65281994259189975434133504) z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 824882028141081884) (alpha := 2305843009213693952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_130 (z : Nat) :
    Floor LowDonors (H2Forest.eval (70061071300745109686945074, 195845982777569926302400512) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14847876506539473996) (alpha := 41505174165846491136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_137 (z : Nat) :
    Floor LowDonors (H2Forest.eval (140122142601490219670124850, 391691965555139852604801024) z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_504) .of729_504
    (fg := Row314FootRank.b729_504[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3711969126634868506) (alpha := 10376293541461622784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_141 (z : Nat) :
    Floor LowDonors (H2Forest.eval (186829523468653624665476914, 522255954073519803473068032) z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1649764056282163766) (alpha := 4611686018427387904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_142 (z : Nat) :
    Floor LowDonors (H2Forest.eval (88671043365005530477006642, 247867571952861937976475648) z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 782993487649542582) (alpha := 2188749418902061056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_145 (z : Nat) :
    Floor LowDonors (H2Forest.eval (14778507227500921440079666, 41311261992143656329412608) z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130498914608257094) (alpha := 364791569817010176)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_152 (z : Nat) :
    Floor LowDonors (H2Forest.eval (186829523468657171234721586, 522255954073519803473068032) z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1649764056282195084) (alpha := 4611686018427387904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_154 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1946140869465141908569138, 5440166188265831286177792) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 206220507035270468) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_156 (z : Nat) :
    Floor LowDonors (H2Forest.eval (7784563477860658998904114, 21760664753063325144711168) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1649764056282183116) (alpha := 4611686018427387904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_158 (z : Nat) :
    Floor LowDonors (H2Forest.eval (124553015645769887490980146, 348170636049013202315378688) z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3299528112564348842) (alpha := 9223372036854775808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_159 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822885204818625842, 174085318024506601157689344) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13198112450257450700) (alpha := 36893488147419103232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_160 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822884542856791346, 174085318024506601157689344) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13198112450257310412) (alpha := 36893488147419103232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_165 (z : Nat) :
    Floor LowDonors (H2Forest.eval (46707380867160023859781426, 130563988518379950868267008) z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_153) .of729_153
    (fg := Row314FootRank.b729_153[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12888781689703470) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_170 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822884250934017074, 174085318024506601157689344) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_565) .of729_565
    (fg := Row314FootRank.b729_565[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6599056225128624272) (alpha := 18446744073709551616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_93
end CollatzConjecture.H2ReceiptsCalled2
