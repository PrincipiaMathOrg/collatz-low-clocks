-- Receipt discharge for kelvinleung's 69-leaf odd-t h=2 forest
-- (n-1c7b7ea2eb; assembly n-5747b5d7cb; part lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: they prove the hfloor input to
-- H2ForestBridge.supports_of_floor; Remaining composition via
-- pay_if_original is separate.
import Collatz.Community.Ledger.H2ReceiptsCalledCore

namespace CollatzConjecture.H2ReceiptsCalled1
open CollatzConjecture.H2ReceiptsCalled (called_floor direct_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_3 (z : Nat) :
    Floor LowDonors (H2Forest.eval (1069047108470863466290, 2988372539940947361792) z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9440025651638) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_4 (z : Nat) :
    Floor LowDonors (H2Forest.eval (91225353256180250480434, 255007790074960841539584) z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 805548855606540) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_6 (z : Nat) :
    Floor LowDonors (H2Forest.eval (35030535650373258566908210, 97922991388784963151200256) z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 927992281658735766) (alpha := 2594073385365405696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_7 (z : Nat) :
    Floor LowDonors (H2Forest.eval (23353690433581756063208242, 65281994259189975434133504) z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_435) .of729_435
    (fg := Row314FootRank.b729_435[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 824882028141083754) (alpha := 2305843009213693952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_16 (z : Nat) :
    Floor LowDonors (H2Forest.eval (186829523468657157645176626, 522255954073519803473068032) z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1649764056282194964) (alpha := 4611686018427387904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_18 (z : Nat) :
    Floor LowDonors (H2Forest.eval (236456115640017196933877554, 660980191874298501270601728) z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2087982633732135180) (alpha := 5836665117072162816)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_23 (z : Nat) :
    Floor LowDonors (H2Forest.eval (186829523468655509082378034, 522255954073519803473068032) z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1649764056282180406) (alpha := 4611686018427387904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_27 (z : Nat) :
    Floor LowDonors (H2Forest.eval (729802826049433682803762, 2040062320599686732316672) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 77332690138227004) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_34 (z : Nat) :
    Floor LowDonors (H2Forest.eval (39409352606669422868729650, 110163365312383083545100288) z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 347997105622021558) (alpha := 972777519512027136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_35 (z : Nat) :
    Floor LowDonors (H2Forest.eval (46707380867163755699439922, 130563988518379950868267008) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 77332690138227004) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_36 (z : Nat) :
    Floor LowDonors (H2Forest.eval (52545803475559225233210418, 146884487083177444726800384) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5567953689952344388) (alpha := 15564440312192434176)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_44 (z : Nat) :
    Floor LowDonors (H2Forest.eval (8757633912593204232114994, 24480747847196240787800064) z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_205) .of243_205
    (fg := Row314FootRank.b243_205[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 309330760552908022) (alpha := 864691128455135232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_47 (z : Nat) :
    Floor LowDonors (H2Forest.eval (15569126955721173740520754, 43521329506126650289422336) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3299528112564335661) (alpha := 9223372036854775808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_52 (z : Nat) :
    Floor LowDonors (H2Forest.eval (26272901737779497867206450, 73442243541588722363400192) z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7249939700458749) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_63 (z : Nat) :
    Floor LowDonors (H2Forest.eval (18704048209805974542013234, 52284565958806815041912832) z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_386) .of729_386
    (fg := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 660650755204305808) (alpha := 1846757322198614016)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_64 (z : Nat) :
    Floor LowDonors (H2Forest.eval (13136450868889465536303922, 36721121770794361181700096) z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 43499638202751561) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_67 (z : Nat) :
    Floor LowDonors (H2Forest.eval (91225353256178644472626, 255007790074960841539584) z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3222195422426104) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_70 (z : Nat) :
    Floor LowDonors (H2Forest.eval (923656701718814671993906, 2581953874508978520588288) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97874185956193570) (alpha := 273593677362757632)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_72 (z : Nat) :
    Floor LowDonors (H2Forest.eval (121633804341569125319986, 340010386766614455386112) z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25777563379408332) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_76 (z : Nat) :
    Floor LowDonors (H2Forest.eval (17515267825186539851535154, 48961495694392481575600128) z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 618661521105820685) (alpha := 1729382256910270464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_80 (z : Nat) :
    Floor LowDonors (H2Forest.eval (62276507822883389677963570, 174085318024506601157689344) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_507) .of729_507
    (fg := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 103110253517633327) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_84 (z : Nat) :
    Floor LowDonors (H2Forest.eval (9852338151667344698412850, 27540841328095770886275072) z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 86999276405505292) (alpha := 243194379878006784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_87 (z : Nat) :
    Floor LowDonors (H2Forest.eval (210183213902236939109781298, 587537948332709778907201536) z) :=
  direct_floor (beta := 10874909550688173) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_88 (z : Nat) :
    Floor LowDonors (H2Forest.eval (35030535650371908004008754, 97922991388784963151200256) z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1237323042211599985) (alpha := 3458764513820540928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_90 (z : Nat) :
    Floor LowDonors (H2Forest.eval (35030535650372390957579314, 97922991388784963151200256) z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3711969126634851132) (alpha := 10376293541461622784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_91 (z : Nat) :
    Floor LowDonors (H2Forest.eval (46707380867163711186652978, 130563988518379950868267008) z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_206) .of243_206
    (fg := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2474646084423261810) (alpha := 6917529027641081856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_3
end CollatzConjecture.H2ReceiptsCalled1
