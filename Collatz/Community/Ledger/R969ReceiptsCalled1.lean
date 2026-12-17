-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsCalledCore

namespace CollatzConjecture.R969ReceiptsCalled1
open CollatzConjecture.R969ReceiptsCalled (called_floor direct_floor floor127_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_801 (z : Nat) :
    Floor LowDonors (9071337917416117358386 + 9573589958277615058944 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 469352321357) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_802 (z : Nat) :
    Floor LowDonors (2516974045946241601330 + 2656331146614175432704 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 130228597149) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_803 (z : Nat) :
    Floor LowDonors (15101844275657094450994 + 15937986879685052596224 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 781371582901) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_804 (z : Nat) :
    Floor LowDonors (161086338940434413506354 + 170005193383307227693056 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 8334630217631) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_805 (z : Nat) :
    Floor LowDonors (543666393923886203065138 + 573767527668661893464064 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate6)
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_806 (z : Nat) :
    Floor LowDonors (16126822964259997406002 + 17019715481382426771456 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate8)
    (beta := 34766838618) (alpha := 36691771392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_807 (z : Nat) :
    Floor LowDonors (8698662302783190674494258 + 9180280442698590295425024 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate10)
    (beta := 18752917989671) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_808 (z : Nat) :
    Floor LowDonors (1887730534461256639282 + 1992248359960631574528 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate12)
    (beta := 24417861964) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_809 (z : Nat) :
    Floor LowDonors (15464288538281648382957874 + 16320498564797493858533376 * z) :=
  called_floor (f := ⟨16835410, 11337408⟩)
    (gs := Row314JointCheap.book19683_9545) .of19683_9545
    (g := Row314JointCheap.book19683_9545[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305794) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_810 (z : Nat) :
    Floor LowDonors (20619051384375171952040242 + 21760664753063325144711168 * z) :=
  called_floor (f := ⟨16835410, 11337408⟩)
    (gs := Row314JointCheap.book19683_9545) .of19683_9545
    (g := Row314JointCheap.book19683_9545[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66677041741058) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_811 (z : Nat) :
    Floor LowDonors (181222131307976482968370 + 191255842556220631154688 * z) :=
  called_floor (f := ⟨210898, 139968⟩)
    (gs := Row314JointCheap.book243_123) .of243_123
    (g := Row314JointCheap.book243_123[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_812 (z : Nat) :
    Floor LowDonors (90611065653988241484082 + 95627921278110315577344 * z) :=
  called_floor (f := ⟨210898, 139968⟩)
    (gs := Row314JointCheap.book243_123) .of243_123
    (g := Row314JointCheap.book243_123[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_813 (z : Nat) :
    Floor LowDonors (1449777050483336483251762 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨393781330, 306110016⟩)
    (gs := Row314JointCheap.book531441_152207) .of531441_152207
    (g := Row314JointCheap.book531441_152207[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_383) .of729_383
    (fg := Row314FootRank.b729_383[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171795) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_814 (z : Nat) :
    Floor LowDonors (1749872283449462578 + 1846757322198614016 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b27_13) .of27_13
    (fg := Row314FootRank.b27_13[23]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15451928274) (alpha := 16307453952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_815 (z : Nat) :
    Floor LowDonors (2551313789273492066098 + 2692572175765579235328 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22528911425214) (alpha := 23776267862016)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_816 (z : Nat) :
    Floor LowDonors (88487368802740113202 + 93386641873154605056 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582902) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_817 (z : Nat) :
    Floor LowDonors (10067896183776424109362 + 10625324586456701730816 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_0) .of243_0
    (fg := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435263) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_818 (z : Nat) :
    Floor LowDonors (30203688551329250551090 + 31875973759370105192448 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_0) .of243_0
    (fg := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50007781305791) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_819 (z : Nat) :
    Floor LowDonors (1223249386328880300527410 + 1290976937254489260294144 * z) :=
  called_floor (f := ⟨495442, 419904⟩)
    (gs := Row314JointCheap.book729_131) .of729_131
    (g := Row314JointCheap.book729_131[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 84388130953526) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_820 (z : Nat) :
    Floor LowDonors (25484362215182776221490 + 26895352859468526256128 * z) :=
  called_floor (f := ⟨545554, 419904⟩)
    (gs := Row314JointCheap.book729_218) .of729_218
    (g := Row314JointCheap.book729_218[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_297) .of729_297
    (fg := Row314FootRank.b729_297[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14064688492252) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_821 (z : Nat) :
    Floor LowDonors (125990804408569134130 + 132966527198300209152 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13350466029756) (alpha := 14089640214528)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_822 (z : Nat) :
    Floor LowDonors (2073922706331106354 + 2188749418902061056 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757692) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_823 (z : Nat) :
    Floor LowDonors (671950956845686553650 + 709154811724267782144 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 71202485492036) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_824 (z : Nat) :
    Floor LowDonors (2457982466745138226 + 2594073385365405696 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194300) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_825 (z : Nat) :
    Floor LowDonors (265462106408179432498 + 280159925619463815168 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28129376984508) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_826 (z : Nat) :
    Floor LowDonors (117983158403963226418 + 124515522497539473408 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895725) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_827 (z : Nat) :
    Floor LowDonors (157310877871688845618 + 166020696663385964544 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194300) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_828 (z : Nat) :
    Floor LowDonors (5033948091881938375474 + 5312662293228350865408 * z) :=
  called_floor (f := ⟨567442, 419904⟩)
    (gs := Row314JointCheap.book729_256) .of729_256
    (g := Row314JointCheap.book729_256[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388600) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_829 (z : Nat) :
    Floor LowDonors (10067896183763876751154 + 10625324586456701730816 * z) :=
  called_floor (f := ⟨567442, 419904⟩)
    (gs := Row314JointCheap.book729_256) .of729_256
    (g := Row314JointCheap.book729_256[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388600) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_830 (z : Nat) :
    Floor LowDonors (24887072475580501810 + 26264993026824732672 * z) :=
  called_floor (f := ⟨569170, 419904⟩)
    (gs := Row314JointCheap.book729_259) .of729_259
    (g := Row314JointCheap.book729_259[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5150642757) (alpha := 5435817984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_831 (z : Nat) :
    Floor LowDonors (27997956535028064562 + 29548117155177824256 * z) :=
  called_floor (f := ⟨569170, 419904⟩)
    (gs := Row314JointCheap.book729_259) .of729_259
    (g := Row314JointCheap.book729_259[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5150642757) (alpha := 5435817984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_832 (z : Nat) :
    Floor LowDonors (48380468892528495653938 + 51059146444147280314368 * z) :=
  called_floor (f := ⟨569170, 419904⟩)
    (gs := Row314JointCheap.book729_259) .of729_259
    (g := Row314JointCheap.book729_259[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5150642757) (alpha := 5435817984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_833 (z : Nat) :
    Floor LowDonors (37330608713370752818 + 39397489540237099008 * z) :=
  called_floor (f := ⟨569170, 419904⟩)
    (gs := Row314JointCheap.book729_259) .of729_259
    (g := Row314JointCheap.book729_259[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5150642757) (alpha := 5435817984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_834 (z : Nat) :
    Floor LowDonors (90611065654010898158386 + 95627921278110315577344 * z) :=
  called_floor (f := ⟨447634, 419904⟩)
    (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108816) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_835 (z : Nat) :
    Floor LowDonors (7339496317973183013248818 + 7745861623526935561764864 * z) :=
  called_floor (f := ⟨447634, 419904⟩)
    (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 126582196430288) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_836 (z : Nat) :
    Floor LowDonors (241629508410695728422706 + 255007790074960841539584 * z) :=
  called_floor (f := ⟨447634, 419904⟩)
    (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108816) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_837 (z : Nat) :
    Floor LowDonors (4147845412636468018 + 4377498837804122112 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030766) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_838 (z : Nat) :
    Floor LowDonors (9556635830694336958258 + 10085757322300697346048 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b6561_600) .of6561_600
    (fg := Row314FootRank.b6561_600[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 84388130953526) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_839 (z : Nat) :
    Floor LowDonors (1415797900843424845618 + 1494186269970473680896 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_314) .of729_314
    (fg := Row314FootRank.b729_314[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326446) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_840 (z : Nat) :
    Floor LowDonors (2831595801687322693426 + 2988372539940947361792 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652897) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_841 (z : Nat) :
    Floor LowDonors (653136330053997754859314 + 689298476995988284243968 * z) :=
  called_floor (f := ⟨796114, 419904⟩)
    (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33793367137820) (alpha := 35664401793024)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_842 (z : Nat) :
    Floor LowDonors (30203688551327228510002 + 31875973759370105192448 * z) :=
  called_floor (f := ⟨796114, 419904⟩)
    (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165804) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_801
end CollatzConjecture.R969ReceiptsCalled1
