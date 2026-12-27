-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior9
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1743 (z : Nat) :
    Floor LowDonors (1611957307340649633976882 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349090) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1744 (z : Nat) :
    Floor LowDonors (3626903941519522607124274 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837151958) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1745 (z : Nat) :
    Floor LowDonors (1611957307339194948686386 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426347886) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1746 (z : Nat) :
    Floor LowDonors (134329775611833658625842 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450069) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1747 (z : Nat) :
    Floor LowDonors (1074638204892793114347826 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901797175) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1749 (z : Nat) :
    Floor LowDonors (1611957307342014408706354 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700440) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1751 (z : Nat) :
    Floor LowDonors (100747331708854021115698 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587481) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1753 (z : Nat) :
    Floor LowDonors (3223914614683278639353650 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410799285) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1754 (z : Nat) :
    Floor LowDonors (1611957307341675585210418 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399762) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1755 (z : Nat) :
    Floor LowDonors (4298552819577721776280114 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599775) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1756 (z : Nat) :
    Floor LowDonors (4298552819577725853551410 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599777) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1757 (z : Nat) :
    Floor LowDonors (3223914614683291054655794 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399662) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1758 (z : Nat) :
    Floor LowDonors (1074638204893777452122674 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215604) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1759 (z : Nat) :
    Floor LowDonors (67164887805862304010034 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724853) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1761 (z : Nat) :
    Floor LowDonors (3223914614681326157449522 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705396408) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1762 (z : Nat) :
    Floor LowDonors (604483990252753698081586 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880915) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1763 (z : Nat) :
    Floor LowDonors (537319102446903893987890 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449713) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1765 (z : Nat) :
    Floor LowDonors (1074638204893784505410866 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901798816) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1767 (z : Nat) :
    Floor LowDonors (3223914614681336434264114 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410792854) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1768 (z : Nat) :
    Floor LowDonors (3223914614681423213481778 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410793141) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1769 (z : Nat) :
    Floor LowDonors (537319102446885974298418 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901798796) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1770 (z : Nat) :
    Floor LowDonors (1074638204893781234419762 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803597625) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1772 (z : Nat) :
    Floor LowDonors (3223914614681328490943026 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698206) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1773 (z : Nat) :
    Floor LowDonors (604483990252760945838898 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880921) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1774 (z : Nat) :
    Floor LowDonors (67164887805861096050482 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724849) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1775 (z : Nat) :
    Floor LowDonors (4298552819577365342203954 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899868) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1776 (z : Nat) :
    Floor LowDonors (805978653670758601066546 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699618) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1777 (z : Nat) :
    Floor LowDonors (1074638204894346165916210 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899873) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1778 (z : Nat) :
    Floor LowDonors (134329775611792588001074 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449933) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1779 (z : Nat) :
    Floor LowDonors (402989326835379783427378 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174903) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1780 (z : Nat) :
    Floor LowDonors (1611957307341519364854322 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349810) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1781 (z : Nat) :
    Floor LowDonors (2149276409788695885681202 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799750) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1783 (z : Nat) :
    Floor LowDonors (2417935961012275992367666 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524713) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1784 (z : Nat) :
    Floor LowDonors (1360088978069407114086706 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344465305) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1786 (z : Nat) :
    Floor LowDonors (402989326835378384194354 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587449) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1787 (z : Nat) :
    Floor LowDonors (3626903941518397193097778 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287057) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1788 (z : Nat) :
    Floor LowDonors (4298552819577360371353906 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215618) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1789 (z : Nat) :
    Floor LowDonors (302241995126533623531826 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881175) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1790 (z : Nat) :
    Floor LowDonors (2720177956138814990846002 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377861230) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1791 (z : Nat) :
    Floor LowDonors (3626903941518421352288818 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287077) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1792 (z : Nat) :
    Floor LowDonors (1074638204894339915712562 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599475) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1794 (z : Nat) :
    Floor LowDonors (537319102447173913634098 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899873) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1795 (z : Nat) :
    Floor LowDonors (1611957307341612771313714 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399554) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1796 (z : Nat) :
    Floor LowDonors (805978653670806264571186 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349886) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1797 (z : Nat) :
    Floor LowDonors (2149276409788817847128626 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799850) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1798 (z : Nat) :
    Floor LowDonors (1074638204894408467417138 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599702) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1799 (z : Nat) :
    Floor LowDonors (3626903941518629121331762 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287249) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1800 (z : Nat) :
    Floor LowDonors (2149276409789163064037938 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800137) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1802 (z : Nat) :
    Floor LowDonors (3223914614683746866652466 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705400416) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1804 (z : Nat) :
    Floor LowDonors (3626903941519217899327282 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837150949) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1805 (z : Nat) :
    Floor LowDonors (2149276409785506573943858 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449275) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1806 (z : Nat) :
    Floor LowDonors (805978653669601375815730 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852695786) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1807 (z : Nat) :
    Floor LowDonors (1611957307339185285009970 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426347878) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1808 (z : Nat) :
    Floor LowDonors (4298552819571191546942002 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803594369) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1809 (z : Nat) :
    Floor LowDonors (50373665854415886702898 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338231) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1810 (z : Nat) :
    Floor LowDonors (170011122258654052895026 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058125) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1813 (z : Nat) :
    Floor LowDonors (33582443902941395510578 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431228) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1814 (z : Nat) :
    Floor LowDonors (1813451970758834134393138 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176348) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1817 (z : Nat) :
    Floor LowDonors (80688872478220931434546 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 267190643410618) (alpha := 676302730297344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1822 (z : Nat) :
    Floor LowDonors (134329775611775819539762 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724937) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1823 (z : Nat) :
    Floor LowDonors (170011122258683993969458 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4398199891533) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1826 (z : Nat) :
    Floor LowDonors (4080266934208432547548978 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066792541) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1830 (z : Nat) :
    Floor LowDonors (1074638204894402504791858 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607809) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1832 (z : Nat) :
    Floor LowDonors (95631256270510140199474 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047611) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1834 (z : Nat) :
    Floor LowDonors (85005561129342346911538 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522043) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1835 (z : Nat) :
    Floor LowDonors (453362992689825850194226 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522043) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1836 (z : Nat) :
    Floor LowDonors (1049451371967133780786 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13574691021) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1837 (z : Nat) :
    Floor LowDonors (53792581652159349016882 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095215) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1838 (z : Nat) :
    Floor LowDonors (537319102447175643081010 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1839 (z : Nat) :
    Floor LowDonors (113340748172451002228530 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1466066630510) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1840 (z : Nat) :
    Floor LowDonors (1813451970759217597515826 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918574178) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1844 (z : Nat) :
    Floor LowDonors (121033308717358565368114 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1466066630510) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1845 (z : Nat) :
    Floor LowDonors (50373665854422717862450 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823430) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1846 (z : Nat) :
    Floor LowDonors (3060200200656180078219826 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137523481) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1847 (z : Nat) :
    Floor LowDonors (3626903941518424463771698 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837148322) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1848 (z : Nat) :
    Floor LowDonors (1611957307341522082763314 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349812) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1849 (z : Nat) :
    Floor LowDonors (2904799409216604881888050 + 7352517087957208365268992 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_7858)
    .b41472_7858Path
    (r := Row314JointInterior.b41472_7858[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 150294736918506) (alpha := 380420285792256)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1852 (z : Nat) :
    Floor LowDonors (1360088978069419423768882 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449939) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1853 (z : Nat) :
    Floor LowDonors (537319102446396550976050 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449293) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1854 (z : Nat) :
    Floor LowDonors (28335187043097660246322 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176333) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1855 (z : Nat) :
    Floor LowDonors (2040133467103104481873714 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6755635033392588) (alpha := 17099604835172352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1856 (z : Nat) :
    Floor LowDonors (1611957307340725166872882 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293642) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1858 (z : Nat) :
    Floor LowDonors (3223914614683034761246258 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823430) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1861 (z : Nat) :
    Floor LowDonors (286893768811515164934706 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 549774986440) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1862 (z : Nat) :
    Floor LowDonors (805978653670758742903090 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349808) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1864 (z : Nat) :
    Floor LowDonors (113340748172450288764978 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410882) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1866 (z : Nat) :
    Floor LowDonors (7083796760778146353714 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522044) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1867 (z : Nat) :
    Floor LowDonors (80688872478238588684594 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133595321705337) (alpha := 338151365148672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1869 (z : Nat) :
    Floor LowDonors (1360088978069403752089906 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293724) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1870 (z : Nat) :
    Floor LowDonors (816974833842166300821298 + 2067895430987964852731904 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21135197379163) (alpha := 53496602689536)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1873 (z : Nat) :
    Floor LowDonors (765050050164039675369778 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19791899511901) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1874 (z : Nat) :
    Floor LowDonors (113340748172450430601522 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705440) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1875 (z : Nat) :
    Floor LowDonors (3060200200656161999512882 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275046932) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1876 (z : Nat) :
    Floor LowDonors (510033366776027001164338 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587243) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1877 (z : Nat) :
    Floor LowDonors (402989326835379372181810 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174903) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1879 (z : Nat) :
    Floor LowDonors (95631256270505610351154 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047607) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1881 (z : Nat) :
    Floor LowDonors (1360088978069718238906162 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132277) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1883 (z : Nat) :
    Floor LowDonors (9445062347706380732722 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215625) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1884 (z : Nat) :
    Floor LowDonors (2417935961012833465700914 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639525175) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1886 (z : Nat) :
    Floor LowDonors (268659551223648348567346 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450037) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1890 (z : Nat) :
    Floor LowDonors (2417935961012833548126514 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050350) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1891 (z : Nat) :
    Floor LowDonors (2178599556912948183900466 + 5514387815967906273951744 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 712508382428638) (alpha := 1803473947459584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1892 (z : Nat) :
    Floor LowDonors (4298552819577418425847858 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862484) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1893 (z : Nat) :
    Floor LowDonors (302241995126537364688690 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762365) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1894 (z : Nat) :
    Floor LowDonors (3223914614683069287158578 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646863) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1896 (z : Nat) :
    Floor LowDonors (67164887805897226717234 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724969) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1898 (z : Nat) :
    Floor LowDonors (3626903941518450736891954 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837148409) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1900 (z : Nat) :
    Floor LowDonors (2720177956138839099139378 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4503756688930653) (alpha := 11399736556781568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1904 (z : Nat) :
    Floor LowDonors (21251390282334604461106 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4398199891531) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1905 (z : Nat) :
    Floor LowDonors (9445062347704272199474 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 122172219208) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1906 (z : Nat) :
    Floor LowDonors (3060200200656190893306418 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410885) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1908 (z : Nat) :
    Floor LowDonors (2417935961012304763832626 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279049475) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1910 (z : Nat) :
    Floor LowDonors (3626903941518460006994482 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287109) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1912 (z : Nat) :
    Floor LowDonors (268659551223548257372210 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899746) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1914 (z : Nat) :
    Floor LowDonors (1611957307341283867963954 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174806) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1915 (z : Nat) :
    Floor LowDonors (56670374086216828883506 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176352) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1916 (z : Nat) :
    Floor LowDonors (402989326835320315993906 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676462) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1918 (z : Nat) :
    Floor LowDonors (906725985379475761435186 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821661) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1919 (z : Nat) :
    Floor LowDonors (1074638204894186715255346 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899741) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1920 (z : Nat) :
    Floor LowDonors (113340748172433614995762 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 733033315253) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1921 (z : Nat) :
    Floor LowDonors (67164887805886647912754 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862465) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1923 (z : Nat) :
    Floor LowDonors (3060200200655730237055282 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762214) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1925 (z : Nat) :
    Floor LowDonors (402989326835322447087922 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174808) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1927 (z : Nat) :
    Floor LowDonors (85005561129320376472114 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264525) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1929 (z : Nat) :
    Floor LowDonors (8395610975735356417330 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607805) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1931 (z : Nat) :
    Floor LowDonors (1208967980505891656159026 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279048612) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1932 (z : Nat) :
    Floor LowDonors (4080266934207378705125938 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697262) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1933 (z : Nat) :
    Floor LowDonors (906725985379418172950578 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459286457) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1934 (z : Nat) :
    Floor LowDonors (680044489034563729527346 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116210) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1937 (z : Nat) :
    Floor LowDonors (1074638204894125411308082 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899690) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1938 (z : Nat) :
    Floor LowDonors (85005561129321179717938 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1940 (z : Nat) :
    Floor LowDonors (3223914614682398743106098 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699092) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1942 (z : Nat) :
    Floor LowDonors (226681496344856479248946 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215613) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1943 (z : Nat) :
    Floor LowDonors (268659551223533670273586 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724923) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1944 (z : Nat) :
    Floor LowDonors (3060200200655530891544626 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550091778) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1946 (z : Nat) :
    Floor LowDonors (340022244517277267644210 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232405) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1947 (z : Nat) :
    Floor LowDonors (4080266934207335585832754 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26389199349195) (alpha := 66795331387392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1949 (z : Nat) :
    Floor LowDonors (3626903941517624456196658 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643207) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1952 (z : Nat) :
    Floor LowDonors (151120997563234390363954 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881068) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1953 (z : Nat) :
    Floor LowDonors (765050050163874873986866 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137522917) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1954 (z : Nat) :
    Floor LowDonors (805978653670583355347506 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174758) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1956 (z : Nat) :
    Floor LowDonors (3223914614682336949786930 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646844) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1957 (z : Nat) :
    Floor LowDonors (255016683387956961201970 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174300) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1958 (z : Nat) :
    Floor LowDonors (1020066733551828345852466 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174301) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1959 (z : Nat) :
    Floor LowDonors (95631256270483907765554 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095179) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1960 (z : Nat) :
    Floor LowDonors (2417935961011740117976882 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235132) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1743
end CollatzConjecture.R201ReceiptsInterior9
