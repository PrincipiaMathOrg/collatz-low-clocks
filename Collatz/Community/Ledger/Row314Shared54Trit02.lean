import Collatz.Community.Ledger.Row314Shared54Grants02B00
import Collatz.Community.Ledger.Row314Shared54Grants02B01
import Collatz.Community.Ledger.Row314Shared54Grants02B02
import Collatz.Community.Ledger.Row314Shared54Grants02B03
import Collatz.Community.Ledger.Row314Shared54Grants02B04
import Collatz.Community.Ledger.Row314Shared54Grants02B05
import Collatz.Community.Ledger.Row314Shared54Grants02B06
import Collatz.Community.Ledger.Row314Shared54Grants02B07
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_18956_19683 : Span 18956 19683 := trits (r:=18956) (m:=19683) grant684 grant682 grant683

theorem part_5834_6561 : Span 5834 6561 := trits (r:=5834) (m:=6561) grant685 grant686 part_18956_19683

theorem part_1460_2187 : Span 1460 2187 := trits (r:=1460) (m:=2187) grant680 grant681 part_5834_6561

theorem part_2_729 : Span 2 729 := trits (r:=2) (m:=729) grant5482 grant679 part_1460_2187

theorem part_4619_6561 : Span 4619 6561 := trits (r:=4619) (m:=6561) grant657 grant658 grant656

theorem part_245_2187 : Span 245 2187 := trits (r:=245) (m:=2187) grant659 grant655 part_4619_6561

theorem part_245_729 : Span 245 729 := trits (r:=245) (m:=729) part_245_2187 grant653 grant654

theorem part_13610_19683 : Span 13610 19683 := trits (r:=13610) (m:=19683) grant661 grant662 grant663

theorem part_488_6561 : Span 488 6561 := trits (r:=488) (m:=6561) grant664 grant665 part_13610_19683

theorem part_488_2187 : Span 488 2187 := trits (r:=488) (m:=2187) part_488_6561 grant666 grant660

theorem part_1217_19683 : Span 1217 19683 := trits (r:=1217) (m:=19683) grant677 grant675 grant676

theorem part_14339_19683 : Span 14339 19683 := trits (r:=14339) (m:=19683) grant674 grant672 grant673

theorem part_1217_6561 : Span 1217 6561 := trits (r:=1217) (m:=6561) part_1217_19683 grant671 part_14339_19683

theorem part_5591_6561 : Span 5591 6561 := trits (r:=5591) (m:=6561) grant670 grant668 grant669

theorem part_1217_2187 : Span 1217 2187 := trits (r:=1217) (m:=2187) part_1217_6561 grant667 part_5591_6561

theorem part_488_729 : Span 488 729 := trits (r:=488) (m:=729) part_488_2187 part_1217_2187 grant678

theorem part_2_243 : Span 2 243 := trits (r:=2) (m:=243) part_2_729 part_245_729 part_488_729

theorem part_9560_19683 : Span 9560 19683 := trits (r:=9560) (m:=19683) grant689 grant687 grant688

theorem part_2999_6561 : Span 2999 6561 := trits (r:=2999) (m:=6561) grant691 part_9560_19683 grant690

theorem part_812_2187 : Span 812 2187 := trits (r:=812) (m:=2187) grant693 part_2999_6561 grant692

theorem part_1541_2187 : Span 1541 2187 := trits (r:=1541) (m:=2187) grant694 grant5688 grant695

theorem part_83_729 : Span 83 729 := trits (r:=83) (m:=729) grant696 part_812_2187 part_1541_2187

theorem part_326_2187 : Span 326 2187 := trits (r:=326) (m:=2187) grant699 grant697 grant698

theorem part_326_729 : Span 326 729 := trits (r:=326) (m:=729) part_326_2187 grant700 grant701

theorem part_2756_6561 : Span 2756 6561 := trits (r:=2756) (m:=6561) grant708 grant706 grant707

theorem part_569_2187 : Span 569 2187 := trits (r:=569) (m:=2187) grant705 part_2756_6561 grant709

theorem part_1298_19683 : Span 1298 19683 := trits (r:=1298) (m:=19683) grant5294 grant5295 grant5293

theorem part_14420_19683 : Span 14420 19683 := trits (r:=14420) (m:=19683) grant5291 grant5292 grant5290

theorem part_1298_6561 : Span 1298 6561 := trits (r:=1298) (m:=6561) part_1298_19683 grant5289 part_14420_19683

theorem part_38477_59049 : Span 38477 59049 := trits (r:=38477) (m:=59049) grant5939 grant5937 grant5938

theorem part_18794_19683 : Span 18794 19683 := trits (r:=18794) (m:=19683) grant5287 part_38477_59049 grant5286

theorem part_5672_6561 : Span 5672 6561 := trits (r:=5672) (m:=6561) grant5288 grant5285 part_18794_19683

theorem part_1298_2187 : Span 1298 2187 := trits (r:=1298) (m:=2187) part_1298_6561 grant5296 part_5672_6561

theorem part_2027_2187 : Span 2027 2187 := trits (r:=2027) (m:=2187) grant702 grant703 grant704

theorem part_569_729 : Span 569 729 := trits (r:=569) (m:=729) part_569_2187 part_1298_2187 part_2027_2187

theorem part_83_243 : Span 83 243 := trits (r:=83) (m:=243) part_83_729 part_326_729 part_569_729

theorem part_164_6561 : Span 164 6561 := trits (r:=164) (m:=6561) grant636 grant634 grant635

theorem part_164_2187 : Span 164 2187 := trits (r:=164) (m:=2187) part_164_6561 grant637 grant638

theorem part_1622_19683 : Span 1622 19683 := trits (r:=1622) (m:=19683) grant649 grant650 grant651

theorem part_14744_19683 : Span 14744 19683 := trits (r:=14744) (m:=19683) grant646 grant647 grant648

theorem part_1622_6561 : Span 1622 6561 := trits (r:=1622) (m:=6561) part_1622_19683 grant652 part_14744_19683

theorem part_12557_19683 : Span 12557 19683 := trits (r:=12557) (m:=19683) grant644 grant645 grant643

theorem part_5996_6561 : Span 5996 6561 := trits (r:=5996) (m:=6561) grant642 part_12557_19683 grant641

theorem part_1622_2187 : Span 1622 2187 := trits (r:=1622) (m:=2187) part_1622_6561 grant640 part_5996_6561

theorem part_164_729 : Span 164 729 := trits (r:=164) (m:=729) part_164_2187 grant639 part_1622_2187

theorem part_407_729 : Span 407 729 := trits (r:=407) (m:=729) grant614 grant612 grant613

theorem part_5024_6561 : Span 5024 6561 := trits (r:=5024) (m:=6561) grant617 grant618 grant619

theorem part_650_2187 : Span 650 2187 := trits (r:=650) (m:=2187) grant615 grant616 part_5024_6561

theorem part_3566_19683 : Span 3566 19683 := trits (r:=3566) (m:=19683) grant628 grant626 grant627

theorem part_16688_19683 : Span 16688 19683 := trits (r:=16688) (m:=19683) grant631 grant632 grant630

theorem part_3566_6561 : Span 3566 6561 := trits (r:=3566) (m:=6561) part_3566_19683 grant629 part_16688_19683

theorem part_5753_19683 : Span 5753 19683 := trits (r:=5753) (m:=19683) grant622 grant623 grant624

theorem part_5753_6561 : Span 5753 6561 := trits (r:=5753) (m:=6561) part_5753_19683 grant620 grant621

theorem part_1379_2187 : Span 1379 2187 := trits (r:=1379) (m:=2187) grant625 part_3566_6561 part_5753_6561

theorem part_650_729 : Span 650 729 := trits (r:=650) (m:=729) part_650_2187 part_1379_2187 grant633

theorem part_164_243 : Span 164 243 := trits (r:=164) (m:=243) part_164_729 part_407_729 part_650_729

theorem part_2_81 : Span 2 81 := trits (r:=2) (m:=81) part_2_243 part_83_243 part_164_243

theorem part_758_2187 : Span 758 2187 := trits (r:=758) (m:=2187) grant782 grant780 grant781

theorem part_1487_6561 : Span 1487 6561 := trits (r:=1487) (m:=6561) grant784 grant785 grant783

theorem part_3674_19683 : Span 3674 19683 := trits (r:=3674) (m:=19683) grant791 grant792 grant790

theorem part_10235_19683 : Span 10235 19683 := trits (r:=10235) (m:=19683) grant786 grant787 grant788

theorem part_3674_6561 : Span 3674 6561 := trits (r:=3674) (m:=6561) part_3674_19683 part_10235_19683 grant789

theorem part_1487_2187 : Span 1487 2187 := trits (r:=1487) (m:=2187) part_1487_6561 part_3674_6561 grant793

theorem part_29_729 : Span 29 729 := trits (r:=29) (m:=729) grant779 part_758_2187 part_1487_2187

theorem part_4646_6561 : Span 4646 6561 := trits (r:=4646) (m:=6561) grant799 grant800 grant801

theorem part_272_2187 : Span 272 2187 := trits (r:=272) (m:=2187) grant802 grant5610 part_4646_6561

theorem part_6104_6561 : Span 6104 6561 := trits (r:=6104) (m:=6561) grant795 grant796 grant797

theorem part_1730_2187 : Span 1730 2187 := trits (r:=1730) (m:=2187) grant798 grant794 part_6104_6561

theorem part_272_729 : Span 272 729 := trits (r:=272) (m:=729) part_272_2187 grant803 part_1730_2187

theorem part_29_243 : Span 29 243 := trits (r:=29) (m:=243) part_29_729 part_272_729 grant804

theorem part_2297_6561 : Span 2297 6561 := trits (r:=2297) (m:=6561) grant724 grant722 grant723

theorem part_4484_19683 : Span 4484 19683 := trits (r:=4484) (m:=19683) grant725 grant726 grant727

theorem part_4484_6561 : Span 4484 6561 := trits (r:=4484) (m:=6561) part_4484_19683 grant728 grant729

theorem part_110_2187 : Span 110 2187 := trits (r:=110) (m:=2187) grant721 part_2297_6561 part_4484_6561

theorem part_839_2187 : Span 839 2187 := trits (r:=839) (m:=2187) grant731 grant732 grant730

theorem part_5942_19683 : Span 5942 19683 := trits (r:=5942) (m:=19683) grant716 grant714 grant715

theorem part_12503_19683 : Span 12503 19683 := trits (r:=12503) (m:=19683) grant717 grant718 grant719

theorem part_5942_6561 : Span 5942 6561 := trits (r:=5942) (m:=6561) part_5942_19683 part_12503_19683 grant720

theorem part_1568_2187 : Span 1568 2187 := trits (r:=1568) (m:=2187) grant5614 grant713 part_5942_6561

theorem part_110_729 : Span 110 729 := trits (r:=110) (m:=729) part_110_2187 part_839_2187 part_1568_2187

theorem part_14933_19683 : Span 14933 19683 := trits (r:=14933) (m:=19683) grant5304 grant5305 grant5303

theorem part_1811_6561 : Span 1811 6561 := trits (r:=1811) (m:=6561) grant5302 grant5876 part_14933_19683

theorem part_19307_19683 : Span 19307 19683 := trits (r:=19307) (m:=19683) grant5300 grant5301 grant5299

theorem part_6185_6561 : Span 6185 6561 := trits (r:=6185) (m:=6561) grant5297 grant5298 part_19307_19683

theorem part_1811_2187 : Span 1811 2187 := trits (r:=1811) (m:=2187) part_1811_6561 grant5306 part_6185_6561

theorem part_353_729 : Span 353 729 := trits (r:=353) (m:=729) grant710 grant711 part_1811_2187

theorem part_110_243 : Span 110 243 := trits (r:=110) (m:=243) part_110_729 part_353_729 grant712

theorem part_920_19683 : Span 920 19683 := trits (r:=920) (m:=19683) grant738 grant739 grant737

theorem part_920_6561 : Span 920 6561 := trits (r:=920) (m:=6561) part_920_19683 grant735 grant736

theorem part_3107_19683 : Span 3107 19683 := trits (r:=3107) (m:=19683) grant740 grant741 grant742

theorem part_3107_6561 : Span 3107 6561 := trits (r:=3107) (m:=6561) part_3107_19683 grant743 grant744

theorem part_920_2187 : Span 920 2187 := trits (r:=920) (m:=2187) part_920_6561 part_3107_6561 grant734

theorem part_191_729 : Span 191 729 := trits (r:=191) (m:=729) grant733 part_920_2187 grant745

theorem part_5537_19683 : Span 5537 19683 := trits (r:=5537) (m:=19683) grant761 grant762 grant760

theorem part_5537_6561 : Span 5537 6561 := trits (r:=5537) (m:=6561) part_5537_19683 grant5748 grant759

theorem part_1163_2187 : Span 1163 2187 := trits (r:=1163) (m:=2187) grant763 grant758 part_5537_6561

theorem part_1892_6561 : Span 1892 6561 := trits (r:=1892) (m:=6561) grant747 grant748 grant749

theorem part_4079_19683 : Span 4079 19683 := trits (r:=4079) (m:=19683) grant753 grant751 grant752

theorem part_10640_19683 : Span 10640 19683 := trits (r:=10640) (m:=19683) grant754 grant755 grant756

theorem part_4079_6561 : Span 4079 6561 := trits (r:=4079) (m:=6561) part_4079_19683 part_10640_19683 grant750

theorem part_1892_2187 : Span 1892 2187 := trits (r:=1892) (m:=2187) part_1892_6561 part_4079_6561 grant746

theorem part_434_729 : Span 434 729 := trits (r:=434) (m:=729) grant757 part_1163_2187 part_1892_2187

theorem part_1406_6561 : Span 1406 6561 := trits (r:=1406) (m:=6561) grant765 grant766 grant5882

theorem part_1406_2187 : Span 1406 2187 := trits (r:=1406) (m:=2187) part_1406_6561 grant767 grant764

theorem part_15257_19683 : Span 15257 19683 := trits (r:=15257) (m:=19683) grant774 grant775 grant776

theorem part_2135_6561 : Span 2135 6561 := trits (r:=2135) (m:=6561) grant777 grant5881 part_15257_19683

theorem part_10883_19683 : Span 10883 19683 := trits (r:=10883) (m:=19683) grant770 grant771 grant772

theorem part_4322_6561 : Span 4322 6561 := trits (r:=4322) (m:=6561) grant769 part_10883_19683 grant768

theorem part_2135_2187 : Span 2135 2187 := trits (r:=2135) (m:=2187) part_2135_6561 part_4322_6561 grant773

theorem part_677_729 : Span 677 729 := trits (r:=677) (m:=729) grant778 part_1406_2187 part_2135_2187

theorem part_191_243 : Span 191 243 := trits (r:=191) (m:=243) part_191_729 part_434_729 part_677_729

theorem part_29_81 : Span 29 81 := trits (r:=29) (m:=81) part_29_243 part_110_243 part_191_243

theorem part_2324_19683 : Span 2324 19683 := trits (r:=2324) (m:=19683) grant593 grant591 grant592

theorem part_2324_6561 : Span 2324 6561 := trits (r:=2324) (m:=6561) part_2324_19683 grant594 grant590

theorem part_137_2187 : Span 137 2187 := trits (r:=137) (m:=2187) grant589 part_2324_6561 grant595

theorem part_137_729 : Span 137 729 := trits (r:=137) (m:=729) part_137_2187 grant5527 grant588

theorem part_380_6561 : Span 380 6561 := trits (r:=380) (m:=6561) grant603 grant601 grant602

theorem part_4754_6561 : Span 4754 6561 := trits (r:=4754) (m:=6561) grant600 grant598 grant599

theorem part_380_2187 : Span 380 2187 := trits (r:=380) (m:=2187) part_380_6561 grant604 part_4754_6561

theorem part_380_729 : Span 380 729 := trits (r:=380) (m:=729) part_380_2187 grant596 grant597

theorem part_2810_6561 : Span 2810 6561 := trits (r:=2810) (m:=6561) grant606 grant607 grant608

theorem part_623_2187 : Span 623 2187 := trits (r:=623) (m:=2187) grant605 part_2810_6561 grant609

theorem part_1352_2187 : Span 1352 2187 := trits (r:=1352) (m:=2187) grant611 grant5582 grant610

theorem part_623_729 : Span 623 729 := trits (r:=623) (m:=729) part_623_2187 part_1352_2187 grant5518

theorem part_137_243 : Span 137 243 := trits (r:=137) (m:=243) part_137_729 part_380_729 part_623_729

theorem part_947_6561 : Span 947 6561 := trits (r:=947) (m:=6561) grant572 grant573 grant5763

theorem part_9695_19683 : Span 9695 19683 := trits (r:=9695) (m:=19683) grant576 grant574 grant575

theorem part_3134_6561 : Span 3134 6561 := trits (r:=3134) (m:=6561) grant578 part_9695_19683 grant577

theorem part_18443_19683 : Span 18443 19683 := trits (r:=18443) (m:=19683) grant569 grant567 grant568

theorem part_5321_6561 : Span 5321 6561 := trits (r:=5321) (m:=6561) grant570 grant571 part_18443_19683

theorem part_947_2187 : Span 947 2187 := trits (r:=947) (m:=2187) part_947_6561 part_3134_6561 part_5321_6561

theorem part_3863_6561 : Span 3863 6561 := trits (r:=3863) (m:=6561) grant580 grant581 grant579

theorem part_19172_19683 : Span 19172 19683 := trits (r:=19172) (m:=19683) grant583 grant584 grant582

theorem part_6050_6561 : Span 6050 6561 := trits (r:=6050) (m:=6561) grant5860 grant5815 part_19172_19683

theorem part_1676_2187 : Span 1676 2187 := trits (r:=1676) (m:=2187) grant585 part_3863_6561 part_6050_6561

theorem part_218_729 : Span 218 729 := trits (r:=218) (m:=729) grant586 part_947_2187 part_1676_2187

theorem part_13583_19683 : Span 13583 19683 := trits (r:=13583) (m:=19683) grant562 grant560 grant561

theorem part_461_6561 : Span 461 6561 := trits (r:=461) (m:=6561) grant563 grant559 part_13583_19683

theorem part_461_2187 : Span 461 2187 := trits (r:=461) (m:=2187) part_461_6561 grant564 grant558

theorem part_1919_6561 : Span 1919 6561 := trits (r:=1919) (m:=6561) grant556 grant554 grant555

theorem part_6293_19683 : Span 6293 19683 := trits (r:=6293) (m:=19683) grant552 grant553 grant551

theorem part_6293_6561 : Span 6293 6561 := trits (r:=6293) (m:=6561) part_6293_19683 grant549 grant550

theorem part_1919_2187 : Span 1919 2187 := trits (r:=1919) (m:=2187) part_1919_6561 grant557 part_6293_6561

theorem part_461_729 : Span 461 729 := trits (r:=461) (m:=729) part_461_2187 grant565 part_1919_2187

theorem part_218_243 : Span 218 243 := trits (r:=218) (m:=243) part_218_729 part_461_729 grant566

theorem part_56_81 : Span 56 81 := trits (r:=56) (m:=81) grant587 part_137_243 part_218_243

theorem part_2_27 : Span 2 27 := trits (r:=2) (m:=27) part_2_81 part_29_81 part_56_81

end CollatzConjecture.Row314Shared54Coupons
