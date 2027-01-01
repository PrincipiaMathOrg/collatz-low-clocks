import Collatz.Community.Ledger.Row314Shared54Grants10B00
import Collatz.Community.Ledger.Row314Shared54Grants10B01
import Collatz.Community.Ledger.Row314Shared54Grants10B02
import Collatz.Community.Ledger.Row314Shared54Grants10B03
import Collatz.Community.Ledger.Row314Shared54Grants10B04
import Collatz.Community.Ledger.Row314Shared54Grants10B05
import Collatz.Community.Ledger.Row314Shared54Grants10B06
import Collatz.Community.Ledger.Row314Shared54Grants10B07
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_10_729 : Span 10 729 := trits (r:=10) (m:=729) grant5536 grant4614 grant4615

theorem part_253_2187 : Span 253 2187 := trits (r:=253) (m:=2187) grant4617 grant4618 grant4619

theorem part_253_729 : Span 253 729 := trits (r:=253) (m:=729) part_253_2187 grant4620 grant4616

theorem part_15805_19683 : Span 15805 19683 := trits (r:=15805) (m:=19683) grant4626 grant4627 grant4628

theorem part_2683_6561 : Span 2683 6561 := trits (r:=2683) (m:=6561) grant4624 grant4625 part_15805_19683

theorem part_4870_6561 : Span 4870 6561 := trits (r:=4870) (m:=6561) grant4623 grant5877 grant4622

theorem part_496_2187 : Span 496 2187 := trits (r:=496) (m:=2187) grant5567 part_2683_6561 part_4870_6561

theorem part_496_729 : Span 496 729 := trits (r:=496) (m:=729) part_496_2187 grant5464 grant4621

theorem part_10_243 : Span 10 243 := trits (r:=10) (m:=243) part_10_729 part_253_729 part_496_729

theorem part_577_2187 : Span 577 2187 := trits (r:=577) (m:=2187) grant4633 grant4634 grant4632

theorem part_2035_2187 : Span 2035 2187 := trits (r:=2035) (m:=2187) grant4630 grant4631 grant4629

theorem part_577_729 : Span 577 729 := trits (r:=577) (m:=729) part_577_2187 grant4635 part_2035_2187

theorem part_91_243 : Span 91 243 := trits (r:=91) (m:=243) grant5448 grant4636 part_577_729

theorem part_172_2187 : Span 172 2187 := trits (r:=172) (m:=2187) grant4650 grant4651 grant4652

theorem part_172_729 : Span 172 729 := trits (r:=172) (m:=729) part_172_2187 grant5473 grant4649

theorem part_17911_19683 : Span 17911 19683 := trits (r:=17911) (m:=19683) grant4640 grant4641 grant4642

theorem part_4789_6561 : Span 4789 6561 := trits (r:=4789) (m:=6561) grant4643 grant4639 part_17911_19683

theorem part_415_2187 : Span 415 2187 := trits (r:=415) (m:=2187) grant4644 grant4638 part_4789_6561

theorem part_415_729 : Span 415 729 := trits (r:=415) (m:=729) part_415_2187 grant4645 grant4637

theorem part_658_729 : Span 658 729 := trits (r:=658) (m:=729) grant4648 grant4646 grant4647

theorem part_172_243 : Span 172 243 := trits (r:=172) (m:=243) part_172_729 part_415_729 part_658_729

theorem part_10_81 : Span 10 81 := trits (r:=10) (m:=81) part_10_243 part_91_243 part_172_243

theorem part_280_6561 : Span 280 6561 := trits (r:=280) (m:=6561) grant4711 grant4709 grant4710

theorem part_2467_19683 : Span 2467 19683 := trits (r:=2467) (m:=19683) grant4714 grant4712 grant4713

theorem part_9028_19683 : Span 9028 19683 := trits (r:=9028) (m:=19683) grant4715 grant4716 grant4717

theorem part_15589_19683 : Span 15589 19683 := trits (r:=15589) (m:=19683) grant4719 grant4720 grant4718

theorem part_2467_6561 : Span 2467 6561 := trits (r:=2467) (m:=6561) part_2467_19683 part_9028_19683 part_15589_19683

theorem part_280_2187 : Span 280 2187 := trits (r:=280) (m:=2187) part_280_6561 part_2467_6561 grant5703

theorem part_1738_19683 : Span 1738 19683 := trits (r:=1738) (m:=19683) grant4737 grant4735 grant4736

theorem part_14860_19683 : Span 14860 19683 := trits (r:=14860) (m:=19683) grant4734 grant4732 grant4733

theorem part_1738_6561 : Span 1738 6561 := trits (r:=1738) (m:=6561) part_1738_19683 grant4738 part_14860_19683

theorem part_17047_19683 : Span 17047 19683 := trits (r:=17047) (m:=19683) grant4724 grant4725 grant4726

theorem part_3925_6561 : Span 3925 6561 := trits (r:=3925) (m:=6561) grant4722 grant4723 part_17047_19683

theorem part_12673_19683 : Span 12673 19683 := trits (r:=12673) (m:=19683) grant4729 grant4730 grant4731

theorem part_6112_6561 : Span 6112 6561 := trits (r:=6112) (m:=6561) grant4728 part_12673_19683 grant4727

theorem part_1738_2187 : Span 1738 2187 := trits (r:=1738) (m:=2187) part_1738_6561 part_3925_6561 part_6112_6561

theorem part_280_729 : Span 280 729 := trits (r:=280) (m:=729) part_280_2187 grant4721 part_1738_2187

theorem part_523_729 : Span 523 729 := trits (r:=523) (m:=729) grant4707 grant4705 grant4706

theorem part_37_243 : Span 37 243 := trits (r:=37) (m:=243) grant4708 part_280_729 part_523_729

theorem part_118_6561 : Span 118 6561 := trits (r:=118) (m:=6561) grant4775 grant4774 grant5770

theorem part_118_2187 : Span 118 2187 := trits (r:=118) (m:=2187) part_118_6561 grant4776 grant4773

theorem part_5221_6561 : Span 5221 6561 := trits (r:=5221) (m:=6561) grant4778 grant4779 grant4780

theorem part_847_2187 : Span 847 2187 := trits (r:=847) (m:=2187) grant5706 grant4777 part_5221_6561

theorem part_118_729 : Span 118 729 := trits (r:=118) (m:=729) part_118_2187 part_847_2187 grant5510

theorem part_361_6561 : Span 361 6561 := trits (r:=361) (m:=6561) grant4751 grant4752 grant4750

theorem part_17857_19683 : Span 17857 19683 := trits (r:=17857) (m:=19683) grant4747 grant4745 grant4746

theorem part_4735_6561 : Span 4735 6561 := trits (r:=4735) (m:=6561) grant4748 grant4749 part_17857_19683

theorem part_361_2187 : Span 361 2187 := trits (r:=361) (m:=2187) part_361_6561 grant5561 part_4735_6561

theorem part_14941_19683 : Span 14941 19683 := trits (r:=14941) (m:=19683) grant4741 grant4742 grant4740

theorem part_1819_6561 : Span 1819 6561 := trits (r:=1819) (m:=6561) grant4743 grant4744 part_14941_19683

theorem part_1819_2187 : Span 1819 2187 := trits (r:=1819) (m:=2187) part_1819_6561 grant5653 grant5634

theorem part_361_729 : Span 361 729 := trits (r:=361) (m:=729) part_361_2187 grant4739 part_1819_2187

theorem part_604_6561 : Span 604 6561 := trits (r:=604) (m:=6561) grant4755 grant4756 grant4754

theorem part_2791_6561 : Span 2791 6561 := trits (r:=2791) (m:=6561) grant4759 grant4757 grant4758

theorem part_604_2187 : Span 604 2187 := trits (r:=604) (m:=2187) part_604_6561 part_2791_6561 grant4753

theorem part_1333_6561 : Span 1333 6561 := trits (r:=1333) (m:=6561) grant4764 grant4762 grant4763

theorem part_1333_2187 : Span 1333 2187 := trits (r:=1333) (m:=2187) part_1333_6561 grant4760 grant4761

theorem part_2062_6561 : Span 2062 6561 := trits (r:=2062) (m:=6561) grant4766 grant5768 grant4765

theorem part_19558_19683 : Span 19558 19683 := trits (r:=19558) (m:=19683) grant4770 grant4771 grant4772

theorem part_6436_6561 : Span 6436 6561 := trits (r:=6436) (m:=6561) grant4768 grant4769 part_19558_19683

theorem part_2062_2187 : Span 2062 2187 := trits (r:=2062) (m:=2187) part_2062_6561 grant4767 part_6436_6561

theorem part_604_729 : Span 604 729 := trits (r:=604) (m:=729) part_604_2187 part_1333_2187 part_2062_2187

theorem part_118_243 : Span 118 243 := trits (r:=118) (m:=243) part_118_729 part_361_729 part_604_729

theorem part_2386_19683 : Span 2386 19683 := trits (r:=2386) (m:=19683) grant4684 grant4685 grant4686

theorem part_8947_19683 : Span 8947 19683 := trits (r:=8947) (m:=19683) grant4688 grant4689 grant4687

theorem part_15508_19683 : Span 15508 19683 := trits (r:=15508) (m:=19683) grant4692 grant4690 grant4691

theorem part_2386_6561 : Span 2386 6561 := trits (r:=2386) (m:=6561) part_2386_19683 part_8947_19683 part_15508_19683

theorem part_4573_19683 : Span 4573 19683 := trits (r:=4573) (m:=19683) grant4694 grant4695 grant4693

theorem part_4573_6561 : Span 4573 6561 := trits (r:=4573) (m:=6561) part_4573_19683 grant4696 grant5799

theorem part_199_2187 : Span 199 2187 := trits (r:=199) (m:=2187) grant4683 part_2386_6561 part_4573_6561

theorem part_928_19683 : Span 928 19683 := trits (r:=928) (m:=19683) grant4669 grant4670 grant4668

theorem part_7489_19683 : Span 7489 19683 := trits (r:=7489) (m:=19683) grant4673 grant4671 grant4672

theorem part_928_6561 : Span 928 6561 := trits (r:=928) (m:=6561) part_928_19683 part_7489_19683 grant4674

theorem part_3115_6561 : Span 3115 6561 := trits (r:=3115) (m:=6561) grant4666 grant4665 grant5821

theorem part_928_2187 : Span 928 2187 := trits (r:=928) (m:=2187) part_928_6561 part_3115_6561 grant4667

theorem part_1657_6561 : Span 1657 6561 := trits (r:=1657) (m:=6561) grant4677 grant4675 grant4676

theorem part_12592_19683 : Span 12592 19683 := trits (r:=12592) (m:=19683) grant4681 grant4682 grant4680

theorem part_6031_6561 : Span 6031 6561 := trits (r:=6031) (m:=6561) grant4679 part_12592_19683 grant4678

theorem part_1657_2187 : Span 1657 2187 := trits (r:=1657) (m:=2187) part_1657_6561 grant5578 part_6031_6561

theorem part_199_729 : Span 199 729 := trits (r:=199) (m:=729) part_199_2187 part_928_2187 part_1657_2187

theorem part_442_2187 : Span 442 2187 := trits (r:=442) (m:=2187) grant4698 grant5550 grant4697

theorem part_1171_2187 : Span 1171 2187 := trits (r:=1171) (m:=2187) grant4699 grant4700 grant4701

theorem part_1900_2187 : Span 1900 2187 := trits (r:=1900) (m:=2187) grant4703 grant4704 grant4702

theorem part_442_729 : Span 442 729 := trits (r:=442) (m:=729) part_442_2187 part_1171_2187 part_1900_2187

theorem part_18181_19683 : Span 18181 19683 := trits (r:=18181) (m:=19683) grant4662 grant4663 grant4664

theorem part_5059_6561 : Span 5059 6561 := trits (r:=5059) (m:=6561) grant5731 grant4661 part_18181_19683

theorem part_685_2187 : Span 685 2187 := trits (r:=685) (m:=2187) grant5588 grant4660 part_5059_6561

theorem part_16723_19683 : Span 16723 19683 := trits (r:=16723) (m:=19683) grant4655 grant4653 grant4654

theorem part_3601_6561 : Span 3601 6561 := trits (r:=3601) (m:=6561) grant5749 grant4656 part_16723_19683

theorem part_1414_2187 : Span 1414 2187 := trits (r:=1414) (m:=2187) grant4658 part_3601_6561 grant4657

theorem part_685_729 : Span 685 729 := trits (r:=685) (m:=729) part_685_2187 part_1414_2187 grant4659

theorem part_199_243 : Span 199 243 := trits (r:=199) (m:=243) part_199_729 part_442_729 part_685_729

theorem part_37_81 : Span 37 81 := trits (r:=37) (m:=81) part_37_243 part_118_243 part_199_243

theorem part_7354_19683 : Span 7354 19683 := trits (r:=7354) (m:=19683) grant4872 grant4870 grant4871

theorem part_793_6561 : Span 793 6561 := trits (r:=793) (m:=6561) grant4874 part_7354_19683 grant4873

theorem part_793_2187 : Span 793 2187 := trits (r:=793) (m:=2187) part_793_6561 grant4868 grant4869

theorem part_64_729 : Span 64 729 := trits (r:=64) (m:=729) grant4867 part_793_2187 grant4866

theorem part_95806_177147 : Span 95806 177147 := trits (r:=95806) (m:=177147) grant4861 grant4859 grant4860

theorem part_36757_59049 : Span 36757 59049 := trits (r:=36757) (m:=59049) grant4858 part_95806_177147 grant4862

theorem part_17074_19683 : Span 17074 19683 := trits (r:=17074) (m:=19683) grant4857 part_36757_59049 grant4856

theorem part_3952_6561 : Span 3952 6561 := trits (r:=3952) (m:=6561) grant4863 grant4855 part_17074_19683

theorem part_1765_2187 : Span 1765 2187 := trits (r:=1765) (m:=2187) grant4865 part_3952_6561 grant4864

theorem part_307_729 : Span 307 729 := trits (r:=307) (m:=729) grant5476 grant4854 part_1765_2187

theorem part_550_729 : Span 550 729 := trits (r:=550) (m:=729) grant5493 grant5490 grant5538

theorem part_64_243 : Span 64 243 := trits (r:=64) (m:=243) part_64_729 part_307_729 part_550_729

theorem part_145_729 : Span 145 729 := trits (r:=145) (m:=729) grant4782 grant4783 grant4784

theorem part_388_2187 : Span 388 2187 := trits (r:=388) (m:=2187) grant4802 grant4800 grant4801

theorem part_21529_59049 : Span 21529 59049 := trits (r:=21529) (m:=59049) grant4793 grant5995 grant4792

theorem part_1846_19683 : Span 1846 19683 := trits (r:=1846) (m:=19683) grant4795 part_21529_59049 grant4794

theorem part_14968_19683 : Span 14968 19683 := trits (r:=14968) (m:=19683) grant4798 grant4799 grant4797

theorem part_1846_6561 : Span 1846 6561 := trits (r:=1846) (m:=6561) part_1846_19683 grant4796 part_14968_19683

theorem part_4033_6561 : Span 4033 6561 := trits (r:=4033) (m:=6561) grant4787 grant4785 grant4786

theorem part_12781_19683 : Span 12781 19683 := trits (r:=12781) (m:=19683) grant4788 grant4789 grant4790

theorem part_6220_6561 : Span 6220 6561 := trits (r:=6220) (m:=6561) grant5880 part_12781_19683 grant4791

theorem part_1846_2187 : Span 1846 2187 := trits (r:=1846) (m:=2187) part_1846_6561 part_4033_6561 part_6220_6561

theorem part_388_729 : Span 388 729 := trits (r:=388) (m:=729) part_388_2187 grant4803 part_1846_2187

theorem part_145_243 : Span 145 243 := trits (r:=145) (m:=243) part_145_729 part_388_729 grant4781

theorem part_226_2187 : Span 226 2187 := trits (r:=226) (m:=2187) grant4847 grant4848 grant4849

theorem part_3142_6561 : Span 3142 6561 := trits (r:=3142) (m:=6561) grant5859 grant4852 grant4853

theorem part_955_2187 : Span 955 2187 := trits (r:=955) (m:=2187) grant4851 part_3142_6561 grant4850

theorem part_8245_19683 : Span 8245 19683 := trits (r:=8245) (m:=19683) grant4838 grant4836 grant4837

theorem part_14806_19683 : Span 14806 19683 := trits (r:=14806) (m:=19683) grant4833 grant4834 grant4832

theorem part_1684_6561 : Span 1684 6561 := trits (r:=1684) (m:=6561) grant4835 part_8245_19683 part_14806_19683

theorem part_3871_6561 : Span 3871 6561 := trits (r:=3871) (m:=6561) grant4841 grant4839 grant4840

theorem part_19180_19683 : Span 19180 19683 := trits (r:=19180) (m:=19683) grant4844 grant4845 grant4846

theorem part_6058_6561 : Span 6058 6561 := trits (r:=6058) (m:=6561) grant4842 grant4843 part_19180_19683

theorem part_1684_2187 : Span 1684 2187 := trits (r:=1684) (m:=2187) part_1684_6561 part_3871_6561 part_6058_6561

theorem part_226_729 : Span 226 729 := trits (r:=226) (m:=729) part_226_2187 part_955_2187 part_1684_2187

theorem part_7030_19683 : Span 7030 19683 := trits (r:=7030) (m:=19683) grant4806 grant4807 grant4808

theorem part_469_6561 : Span 469 6561 := trits (r:=469) (m:=6561) grant4805 part_7030_19683 grant4809

theorem part_469_2187 : Span 469 2187 := trits (r:=469) (m:=2187) part_469_6561 grant4804 grant5611

theorem part_1927_2187 : Span 1927 2187 := trits (r:=1927) (m:=2187) grant4812 grant4813 grant4811

theorem part_469_729 : Span 469 729 := trits (r:=469) (m:=729) part_469_2187 grant4810 part_1927_2187

theorem part_8002_19683 : Span 8002 19683 := trits (r:=8002) (m:=19683) grant4828 grant4826 grant4827

theorem part_14563_19683 : Span 14563 19683 := trits (r:=14563) (m:=19683) grant4823 grant4824 grant4822

theorem part_1441_6561 : Span 1441 6561 := trits (r:=1441) (m:=6561) grant4825 part_8002_19683 part_14563_19683

theorem part_3628_6561 : Span 3628 6561 := trits (r:=3628) (m:=6561) grant4831 grant4829 grant4830

theorem part_1441_2187 : Span 1441 2187 := trits (r:=1441) (m:=2187) part_1441_6561 part_3628_6561 grant4821

theorem part_2170_6561 : Span 2170 6561 := trits (r:=2170) (m:=6561) grant4814 grant4815 grant4816

theorem part_6544_6561 : Span 6544 6561 := trits (r:=6544) (m:=6561) grant4820 grant4818 grant4819

theorem part_2170_2187 : Span 2170 2187 := trits (r:=2170) (m:=2187) part_2170_6561 grant4817 part_6544_6561

theorem part_712_729 : Span 712 729 := trits (r:=712) (m:=729) grant5537 part_1441_2187 part_2170_2187

theorem part_226_243 : Span 226 243 := trits (r:=226) (m:=243) part_226_729 part_469_729 part_712_729

theorem part_64_81 : Span 64 81 := trits (r:=64) (m:=81) part_64_243 part_145_243 part_226_243

theorem part_10_27 : Span 10 27 := trits (r:=10) (m:=27) part_10_81 part_37_81 part_64_81

end CollatzConjecture.Row314Shared54Coupons
