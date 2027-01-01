import Collatz.Community.Ledger.Row314Shared54Grants00B00
import Collatz.Community.Ledger.Row314Shared54Grants00B01
import Collatz.Community.Ledger.Row314Shared54Grants00B02
import Collatz.Community.Ledger.Row314Shared54Grants00B03
import Collatz.Community.Ledger.Row314Shared54Grants00B04
import Collatz.Community.Ledger.Row314Shared54Grants00B05
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_729_6561 : Span 729 6561 := trits (r:=729) (m:=6561) grant2857 grant2855 grant2856

theorem part_2916_19683 : Span 2916 19683 := trits (r:=2916) (m:=19683) grant2859 grant2860 grant2858

theorem part_2916_6561 : Span 2916 6561 := trits (r:=2916) (m:=6561) part_2916_19683 grant2861 grant2862

theorem part_729_2187 : Span 729 2187 := trits (r:=729) (m:=2187) part_729_6561 part_2916_6561 grant2863

theorem part_1458_6561 : Span 1458 6561 := trits (r:=1458) (m:=6561) grant5790 grant2867 grant5983

theorem part_5832_6561 : Span 5832 6561 := trits (r:=5832) (m:=6561) grant2864 grant2865 grant2866

theorem part_1458_2187 : Span 1458 2187 := trits (r:=1458) (m:=2187) part_1458_6561 grant2868 part_5832_6561

theorem part_0_729 : Span 0 729 := trits (r:=0) (m:=729) grant2869 part_729_2187 part_1458_2187

theorem part_243_729 : Span 243 729 := trits (r:=243) (m:=729) grant2870 grant2871 grant2872

theorem part_0_243 : Span 0 243 := trits (r:=0) (m:=243) part_0_729 part_243_729 grant2854

theorem part_810_6561 : Span 810 6561 := trits (r:=810) (m:=6561) grant2897 grant2898 grant2896

theorem part_810_2187 : Span 810 2187 := trits (r:=810) (m:=2187) part_810_6561 grant2894 grant2895

theorem part_1539_19683 : Span 1539 19683 := trits (r:=1539) (m:=19683) grant2900 grant2901 grant2899

theorem part_14661_19683 : Span 14661 19683 := trits (r:=14661) (m:=19683) grant2903 grant2904 grant2905

theorem part_1539_6561 : Span 1539 6561 := trits (r:=1539) (m:=6561) part_1539_19683 grant2902 part_14661_19683

theorem part_3726_19683 : Span 3726 19683 := trits (r:=3726) (m:=19683) grant2909 grant2907 grant2908

theorem part_3726_6561 : Span 3726 6561 := trits (r:=3726) (m:=6561) part_3726_19683 grant2910 grant2906

theorem part_1539_2187 : Span 1539 2187 := trits (r:=1539) (m:=2187) part_1539_6561 part_3726_6561 grant2911

theorem part_81_729 : Span 81 729 := trits (r:=81) (m:=729) grant2893 part_810_2187 part_1539_2187

theorem part_1053_19683 : Span 1053 19683 := trits (r:=1053) (m:=19683) grant2876 grant2877 grant2875

theorem part_7614_19683 : Span 7614 19683 := trits (r:=7614) (m:=19683) grant2880 grant2878 grant2879

theorem part_1053_6561 : Span 1053 6561 := trits (r:=1053) (m:=6561) part_1053_19683 part_7614_19683 grant2874

theorem part_1053_2187 : Span 1053 2187 := trits (r:=1053) (m:=2187) part_1053_6561 grant2881 grant2873

theorem part_1782_2187 : Span 1782 2187 := trits (r:=1782) (m:=2187) grant2884 grant2882 grant2883

theorem part_324_729 : Span 324 729 := trits (r:=324) (m:=729) grant2885 part_1053_2187 part_1782_2187

theorem part_1296_2187 : Span 1296 2187 := trits (r:=1296) (m:=2187) grant2889 grant2887 grant2888

theorem part_2025_2187 : Span 2025 2187 := trits (r:=2025) (m:=2187) grant2890 grant2891 grant2892

theorem part_567_729 : Span 567 729 := trits (r:=567) (m:=729) grant2886 part_1296_2187 part_2025_2187

theorem part_81_243 : Span 81 243 := trits (r:=81) (m:=243) part_81_729 part_324_729 part_567_729

theorem part_162_729 : Span 162 729 := trits (r:=162) (m:=729) grant2849 grant2847 grant2848

theorem part_405_2187 : Span 405 2187 := trits (r:=405) (m:=2187) grant2851 grant2850 grant5684

theorem part_405_729 : Span 405 729 := trits (r:=405) (m:=729) part_405_2187 grant2852 grant2853

theorem part_5022_19683 : Span 5022 19683 := trits (r:=5022) (m:=19683) grant2843 grant2844 grant2845

theorem part_18144_19683 : Span 18144 19683 := trits (r:=18144) (m:=19683) grant2840 grant2841 grant2842

theorem part_5022_6561 : Span 5022 6561 := trits (r:=5022) (m:=6561) part_5022_19683 grant2846 part_18144_19683

theorem part_648_2187 : Span 648 2187 := trits (r:=648) (m:=2187) grant2838 grant2839 part_5022_6561

theorem part_648_729 : Span 648 729 := trits (r:=648) (m:=729) part_648_2187 grant2836 grant2837

theorem part_162_243 : Span 162 243 := trits (r:=162) (m:=243) part_162_729 part_405_729 part_648_729

theorem part_0_81 : Span 0 81 := trits (r:=0) (m:=81) part_0_243 part_81_243 part_162_243

theorem part_27_729 : Span 27 729 := trits (r:=27) (m:=729) grant2784 grant2782 grant2783

theorem part_513_2187 : Span 513 2187 := trits (r:=513) (m:=2187) grant2794 grant5615 grant2793

theorem part_5616_6561 : Span 5616 6561 := trits (r:=5616) (m:=6561) grant2798 grant2796 grant2797

theorem part_1242_2187 : Span 1242 2187 := trits (r:=1242) (m:=2187) grant2799 grant2795 part_5616_6561

theorem part_1971_19683 : Span 1971 19683 := trits (r:=1971) (m:=19683) grant2791 grant2789 grant2790

theorem part_15093_19683 : Span 15093 19683 := trits (r:=15093) (m:=19683) grant2788 grant2786 grant2787

theorem part_1971_6561 : Span 1971 6561 := trits (r:=1971) (m:=6561) part_1971_19683 grant5875 part_15093_19683

theorem part_1971_2187 : Span 1971 2187 := trits (r:=1971) (m:=2187) part_1971_6561 grant2792 grant5719

theorem part_513_729 : Span 513 729 := trits (r:=513) (m:=729) part_513_2187 part_1242_2187 part_1971_2187

theorem part_27_243 : Span 27 243 := trits (r:=27) (m:=243) part_27_729 grant2785 part_513_729

theorem part_7398_19683 : Span 7398 19683 := trits (r:=7398) (m:=19683) grant2811 grant2812 grant2813

theorem part_837_6561 : Span 837 6561 := trits (r:=837) (m:=6561) grant2810 part_7398_19683 grant2814

theorem part_3024_6561 : Span 3024 6561 := trits (r:=3024) (m:=6561) grant2808 grant2806 grant2807

theorem part_837_2187 : Span 837 2187 := trits (r:=837) (m:=2187) part_837_6561 part_3024_6561 grant2809

theorem part_8127_19683 : Span 8127 19683 := trits (r:=8127) (m:=19683) grant2815 grant2816 grant2817

theorem part_1566_6561 : Span 1566 6561 := trits (r:=1566) (m:=6561) grant2819 part_8127_19683 grant2818

theorem part_1566_2187 : Span 1566 2187 := trits (r:=1566) (m:=2187) part_1566_6561 grant2820 grant2821

theorem part_108_729 : Span 108 729 := trits (r:=108) (m:=729) grant2805 part_837_2187 part_1566_2187

theorem part_351_729 : Span 351 729 := trits (r:=351) (m:=729) grant2822 grant2823 grant5488

theorem part_594_2187 : Span 594 2187 := trits (r:=594) (m:=2187) grant2801 grant2802 grant2800

theorem part_594_729 : Span 594 729 := trits (r:=594) (m:=729) part_594_2187 grant2803 grant2804

theorem part_108_243 : Span 108 243 := trits (r:=108) (m:=243) part_108_729 part_351_729 part_594_729

theorem part_84024_177147 : Span 84024 177147 := trits (r:=84024) (m:=177147) grant5977 grant5978 grant5936

theorem part_143073_177147 : Span 143073 177147 := trits (r:=143073) (m:=177147) grant5979 grant5935 grant5980

theorem part_24975_59049 : Span 24975 59049 := trits (r:=24975) (m:=59049) grant5981 part_84024_177147 part_143073_177147

theorem part_5292_19683 : Span 5292 19683 := trits (r:=5292) (m:=19683) grant5439 part_24975_59049 grant5921

theorem part_11853_19683 : Span 11853 19683 := trits (r:=11853) (m:=19683) grant5924 grant5422 grant5435

theorem part_5292_6561 : Span 5292 6561 := trits (r:=5292) (m:=6561) part_5292_19683 part_11853_19683 grant5408

theorem part_918_2187 : Span 918 2187 := trits (r:=918) (m:=2187) grant5682 grant5554 part_5292_6561

theorem part_1647_2187 : Span 1647 2187 := trits (r:=1647) (m:=2187) grant2830 grant2831 grant5546

theorem part_189_729 : Span 189 729 := trits (r:=189) (m:=729) grant2832 part_918_2187 part_1647_2187

theorem part_1890_2187 : Span 1890 2187 := trits (r:=1890) (m:=2187) grant2827 grant2828 grant2826

theorem part_432_729 : Span 432 729 := trits (r:=432) (m:=729) grant2824 grant2825 part_1890_2187

theorem part_189_243 : Span 189 243 := trits (r:=189) (m:=243) part_189_729 part_432_729 grant2829

theorem part_27_81 : Span 27 81 := trits (r:=27) (m:=81) part_27_243 part_108_243 part_189_243

theorem part_783_2187 : Span 783 2187 := trits (r:=783) (m:=2187) grant5982 grant5345 grant5597

theorem part_54_729 : Span 54 729 := trits (r:=54) (m:=729) grant5344 part_783_2187 grant5343

theorem part_297_19683 : Span 297 19683 := trits (r:=297) (m:=19683) grant5364 grant5365 grant5363

theorem part_297_6561 : Span 297 6561 := trits (r:=297) (m:=6561) part_297_19683 grant5366 grant5367

theorem part_2484_6561 : Span 2484 6561 := trits (r:=2484) (m:=6561) grant5361 grant5359 grant5360

theorem part_297_2187 : Span 297 2187 := trits (r:=297) (m:=2187) part_297_6561 part_2484_6561 grant5362

theorem part_8316_19683 : Span 8316 19683 := trits (r:=8316) (m:=19683) grant5356 grant5357 grant5355

theorem part_1755_6561 : Span 1755 6561 := trits (r:=1755) (m:=6561) grant5845 part_8316_19683 grant5358

theorem part_3942_6561 : Span 3942 6561 := trits (r:=3942) (m:=6561) grant5349 grant5347 grant5348

theorem part_6129_19683 : Span 6129 19683 := trits (r:=6129) (m:=19683) grant5350 grant5351 grant5352

theorem part_6129_6561 : Span 6129 6561 := trits (r:=6129) (m:=6561) part_6129_19683 grant5353 grant5354

theorem part_1755_2187 : Span 1755 2187 := trits (r:=1755) (m:=2187) part_1755_6561 part_3942_6561 part_6129_6561

theorem part_297_729 : Span 297 729 := trits (r:=297) (m:=729) part_297_2187 grant5346 part_1755_2187

theorem part_1269_6561 : Span 1269 6561 := trits (r:=1269) (m:=6561) grant5341 grant5342 grant5340

theorem part_1269_2187 : Span 1269 2187 := trits (r:=1269) (m:=2187) part_1269_6561 grant5338 grant5339

theorem part_4185_19683 : Span 4185 19683 := trits (r:=4185) (m:=19683) grant5334 grant5335 grant5333

theorem part_4185_6561 : Span 4185 6561 := trits (r:=4185) (m:=6561) part_4185_19683 grant5336 grant5754

theorem part_6372_19683 : Span 6372 19683 := trits (r:=6372) (m:=19683) grant5327 grant5328 grant5329

theorem part_6372_6561 : Span 6372 6561 := trits (r:=6372) (m:=6561) part_6372_19683 grant5330 grant5331

theorem part_1998_2187 : Span 1998 2187 := trits (r:=1998) (m:=2187) grant5332 part_4185_6561 part_6372_6561

theorem part_540_729 : Span 540 729 := trits (r:=540) (m:=729) grant5337 part_1269_2187 part_1998_2187

theorem part_54_243 : Span 54 243 := trits (r:=54) (m:=243) part_54_729 part_297_729 part_540_729

theorem part_27108_59049 : Span 27108 59049 := trits (r:=27108) (m:=59049) grant5929 grant5932 grant5375

theorem part_7425_19683 : Span 7425 19683 := trits (r:=7425) (m:=19683) grant5374 part_27108_59049 grant5373

theorem part_864_6561 : Span 864 6561 := trits (r:=864) (m:=6561) grant5376 part_7425_19683 grant5802

theorem part_5238_19683 : Span 5238 19683 := trits (r:=5238) (m:=19683) grant5372 grant5370 grant5371

theorem part_5238_6561 : Span 5238 6561 := trits (r:=5238) (m:=6561) part_5238_19683 grant5369 grant5841

theorem part_864_2187 : Span 864 2187 := trits (r:=864) (m:=2187) part_864_6561 grant5368 part_5238_6561

theorem part_135_729 : Span 135 729 := trits (r:=135) (m:=729) grant5378 part_864_2187 grant5377

theorem part_135_243 : Span 135 243 := trits (r:=135) (m:=243) part_135_729 grant5275 grant2835

theorem part_216_243 : Span 216 243 := trits (r:=216) (m:=243) grant5276 grant2834 grant2833

theorem part_54_81 : Span 54 81 := trits (r:=54) (m:=81) part_54_243 part_135_243 part_216_243

theorem part_0_27 : Span 0 27 := trits (r:=0) (m:=27) part_0_81 part_27_81 part_54_81

end CollatzConjecture.Row314Shared54Coupons
