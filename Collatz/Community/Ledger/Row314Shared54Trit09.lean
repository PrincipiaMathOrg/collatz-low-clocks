import Collatz.Community.Ledger.Row314Shared54Grants09B00
import Collatz.Community.Ledger.Row314Shared54Grants09B01
import Collatz.Community.Ledger.Row314Shared54Grants09B02
import Collatz.Community.Ledger.Row314Shared54Grants09B03
import Collatz.Community.Ledger.Row314Shared54Grants09B04
import Collatz.Community.Ledger.Row314Shared54Grants09B05
import Collatz.Community.Ledger.Row314Shared54Grants09B06
import Collatz.Community.Ledger.Row314Shared54Grants09B07
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_2196_19683 : Span 2196 19683 := trits (r:=2196) (m:=19683) grant2946 grant2944 grant2945

theorem part_8757_19683 : Span 8757 19683 := trits (r:=8757) (m:=19683) grant2941 grant2942 grant2940

theorem part_2196_6561 : Span 2196 6561 := trits (r:=2196) (m:=6561) part_2196_19683 part_8757_19683 grant2943

theorem part_4383_19683 : Span 4383 19683 := trits (r:=4383) (m:=19683) grant2948 grant2949 grant2947

theorem part_4383_6561 : Span 4383 6561 := trits (r:=4383) (m:=6561) part_4383_19683 grant2950 grant2951

theorem part_9_2187 : Span 9 2187 := trits (r:=9) (m:=2187) grant2939 part_2196_6561 part_4383_6561

theorem part_1467_2187 : Span 1467 2187 := trits (r:=1467) (m:=2187) grant2936 grant2937 grant2938

theorem part_9_729 : Span 9 729 := trits (r:=9) (m:=729) part_9_2187 grant2935 part_1467_2187

theorem part_495_19683 : Span 495 19683 := trits (r:=495) (m:=19683) grant2926 grant2927 grant2925

theorem part_495_6561 : Span 495 6561 := trits (r:=495) (m:=6561) part_495_19683 grant2928 grant2929

theorem part_2682_6561 : Span 2682 6561 := trits (r:=2682) (m:=6561) grant2931 grant2932 grant2930

theorem part_4869_6561 : Span 4869 6561 := trits (r:=4869) (m:=6561) grant2934 grant2933 grant5852

theorem part_495_2187 : Span 495 2187 := trits (r:=495) (m:=2187) part_495_6561 part_2682_6561 part_4869_6561

theorem part_16533_19683 : Span 16533 19683 := trits (r:=16533) (m:=19683) grant2914 grant2915 grant2913

theorem part_3411_6561 : Span 3411 6561 := trits (r:=3411) (m:=6561) grant2912 grant5834 part_16533_19683

theorem part_1224_2187 : Span 1224 2187 := trits (r:=1224) (m:=2187) grant2917 part_3411_6561 grant2916

theorem part_1953_6561 : Span 1953 6561 := trits (r:=1953) (m:=6561) grant2918 grant2919 grant2920

theorem part_6327_6561 : Span 6327 6561 := trits (r:=6327) (m:=6561) grant2924 grant2922 grant2923

theorem part_1953_2187 : Span 1953 2187 := trits (r:=1953) (m:=2187) part_1953_6561 grant2921 part_6327_6561

theorem part_495_729 : Span 495 729 := trits (r:=495) (m:=729) part_495_2187 part_1224_2187 part_1953_2187

theorem part_9_243 : Span 9 243 := trits (r:=9) (m:=243) part_9_729 grant2952 part_495_729

theorem part_4707_6561 : Span 4707 6561 := trits (r:=4707) (m:=6561) grant2963 grant2964 grant2965

theorem part_333_2187 : Span 333 2187 := trits (r:=333) (m:=2187) grant2966 grant2967 part_4707_6561

theorem part_3249_19683 : Span 3249 19683 := trits (r:=3249) (m:=19683) grant2955 grant2956 grant2954

theorem part_16371_19683 : Span 16371 19683 := trits (r:=16371) (m:=19683) grant2958 grant2959 grant2960

theorem part_3249_6561 : Span 3249 6561 := trits (r:=3249) (m:=6561) part_3249_19683 grant2957 part_16371_19683

theorem part_1062_2187 : Span 1062 2187 := trits (r:=1062) (m:=2187) grant2953 part_3249_6561 grant2961

theorem part_333_729 : Span 333 729 := trits (r:=333) (m:=729) part_333_2187 part_1062_2187 grant2962

theorem part_90_243 : Span 90 243 := trits (r:=90) (m:=243) grant2969 part_333_729 grant2968

theorem part_171_729 : Span 171 729 := trits (r:=171) (m:=729) grant5496 grant5540 grant2970

theorem part_2601_6561 : Span 2601 6561 := trits (r:=2601) (m:=6561) grant2976 grant2977 grant2975

theorem part_4788_6561 : Span 4788 6561 := trits (r:=4788) (m:=6561) grant2971 grant2972 grant2973

theorem part_414_2187 : Span 414 2187 := trits (r:=414) (m:=2187) grant2974 part_2601_6561 part_4788_6561

theorem part_1872_2187 : Span 1872 2187 := trits (r:=1872) (m:=2187) grant2979 grant2980 grant2981

theorem part_414_729 : Span 414 729 := trits (r:=414) (m:=729) part_414_2187 grant2978 part_1872_2187

theorem part_15966_19683 : Span 15966 19683 := trits (r:=15966) (m:=19683) grant2989 grant2990 grant2991

theorem part_2844_6561 : Span 2844 6561 := trits (r:=2844) (m:=6561) grant2992 grant2993 part_15966_19683

theorem part_657_2187 : Span 657 2187 := trits (r:=657) (m:=2187) grant2995 part_2844_6561 grant2994

theorem part_1386_2187 : Span 1386 2187 := trits (r:=1386) (m:=2187) grant2996 grant2997 grant5685

theorem part_2115_6561 : Span 2115 6561 := trits (r:=2115) (m:=6561) grant2988 grant5764 grant2987

theorem part_4302_6561 : Span 4302 6561 := trits (r:=4302) (m:=6561) grant2983 grant2984 grant2982

theorem part_6489_6561 : Span 6489 6561 := trits (r:=6489) (m:=6561) grant2986 grant2985 grant5831

theorem part_2115_2187 : Span 2115 2187 := trits (r:=2115) (m:=2187) part_2115_6561 part_4302_6561 part_6489_6561

theorem part_657_729 : Span 657 729 := trits (r:=657) (m:=729) part_657_2187 part_1386_2187 part_2115_2187

theorem part_171_243 : Span 171 243 := trits (r:=171) (m:=243) part_171_729 part_414_729 part_657_729

theorem part_9_81 : Span 9 81 := trits (r:=9) (m:=81) part_9_243 part_90_243 part_171_243

theorem part_2223_6561 : Span 2223 6561 := trits (r:=2223) (m:=6561) grant3101 grant3102 grant3100

theorem part_36_2187 : Span 36 2187 := trits (r:=36) (m:=2187) grant3099 part_2223_6561 grant5585

theorem part_765_6561 : Span 765 6561 := trits (r:=765) (m:=6561) grant3107 grant3108 grant3106

theorem part_5139_6561 : Span 5139 6561 := trits (r:=5139) (m:=6561) grant3104 grant3105 grant3103

theorem part_765_2187 : Span 765 2187 := trits (r:=765) (m:=2187) part_765_6561 grant3109 part_5139_6561

theorem part_10242_19683 : Span 10242 19683 := trits (r:=10242) (m:=19683) grant3096 grant3097 grant3098

theorem part_16803_19683 : Span 16803 19683 := trits (r:=16803) (m:=19683) grant3095 grant3093 grant3094

theorem part_3681_6561 : Span 3681 6561 := trits (r:=3681) (m:=6561) grant5887 part_10242_19683 part_16803_19683

theorem part_1494_2187 : Span 1494 2187 := trits (r:=1494) (m:=2187) grant3092 part_3681_6561 grant5656

theorem part_36_729 : Span 36 729 := trits (r:=36) (m:=729) part_36_2187 part_765_2187 part_1494_2187

theorem part_2466_6561 : Span 2466 6561 := trits (r:=2466) (m:=6561) grant3055 grant5885 grant5884

theorem part_279_2187 : Span 279 2187 := trits (r:=279) (m:=2187) grant5593 part_2466_6561 grant3056

theorem part_5382_6561 : Span 5382 6561 := trits (r:=5382) (m:=6561) grant5855 grant3058 grant3059

theorem part_1008_2187 : Span 1008 2187 := trits (r:=1008) (m:=2187) grant3057 grant5692 part_5382_6561

theorem part_14859_19683 : Span 14859 19683 := trits (r:=14859) (m:=19683) grant3062 grant3063 grant3064

theorem part_1737_6561 : Span 1737 6561 := trits (r:=1737) (m:=6561) grant3065 grant3061 part_14859_19683

theorem part_3924_19683 : Span 3924 19683 := trits (r:=3924) (m:=19683) grant3068 grant3066 grant3067

theorem part_17046_19683 : Span 17046 19683 := trits (r:=17046) (m:=19683) grant3071 grant3072 grant3070

theorem part_3924_6561 : Span 3924 6561 := trits (r:=3924) (m:=6561) part_3924_19683 grant3069 part_17046_19683

theorem part_1737_2187 : Span 1737 2187 := trits (r:=1737) (m:=2187) part_1737_6561 part_3924_6561 grant3060

theorem part_279_729 : Span 279 729 := trits (r:=279) (m:=729) part_279_2187 part_1008_2187 part_1737_2187

theorem part_522_2187 : Span 522 2187 := trits (r:=522) (m:=2187) grant3084 grant3085 grant5720

theorem part_7812_19683 : Span 7812 19683 := trits (r:=7812) (m:=19683) grant3090 grant3088 grant3089

theorem part_1251_6561 : Span 1251 6561 := trits (r:=1251) (m:=6561) grant3087 part_7812_19683 grant3091

theorem part_1251_2187 : Span 1251 2187 := trits (r:=1251) (m:=2187) part_1251_6561 grant5589 grant3086

theorem part_1980_6561 : Span 1980 6561 := trits (r:=1980) (m:=6561) grant3075 grant3073 grant3074

theorem part_6354_19683 : Span 6354 19683 := trits (r:=6354) (m:=19683) grant3078 grant3079 grant3080

theorem part_12915_19683 : Span 12915 19683 := trits (r:=12915) (m:=19683) grant3082 grant3083 grant3081

theorem part_6354_6561 : Span 6354 6561 := trits (r:=6354) (m:=6561) part_6354_19683 part_12915_19683 grant3077

theorem part_1980_2187 : Span 1980 2187 := trits (r:=1980) (m:=2187) part_1980_6561 grant3076 part_6354_6561

theorem part_522_729 : Span 522 729 := trits (r:=522) (m:=729) part_522_2187 part_1251_2187 part_1980_2187

theorem part_36_243 : Span 36 243 := trits (r:=36) (m:=243) part_36_729 part_279_729 part_522_729

theorem part_117_6561 : Span 117 6561 := trits (r:=117) (m:=6561) grant3110 grant3111 grant3112

theorem part_117_2187 : Span 117 2187 := trits (r:=117) (m:=2187) part_117_6561 grant3113 grant3114

theorem part_3033_6561 : Span 3033 6561 := trits (r:=3033) (m:=6561) grant3117 grant3116 grant5730

theorem part_846_2187 : Span 846 2187 := trits (r:=846) (m:=2187) grant5618 part_3033_6561 grant3115

theorem part_3762_6561 : Span 3762 6561 := trits (r:=3762) (m:=6561) grant3118 grant3119 grant5904

theorem part_5949_6561 : Span 5949 6561 := trits (r:=5949) (m:=6561) grant3122 grant3120 grant3121

theorem part_1575_2187 : Span 1575 2187 := trits (r:=1575) (m:=2187) grant3123 part_3762_6561 part_5949_6561

theorem part_117_729 : Span 117 729 := trits (r:=117) (m:=729) part_117_2187 part_846_2187 part_1575_2187

theorem part_4005_19683 : Span 4005 19683 := trits (r:=4005) (m:=19683) grant3127 grant3128 grant3126

theorem part_4005_6561 : Span 4005 6561 := trits (r:=4005) (m:=6561) part_4005_19683 grant3129 grant3130

theorem part_1818_2187 : Span 1818 2187 := trits (r:=1818) (m:=2187) grant3125 part_4005_6561 grant3124

theorem part_360_729 : Span 360 729 := trits (r:=360) (m:=729) grant3131 grant3132 part_1818_2187

theorem part_117_243 : Span 117 243 := trits (r:=117) (m:=243) part_117_729 part_360_729 grant3133

theorem part_927_2187 : Span 927 2187 := trits (r:=927) (m:=2187) grant3052 grant3053 grant3054

theorem part_12591_19683 : Span 12591 19683 := trits (r:=12591) (m:=19683) grant3043 grant3044 grant3045

theorem part_19152_19683 : Span 19152 19683 := trits (r:=19152) (m:=19683) grant3047 grant3048 grant3046

theorem part_6030_6561 : Span 6030 6561 := trits (r:=6030) (m:=6561) grant3049 part_12591_19683 part_19152_19683

theorem part_1656_2187 : Span 1656 2187 := trits (r:=1656) (m:=2187) grant3050 grant3042 part_6030_6561

theorem part_198_729 : Span 198 729 := trits (r:=198) (m:=729) grant3051 part_927_2187 part_1656_2187

theorem part_13563_19683 : Span 13563 19683 := trits (r:=13563) (m:=19683) grant3002 grant3000 grant3001

theorem part_441_6561 : Span 441 6561 := trits (r:=441) (m:=6561) grant3003 grant2999 part_13563_19683

theorem part_15750_19683 : Span 15750 19683 := trits (r:=15750) (m:=19683) grant3006 grant3007 grant3008

theorem part_2628_6561 : Span 2628 6561 := trits (r:=2628) (m:=6561) grant3004 grant3005 part_15750_19683

theorem part_441_2187 : Span 441 2187 := trits (r:=441) (m:=2187) part_441_6561 part_2628_6561 grant2998

theorem part_14292_19683 : Span 14292 19683 := trits (r:=14292) (m:=19683) grant3018 grant3019 grant3017

theorem part_1170_6561 : Span 1170 6561 := trits (r:=1170) (m:=6561) grant3015 grant3016 part_14292_19683

theorem part_3357_6561 : Span 3357 6561 := trits (r:=3357) (m:=6561) grant3011 grant3009 grant3010

theorem part_5544_6561 : Span 5544 6561 := trits (r:=5544) (m:=6561) grant3012 grant3013 grant3014

theorem part_1170_2187 : Span 1170 2187 := trits (r:=1170) (m:=2187) part_1170_6561 part_3357_6561 part_5544_6561

theorem part_441_729 : Span 441 729 := trits (r:=441) (m:=729) part_441_2187 part_1170_2187 grant3020

theorem part_684_6561 : Span 684 6561 := trits (r:=684) (m:=6561) grant3039 grant3040 grant3038

theorem part_5058_6561 : Span 5058 6561 := trits (r:=5058) (m:=6561) grant3036 grant3037 grant3035

theorem part_684_2187 : Span 684 2187 := trits (r:=684) (m:=2187) part_684_6561 grant3034 part_5058_6561

theorem part_10890_19683 : Span 10890 19683 := trits (r:=10890) (m:=19683) grant3023 grant3024 grant3022

theorem part_17451_19683 : Span 17451 19683 := trits (r:=17451) (m:=19683) grant3027 grant3025 grant3026

theorem part_4329_6561 : Span 4329 6561 := trits (r:=4329) (m:=6561) grant3021 part_10890_19683 part_17451_19683

theorem part_6516_19683 : Span 6516 19683 := trits (r:=6516) (m:=19683) grant3030 grant3031 grant3029

theorem part_6516_6561 : Span 6516 6561 := trits (r:=6516) (m:=6561) part_6516_19683 grant3032 grant3028

theorem part_2142_2187 : Span 2142 2187 := trits (r:=2142) (m:=2187) grant3033 part_4329_6561 part_6516_6561

theorem part_684_729 : Span 684 729 := trits (r:=684) (m:=729) part_684_2187 grant3041 part_2142_2187

theorem part_198_243 : Span 198 243 := trits (r:=198) (m:=243) part_198_729 part_441_729 part_684_729

theorem part_36_81 : Span 36 81 := trits (r:=36) (m:=81) part_36_243 part_117_243 part_198_243

theorem part_63_729 : Span 63 729 := trits (r:=63) (m:=729) grant3186 grant5525 grant3185

theorem part_549_729 : Span 549 729 := trits (r:=549) (m:=729) grant3188 grant3189 grant3190

theorem part_63_243 : Span 63 243 := trits (r:=63) (m:=243) part_63_729 grant3187 part_549_729

theorem part_2331_6561 : Span 2331 6561 := trits (r:=2331) (m:=6561) grant3146 grant3147 grant3148

theorem part_144_2187 : Span 144 2187 := trits (r:=144) (m:=2187) grant3150 part_2331_6561 grant3149

theorem part_873_2187 : Span 873 2187 := trits (r:=873) (m:=2187) grant3143 grant3144 grant3142

theorem part_144_729 : Span 144 729 := trits (r:=144) (m:=729) part_144_2187 part_873_2187 grant3145

theorem part_1116_6561 : Span 1116 6561 := trits (r:=1116) (m:=6561) grant3138 grant3137 grant5908

theorem part_1116_2187 : Span 1116 2187 := trits (r:=1116) (m:=2187) part_1116_6561 grant3135 grant3136

theorem part_387_729 : Span 387 729 := trits (r:=387) (m:=729) grant3134 part_1116_2187 grant5509

theorem part_2088_2187 : Span 2088 2187 := trits (r:=2088) (m:=2187) grant3141 grant3140 grant5555

theorem part_630_729 : Span 630 729 := trits (r:=630) (m:=729) grant5526 grant3139 part_2088_2187

theorem part_144_243 : Span 144 243 := trits (r:=144) (m:=243) part_144_729 part_387_729 part_630_729

theorem part_225_2187 : Span 225 2187 := trits (r:=225) (m:=2187) grant5627 grant5664 grant3153

theorem part_3141_19683 : Span 3141 19683 := trits (r:=3141) (m:=19683) grant3157 grant3158 grant3156

theorem part_3141_6561 : Span 3141 6561 := trits (r:=3141) (m:=6561) part_3141_19683 grant3159 grant3155

theorem part_954_2187 : Span 954 2187 := trits (r:=954) (m:=2187) grant3154 part_3141_6561 grant3160

theorem part_1683_2187 : Span 1683 2187 := trits (r:=1683) (m:=2187) grant3152 grant5605 grant3151

theorem part_225_729 : Span 225 729 := trits (r:=225) (m:=729) part_225_2187 part_954_2187 part_1683_2187

theorem part_2655_6561 : Span 2655 6561 := trits (r:=2655) (m:=6561) grant3166 grant5891 grant3165

theorem part_468_2187 : Span 468 2187 := trits (r:=468) (m:=2187) grant3164 part_2655_6561 grant3167

theorem part_1926_2187 : Span 1926 2187 := trits (r:=1926) (m:=2187) grant3161 grant3162 grant3163

theorem part_468_729 : Span 468 729 := trits (r:=468) (m:=729) part_468_2187 grant5522 part_1926_2187

theorem part_2898_6561 : Span 2898 6561 := trits (r:=2898) (m:=6561) grant5805 grant3168 grant3169

theorem part_5085_6561 : Span 5085 6561 := trits (r:=5085) (m:=6561) grant3170 grant3171 grant3172

theorem part_711_2187 : Span 711 2187 := trits (r:=711) (m:=2187) grant5676 part_2898_6561 part_5085_6561

theorem part_3627_6561 : Span 3627 6561 := trits (r:=3627) (m:=6561) grant3173 grant3174 grant3175

theorem part_1440_2187 : Span 1440 2187 := trits (r:=1440) (m:=2187) grant5638 part_3627_6561 grant3176

theorem part_4356_19683 : Span 4356 19683 := trits (r:=4356) (m:=19683) grant3181 grant3182 grant3183

theorem part_4356_6561 : Span 4356 6561 := trits (r:=4356) (m:=6561) part_4356_19683 grant3184 grant3180

theorem part_6543_6561 : Span 6543 6561 := trits (r:=6543) (m:=6561) grant3177 grant3178 grant3179

theorem part_2169_2187 : Span 2169 2187 := trits (r:=2169) (m:=2187) grant5645 part_4356_6561 part_6543_6561

theorem part_711_729 : Span 711 729 := trits (r:=711) (m:=729) part_711_2187 part_1440_2187 part_2169_2187

theorem part_225_243 : Span 225 243 := trits (r:=225) (m:=243) part_225_729 part_468_729 part_711_729

theorem part_63_81 : Span 63 81 := trits (r:=63) (m:=81) part_63_243 part_144_243 part_225_243

theorem part_9_27 : Span 9 27 := trits (r:=9) (m:=27) part_9_81 part_36_81 part_63_81

end CollatzConjecture.Row314Shared54Coupons
