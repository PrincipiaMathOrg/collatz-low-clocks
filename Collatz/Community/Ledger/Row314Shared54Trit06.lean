import Collatz.Community.Ledger.Row314Shared54Grants06B00
import Collatz.Community.Ledger.Row314Shared54Grants06B01
import Collatz.Community.Ledger.Row314Shared54Grants06B02
import Collatz.Community.Ledger.Row314Shared54Grants06B03
import Collatz.Community.Ledger.Row314Shared54Grants06B04
import Collatz.Community.Ledger.Row314Shared54Grants06B05
import Collatz.Community.Ledger.Row314Shared54Grants06B06
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_735_2187 : Span 735 2187 := trits (r:=735) (m:=2187) grant2246 grant2247 grant5599

theorem part_5838_6561 : Span 5838 6561 := trits (r:=5838) (m:=6561) grant2251 grant2249 grant2250

theorem part_1464_2187 : Span 1464 2187 := trits (r:=1464) (m:=2187) grant2252 grant2248 part_5838_6561

theorem part_6_729 : Span 6 729 := trits (r:=6) (m:=729) grant2245 part_735_2187 part_1464_2187

theorem part_978_19683 : Span 978 19683 := trits (r:=978) (m:=19683) grant2259 grant2260 grant2258

theorem part_978_6561 : Span 978 6561 := trits (r:=978) (m:=6561) part_978_19683 grant2261 grant5771

theorem part_3165_6561 : Span 3165 6561 := trits (r:=3165) (m:=6561) grant2256 grant2254 grant2255

theorem part_978_2187 : Span 978 2187 := trits (r:=978) (m:=2187) part_978_6561 part_3165_6561 grant2257

theorem part_249_729 : Span 249 729 := trits (r:=249) (m:=729) grant5504 part_978_2187 grant2253

theorem part_1221_6561 : Span 1221 6561 := trits (r:=1221) (m:=6561) grant2238 grant2239 grant2240

theorem part_3408_6561 : Span 3408 6561 := trits (r:=3408) (m:=6561) grant2242 grant2243 grant2241

theorem part_5595_6561 : Span 5595 6561 := trits (r:=5595) (m:=6561) grant2235 grant2236 grant2237

theorem part_1221_2187 : Span 1221 2187 := trits (r:=1221) (m:=2187) part_1221_6561 part_3408_6561 part_5595_6561

theorem part_492_729 : Span 492 729 := trits (r:=492) (m:=729) grant2234 part_1221_2187 grant2244

theorem part_6_243 : Span 6 243 := trits (r:=6) (m:=243) part_6_729 part_249_729 part_492_729

theorem part_816_2187 : Span 816 2187 := trits (r:=816) (m:=2187) grant2271 grant2272 grant2273

theorem part_1545_2187 : Span 1545 2187 := trits (r:=1545) (m:=2187) grant2269 grant5623 grant2268

theorem part_87_729 : Span 87 729 := trits (r:=87) (m:=729) grant2270 part_816_2187 part_1545_2187

theorem part_573_2187 : Span 573 2187 := trits (r:=573) (m:=2187) grant2266 grant2264 grant2265

theorem part_573_729 : Span 573 729 := trits (r:=573) (m:=729) part_573_2187 grant2267 grant2263

theorem part_87_243 : Span 87 243 := trits (r:=87) (m:=243) part_87_729 grant2262 part_573_729

theorem part_168_2187 : Span 168 2187 := trits (r:=168) (m:=2187) grant2276 grant2274 grant2275

theorem part_168_729 : Span 168 729 := trits (r:=168) (m:=729) part_168_2187 grant5502 grant2277

theorem part_168_243 : Span 168 243 := trits (r:=168) (m:=243) part_168_729 grant2278 grant2279

theorem part_6_81 : Span 6 81 := trits (r:=6) (m:=81) part_6_243 part_87_243 part_168_243

theorem part_1491_19683 : Span 1491 19683 := trits (r:=1491) (m:=19683) grant2143 grant2144 grant2142

theorem part_1491_6561 : Span 1491 6561 := trits (r:=1491) (m:=6561) part_1491_19683 grant2145 grant2141

theorem part_3678_6561 : Span 3678 6561 := trits (r:=3678) (m:=6561) grant2137 grant2138 grant2139

theorem part_1491_2187 : Span 1491 2187 := trits (r:=1491) (m:=2187) part_1491_6561 part_3678_6561 grant2140

theorem part_33_729 : Span 33 729 := trits (r:=33) (m:=729) grant2146 grant2136 part_1491_2187

theorem part_1005_19683 : Span 1005 19683 := trits (r:=1005) (m:=19683) grant2117 grant2118 grant2116

theorem part_7566_19683 : Span 7566 19683 := trits (r:=7566) (m:=19683) grant2112 grant2113 grant2114

theorem part_1005_6561 : Span 1005 6561 := trits (r:=1005) (m:=6561) part_1005_19683 part_7566_19683 grant2115

theorem part_11940_19683 : Span 11940 19683 := trits (r:=11940) (m:=19683) grant2107 grant2108 grant2109

theorem part_5379_6561 : Span 5379 6561 := trits (r:=5379) (m:=6561) grant2111 part_11940_19683 grant2110

theorem part_1005_2187 : Span 1005 2187 := trits (r:=1005) (m:=2187) part_1005_6561 grant2106 part_5379_6561

theorem part_276_729 : Span 276 729 := trits (r:=276) (m:=729) grant2105 part_1005_2187 grant2104

theorem part_2706_6561 : Span 2706 6561 := trits (r:=2706) (m:=6561) grant2133 grant2131 grant2132

theorem part_519_2187 : Span 519 2187 := trits (r:=519) (m:=2187) grant2135 part_2706_6561 grant2134

theorem part_16557_19683 : Span 16557 19683 := trits (r:=16557) (m:=19683) grant2129 grant2127 grant2128

theorem part_3435_6561 : Span 3435 6561 := trits (r:=3435) (m:=6561) grant2125 grant2126 part_16557_19683

theorem part_5622_19683 : Span 5622 19683 := trits (r:=5622) (m:=19683) grant2122 grant2123 grant2121

theorem part_5622_6561 : Span 5622 6561 := trits (r:=5622) (m:=6561) part_5622_19683 grant2119 grant2120

theorem part_1248_2187 : Span 1248 2187 := trits (r:=1248) (m:=2187) grant2124 part_3435_6561 part_5622_6561

theorem part_519_729 : Span 519 729 := trits (r:=519) (m:=729) part_519_2187 part_1248_2187 grant2130

theorem part_33_243 : Span 33 243 := trits (r:=33) (m:=243) part_33_729 part_276_729 part_519_729

theorem part_3030_6561 : Span 3030 6561 := trits (r:=3030) (m:=6561) grant2056 grant5830 grant2055

theorem part_5217_6561 : Span 5217 6561 := trits (r:=5217) (m:=6561) grant5867 grant2057 grant5739

theorem part_843_2187 : Span 843 2187 := trits (r:=843) (m:=2187) grant2054 part_3030_6561 part_5217_6561

theorem part_3759_6561 : Span 3759 6561 := trits (r:=3759) (m:=6561) grant2048 grant2049 grant2050

theorem part_1572_2187 : Span 1572 2187 := trits (r:=1572) (m:=2187) grant2052 part_3759_6561 grant2051

theorem part_114_729 : Span 114 729 := trits (r:=114) (m:=729) grant2053 part_843_2187 part_1572_2187

theorem part_11535_19683 : Span 11535 19683 := trits (r:=11535) (m:=19683) grant2036 grant2034 grant2035

theorem part_18096_19683 : Span 18096 19683 := trits (r:=18096) (m:=19683) grant2037 grant2038 grant2039

theorem part_4974_6561 : Span 4974 6561 := trits (r:=4974) (m:=6561) grant2033 part_11535_19683 part_18096_19683

theorem part_600_2187 : Span 600 2187 := trits (r:=600) (m:=2187) grant5639 grant5640 part_4974_6561

theorem part_3516_6561 : Span 3516 6561 := trits (r:=3516) (m:=6561) grant2041 grant2042 grant2043

theorem part_12264_19683 : Span 12264 19683 := trits (r:=12264) (m:=19683) grant2046 grant2047 grant2045

theorem part_5703_6561 : Span 5703 6561 := trits (r:=5703) (m:=6561) grant5745 part_12264_19683 grant2044

theorem part_1329_2187 : Span 1329 2187 := trits (r:=1329) (m:=2187) grant2040 part_3516_6561 part_5703_6561

theorem part_2058_6561 : Span 2058 6561 := trits (r:=2058) (m:=6561) grant2030 grant2031 grant2032

theorem part_4245_6561 : Span 4245 6561 := trits (r:=4245) (m:=6561) grant5412 grant5415 grant5413

theorem part_6432_6561 : Span 6432 6561 := trits (r:=6432) (m:=6561) grant2027 grant2028 grant2029

theorem part_2058_2187 : Span 2058 2187 := trits (r:=2058) (m:=2187) part_2058_6561 part_4245_6561 part_6432_6561

theorem part_600_729 : Span 600 729 := trits (r:=600) (m:=729) part_600_2187 part_1329_2187 part_2058_2187

theorem part_114_243 : Span 114 243 := trits (r:=114) (m:=243) part_114_729 grant5449 part_600_729

theorem part_2382_6561 : Span 2382 6561 := trits (r:=2382) (m:=6561) grant2103 grant2101 grant2102

theorem part_4569_19683 : Span 4569 19683 := trits (r:=4569) (m:=19683) grant2096 grant2097 grant2098

theorem part_17691_19683 : Span 17691 19683 := trits (r:=17691) (m:=19683) grant2093 grant2094 grant2095

theorem part_4569_6561 : Span 4569 6561 := trits (r:=4569) (m:=6561) part_4569_19683 grant2099 part_17691_19683

theorem part_195_2187 : Span 195 2187 := trits (r:=195) (m:=2187) grant2100 part_2382_6561 part_4569_6561

theorem part_3111_6561 : Span 3111 6561 := trits (r:=3111) (m:=6561) grant2087 grant2088 grant2086

theorem part_5298_6561 : Span 5298 6561 := trits (r:=5298) (m:=6561) grant2091 grant2089 grant2090

theorem part_924_2187 : Span 924 2187 := trits (r:=924) (m:=2187) grant5717 part_3111_6561 part_5298_6561

theorem part_195_729 : Span 195 729 := trits (r:=195) (m:=729) part_195_2187 part_924_2187 grant2092

theorem part_438_6561 : Span 438 6561 := trits (r:=438) (m:=6561) grant2060 grant2061 grant2059

theorem part_15747_19683 : Span 15747 19683 := trits (r:=15747) (m:=19683) grant2064 grant2065 grant2063

theorem part_2625_6561 : Span 2625 6561 := trits (r:=2625) (m:=6561) grant2066 grant2062 part_15747_19683

theorem part_438_2187 : Span 438 2187 := trits (r:=438) (m:=2187) part_438_6561 part_2625_6561 grant2067

theorem part_438_729 : Span 438 729 := trits (r:=438) (m:=729) part_438_2187 grant2068 grant2058

theorem part_5055_6561 : Span 5055 6561 := trits (r:=5055) (m:=6561) grant2081 grant2082 grant2083

theorem part_681_2187 : Span 681 2187 := trits (r:=681) (m:=2187) grant2084 grant2085 part_5055_6561

theorem part_1410_2187 : Span 1410 2187 := trits (r:=1410) (m:=2187) grant2069 grant2070 grant2071

theorem part_15261_19683 : Span 15261 19683 := trits (r:=15261) (m:=19683) grant2078 grant2079 grant2077

theorem part_2139_6561 : Span 2139 6561 := trits (r:=2139) (m:=6561) grant2075 grant2076 part_15261_19683

theorem part_6513_6561 : Span 6513 6561 := trits (r:=6513) (m:=6561) grant2072 grant2073 grant2074

theorem part_2139_2187 : Span 2139 2187 := trits (r:=2139) (m:=2187) part_2139_6561 grant2080 part_6513_6561

theorem part_681_729 : Span 681 729 := trits (r:=681) (m:=729) part_681_2187 part_1410_2187 part_2139_2187

theorem part_195_243 : Span 195 243 := trits (r:=195) (m:=243) part_195_729 part_438_729 part_681_729

theorem part_33_81 : Span 33 81 := trits (r:=33) (m:=81) part_33_243 part_114_243 part_195_243

theorem part_3705_6561 : Span 3705 6561 := trits (r:=3705) (m:=6561) grant2160 grant2158 grant2159

theorem part_5892_6561 : Span 5892 6561 := trits (r:=5892) (m:=6561) grant2161 grant2162 grant2163

theorem part_1518_2187 : Span 1518 2187 := trits (r:=1518) (m:=2187) grant2164 part_3705_6561 part_5892_6561

theorem part_60_729 : Span 60 729 := trits (r:=60) (m:=729) grant2165 grant2157 part_1518_2187

theorem part_303_6561 : Span 303 6561 := trits (r:=303) (m:=6561) grant2167 grant2168 grant2169

theorem part_15612_19683 : Span 15612 19683 := trits (r:=15612) (m:=19683) grant2171 grant2172 grant2170

theorem part_2490_6561 : Span 2490 6561 := trits (r:=2490) (m:=6561) grant2173 grant2174 part_15612_19683

theorem part_303_2187 : Span 303 2187 := trits (r:=303) (m:=2187) part_303_6561 part_2490_6561 grant2166

theorem part_7593_19683 : Span 7593 19683 := trits (r:=7593) (m:=19683) grant2183 grant2184 grant2185

theorem part_1032_6561 : Span 1032 6561 := trits (r:=1032) (m:=6561) grant2182 part_7593_19683 grant2181

theorem part_18528_19683 : Span 18528 19683 := trits (r:=18528) (m:=19683) grant2178 grant2176 grant2177

theorem part_5406_6561 : Span 5406 6561 := trits (r:=5406) (m:=6561) grant2179 grant2180 part_18528_19683

theorem part_1032_2187 : Span 1032 2187 := trits (r:=1032) (m:=2187) part_1032_6561 grant2175 part_5406_6561

theorem part_14883_19683 : Span 14883 19683 := trits (r:=14883) (m:=19683) grant2188 grant2189 grant2187

theorem part_1761_6561 : Span 1761 6561 := trits (r:=1761) (m:=6561) grant5811 grant2186 part_14883_19683

theorem part_3948_6561 : Span 3948 6561 := trits (r:=3948) (m:=6561) grant2191 grant2192 grant2190

theorem part_6135_19683 : Span 6135 19683 := trits (r:=6135) (m:=19683) grant2198 grant2199 grant2197

theorem part_19257_19683 : Span 19257 19683 := trits (r:=19257) (m:=19683) grant2195 grant2196 grant2194

theorem part_6135_6561 : Span 6135 6561 := trits (r:=6135) (m:=6561) part_6135_19683 grant2193 part_19257_19683

theorem part_1761_2187 : Span 1761 2187 := trits (r:=1761) (m:=2187) part_1761_6561 part_3948_6561 part_6135_6561

theorem part_303_729 : Span 303 729 := trits (r:=303) (m:=729) part_303_2187 part_1032_2187 part_1761_2187

theorem part_3462_6561 : Span 3462 6561 := trits (r:=3462) (m:=6561) grant2151 grant2149 grant2150

theorem part_1275_2187 : Span 1275 2187 := trits (r:=1275) (m:=2187) grant2148 part_3462_6561 grant2147

theorem part_4191_6561 : Span 4191 6561 := trits (r:=4191) (m:=6561) grant2152 grant2153 grant5856

theorem part_2004_2187 : Span 2004 2187 := trits (r:=2004) (m:=2187) grant2155 part_4191_6561 grant2154

theorem part_546_729 : Span 546 729 := trits (r:=546) (m:=729) grant2156 part_1275_2187 part_2004_2187

theorem part_60_243 : Span 60 243 := trits (r:=60) (m:=243) part_60_729 part_303_729 part_546_729

theorem part_141_729 : Span 141 729 := trits (r:=141) (m:=729) grant2208 grant2209 grant2210

theorem part_384_6561 : Span 384 6561 := trits (r:=384) (m:=6561) grant2202 grant2203 grant2204

theorem part_2571_6561 : Span 2571 6561 := trits (r:=2571) (m:=6561) grant2205 grant5767 grant5870

theorem part_384_2187 : Span 384 2187 := trits (r:=384) (m:=2187) part_384_6561 part_2571_6561 grant2206

theorem part_384_729 : Span 384 729 := trits (r:=384) (m:=729) part_384_2187 grant2200 grant2201

theorem part_141_243 : Span 141 243 := trits (r:=141) (m:=243) part_141_729 part_384_729 grant2207

theorem part_3867_19683 : Span 3867 19683 := trits (r:=3867) (m:=19683) grant2218 grant2219 grant2217

theorem part_10428_19683 : Span 10428 19683 := trits (r:=10428) (m:=19683) grant2222 grant2220 grant2221

theorem part_16989_19683 : Span 16989 19683 := trits (r:=16989) (m:=19683) grant2215 grant2216 grant2214

theorem part_3867_6561 : Span 3867 6561 := trits (r:=3867) (m:=6561) part_3867_19683 part_10428_19683 part_16989_19683

theorem part_1680_2187 : Span 1680 2187 := trits (r:=1680) (m:=2187) grant2213 part_3867_6561 grant2212

theorem part_222_729 : Span 222 729 := trits (r:=222) (m:=729) grant2223 grant2211 part_1680_2187

theorem part_1437_19683 : Span 1437 19683 := trits (r:=1437) (m:=19683) grant2227 grant2228 grant2229

theorem part_14559_19683 : Span 14559 19683 := trits (r:=14559) (m:=19683) grant2233 grant2231 grant2232

theorem part_1437_6561 : Span 1437 6561 := trits (r:=1437) (m:=6561) part_1437_19683 grant2230 part_14559_19683

theorem part_1437_2187 : Span 1437 2187 := trits (r:=1437) (m:=2187) part_1437_6561 grant2225 grant2226

theorem part_708_729 : Span 708 729 := trits (r:=708) (m:=729) grant2224 part_1437_2187 grant5485

theorem part_222_243 : Span 222 243 := trits (r:=222) (m:=243) part_222_729 grant5447 part_708_729

theorem part_60_81 : Span 60 81 := trits (r:=60) (m:=81) part_60_243 part_141_243 part_222_243

theorem part_6_27 : Span 6 27 := trits (r:=6) (m:=27) part_6_81 part_33_81 part_60_81

end CollatzConjecture.Row314Shared54Coupons
