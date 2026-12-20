import Collatz.Community.Ledger.PureLaterRankTransfer

namespace CollatzConjecture.PureLaterBoth192
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 30000
set_option maxRecDepth 80000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row0 : Paid 0 := certify 0 556 311 (by decide +kernel) (by decide +kernel)
private theorem row1 : Paid 1 := certify 1 623 280 (by decide +kernel) (by decide +kernel)
private theorem row2 : Paid 2 := certify 2 629 318 (by decide +kernel) (by decide +kernel)
private theorem row3 : Paid 3 := certify 3 641 328 (by decide +kernel) (by decide +kernel)
private theorem row4 : Paid 4 := certify 4 626 304 (by decide +kernel) (by decide +kernel)
private theorem row5 : Paid 5 := certify 5 748 313 (by decide +kernel) (by decide +kernel)
private theorem row6 : Paid 6 := certify 6 713 301 (by decide +kernel) (by decide +kernel)
private theorem row7 : Paid 7 := certify 7 755 335 (by decide +kernel) (by decide +kernel)
private theorem row8 : Paid 8 := certify 8 853 339 (by decide +kernel) (by decide +kernel)
private theorem row9 : Paid 9 := certify 9 822 329 (by decide +kernel) (by decide +kernel)
private theorem row10 : Paid 10 := certify 10 863 310 (by decide +kernel) (by decide +kernel)
private theorem row11 : Paid 11 := certify 11 825 299 (by decide +kernel) (by decide +kernel)
private theorem row12 : Paid 12 := certify 12 883 330 (by decide +kernel) (by decide +kernel)
private theorem row13 : Paid 13 := certify 13 863 316 (by decide +kernel) (by decide +kernel)
private theorem row14 : Paid 14 := certify 14 885 287 (by decide +kernel) (by decide +kernel)
private theorem row15 : Paid 15 := certify 15 891 314 (by decide +kernel) (by decide +kernel)
private theorem row16 : Paid 16 := certify 16 961 278 (by decide +kernel) (by decide +kernel)
private theorem row17 : Paid 17 := certify 17 947 321 (by decide +kernel) (by decide +kernel)
private theorem row18 : Paid 18 := certify 18 1036 327 (by decide +kernel) (by decide +kernel)
private theorem row19 : Paid 19 := certify 19 984 280 (by decide +kernel) (by decide +kernel)
private theorem row20 : Paid 20 := certify 20 960 337 (by decide +kernel) (by decide +kernel)
private theorem row21 : Paid 21 := certify 21 1060 302 (by decide +kernel) (by decide +kernel)
private theorem row22 : Paid 22 := certify 22 1000 304 (by decide +kernel) (by decide +kernel)
private theorem row23 : Paid 23 := certify 23 1067 342 (by decide +kernel) (by decide +kernel)
private theorem row24 : Paid 24 := certify 24 1022 313 (by decide +kernel) (by decide +kernel)
private theorem row25 : Paid 25 := certify 25 1085 298 (by decide +kernel) (by decide +kernel)
private theorem row26 : Paid 26 := certify 26 1180 304 (by decide +kernel) (by decide +kernel)
private theorem row27 : Paid 27 := certify 27 1144 343 (by decide +kernel) (by decide +kernel)
private theorem row28 : Paid 28 := certify 28 1247 317 (by decide +kernel) (by decide +kernel)
private theorem row29 : Paid 29 := certify 29 1197 341 (by decide +kernel) (by decide +kernel)
private theorem row30 : Paid 30 := certify 30 1292 326 (by decide +kernel) (by decide +kernel)
private theorem row31 : Paid 31 := certify 31 1252 374 (by decide +kernel) (by decide +kernel)
private theorem row32 : Paid 32 := certify 32 1314 281 (by decide +kernel) (by decide +kernel)
private theorem row33 : Paid 33 := certify 33 1478 295 (by decide +kernel) (by decide +kernel)
private theorem row34 : Paid 34 := certify 34 1432 318 (by decide +kernel) (by decide +kernel)
private theorem row35 : Paid 35 := certify 35 1390 342 (by decide +kernel) (by decide +kernel)
private theorem row36 : Paid 36 := certify 36 1485 293 (by decide +kernel) (by decide +kernel)
private theorem row37 : Paid 37 := certify 37 1548 333 (by decide +kernel) (by decide +kernel)
private theorem row38 : Paid 38 := certify 38 1494 291 (by decide +kernel) (by decide +kernel)
private theorem row39 : Paid 39 := certify 39 1456 307 (by decide +kernel) (by decide +kernel)
private theorem row40 : Paid 40 := certify 40 1458 338 (by decide +kernel) (by decide +kernel)
private theorem row41 : Paid 41 := certify 41 1462 326 (by decide +kernel) (by decide +kernel)
private theorem row42 : Paid 42 := certify 42 1632 345 (by decide +kernel) (by decide +kernel)
private theorem row43 : Paid 43 := certify 43 1600 307 (by decide +kernel) (by decide +kernel)
private theorem row44 : Paid 44 := certify 44 1601 329 (by decide +kernel) (by decide +kernel)
private theorem row45 : Paid 45 := certify 45 1560 283 (by decide +kernel) (by decide +kernel)
private theorem row46 : Paid 46 := certify 46 1606 364 (by decide +kernel) (by decide +kernel)
private theorem row47 : Paid 47 := certify 47 1699 333 (by decide +kernel) (by decide +kernel)
private theorem row48 : Paid 48 := certify 48 1755 307 (by decide +kernel) (by decide +kernel)
private theorem row49 : Paid 49 := certify 49 1712 322 (by decide +kernel) (by decide +kernel)
private theorem row50 : Paid 50 := certify 50 1662 331 (by decide +kernel) (by decide +kernel)
private theorem row51 : Paid 51 := certify 51 1763 365 (by decide +kernel) (by decide +kernel)
private theorem row52 : Paid 52 := certify 52 1709 343 (by decide +kernel) (by decide +kernel)
private theorem row53 : Paid 53 := certify 53 1919 320 (by decide +kernel) (by decide +kernel)
private theorem row54 : Paid 54 := certify 54 1878 350 (by decide +kernel) (by decide +kernel)
private theorem row55 : Paid 55 := certify 55 2037 330 (by decide +kernel) (by decide +kernel)
private theorem row56 : Paid 56 := certify 56 1992 339 (by decide +kernel) (by decide +kernel)
private theorem row57 : Paid 57 := certify 57 1960 325 (by decide +kernel) (by decide +kernel)
private theorem row58 : Paid 58 := certify 58 2045 288 (by decide +kernel) (by decide +kernel)
private theorem row59 : Paid 59 := certify 59 2012 348 (by decide +kernel) (by decide +kernel)
private theorem row60 : Paid 60 := certify 60 1980 373 (by decide +kernel) (by decide +kernel)
private theorem row61 : Paid 61 := certify 61 1935 321 (by decide +kernel) (by decide +kernel)
private theorem row62 : Paid 62 := certify 62 1989 336 (by decide +kernel) (by decide +kernel)
private theorem row63 : Paid 63 := certify 63 2023 301 (by decide +kernel) (by decide +kernel)
private theorem row64 : Paid 64 := certify 64 2078 312 (by decide +kernel) (by decide +kernel)
private theorem row65 : Paid 65 := certify 65 2245 353 (by decide +kernel) (by decide +kernel)
private theorem row66 : Paid 66 := certify 66 2210 333 (by decide +kernel) (by decide +kernel)
private theorem row67 : Paid 67 := certify 67 2160 322 (by decide +kernel) (by decide +kernel)
private theorem row68 : Paid 68 := certify 68 2244 319 (by decide +kernel) (by decide +kernel)
private theorem row69 : Paid 69 := certify 69 2191 276 (by decide +kernel) (by decide +kernel)
private theorem row70 : Paid 70 := certify 70 2327 353 (by decide +kernel) (by decide +kernel)
private theorem row71 : Paid 71 := certify 71 2280 324 (by decide +kernel) (by decide +kernel)
private theorem row72 : Paid 72 := certify 72 2244 338 (by decide +kernel) (by decide +kernel)
private theorem row73 : Paid 73 := certify 73 2315 345 (by decide +kernel) (by decide +kernel)
private theorem row74 : Paid 74 := certify 74 2287 383 (by decide +kernel) (by decide +kernel)
private theorem row75 : Paid 75 := certify 75 2254 354 (by decide +kernel) (by decide +kernel)
private theorem row76 : Paid 76 := certify 76 2336 316 (by decide +kernel) (by decide +kernel)
private theorem row77 : Paid 77 := certify 77 2388 353 (by decide +kernel) (by decide +kernel)
private theorem row78 : Paid 78 := certify 78 2343 318 (by decide +kernel) (by decide +kernel)
private theorem row79 : Paid 79 := certify 79 2366 299 (by decide +kernel) (by decide +kernel)
private theorem row80 : Paid 80 := certify 80 2325 339 (by decide +kernel) (by decide +kernel)
private theorem row81 : Paid 81 := certify 81 2484 362 (by decide +kernel) (by decide +kernel)
private theorem row82 : Paid 82 := certify 82 2444 351 (by decide +kernel) (by decide +kernel)
private theorem row83 : Paid 83 := certify 83 2454 309 (by decide +kernel) (by decide +kernel)
private theorem row84 : Paid 84 := certify 84 2529 340 (by decide +kernel) (by decide +kernel)
private theorem row85 : Paid 85 := certify 85 2496 302 (by decide +kernel) (by decide +kernel)
private theorem row86 : Paid 86 := certify 86 2627 340 (by decide +kernel) (by decide +kernel)
private theorem row87 : Paid 87 := certify 87 2538 305 (by decide +kernel) (by decide +kernel)
private theorem row88 : Paid 88 := certify 88 2503 311 (by decide +kernel) (by decide +kernel)
private theorem row89 : Paid 89 := certify 89 2562 316 (by decide +kernel) (by decide +kernel)
private theorem row90 : Paid 90 := certify 90 2692 344 (by decide +kernel) (by decide +kernel)
private theorem row91 : Paid 91 := certify 91 2644 349 (by decide +kernel) (by decide +kernel)
private theorem row92 : Paid 92 := certify 92 2749 348 (by decide +kernel) (by decide +kernel)
private theorem row93 : Paid 93 := certify 93 2789 369 (by decide +kernel) (by decide +kernel)
private theorem row94 : Paid 94 := certify 94 2880 335 (by decide +kernel) (by decide +kernel)
private theorem row95 : Paid 95 := certify 95 2845 355 (by decide +kernel) (by decide +kernel)
private theorem row96 : Paid 96 := certify 96 2898 303 (by decide +kernel) (by decide +kernel)
private theorem row97 : Paid 97 := certify 97 2849 342 (by decide +kernel) (by decide +kernel)
private theorem row98 : Paid 98 := certify 98 2862 352 (by decide +kernel) (by decide +kernel)
private theorem row99 : Paid 99 := certify 99 2810 360 (by decide +kernel) (by decide +kernel)
private theorem row100 : Paid 100 := certify 100 2961 325 (by decide +kernel) (by decide +kernel)
private theorem row101 : Paid 101 := certify 101 2919 329 (by decide +kernel) (by decide +kernel)
private theorem row102 : Paid 102 := certify 102 2924 345 (by decide +kernel) (by decide +kernel)
private theorem row103 : Paid 103 := certify 103 2879 335 (by decide +kernel) (by decide +kernel)
private theorem row104 : Paid 104 := certify 104 3092 345 (by decide +kernel) (by decide +kernel)
private theorem row105 : Paid 105 := certify 105 3048 355 (by decide +kernel) (by decide +kernel)
private theorem row106 : Paid 106 := certify 106 3161 352 (by decide +kernel) (by decide +kernel)
private theorem row107 : Paid 107 := certify 107 3114 350 (by decide +kernel) (by decide +kernel)
private theorem row108 : Paid 108 := certify 108 3077 311 (by decide +kernel) (by decide +kernel)
private theorem row109 : Paid 109 := certify 109 3128 360 (by decide +kernel) (by decide +kernel)
private theorem row110 : Paid 110 := certify 110 3089 377 (by decide +kernel) (by decide +kernel)
private theorem row111 : Paid 111 := certify 111 3052 340 (by decide +kernel) (by decide +kernel)
private theorem row112 : Paid 112 := certify 112 3146 371 (by decide +kernel) (by decide +kernel)
private theorem row113 : Paid 113 := certify 113 3111 365 (by decide +kernel) (by decide +kernel)
private theorem row114 : Paid 114 := certify 114 3353 347 (by decide +kernel) (by decide +kernel)
private theorem row115 : Paid 115 := certify 115 3321 305 (by decide +kernel) (by decide +kernel)
private theorem row116 : Paid 116 := certify 116 3288 368 (by decide +kernel) (by decide +kernel)
private theorem row117 : Paid 117 := certify 117 3246 362 (by decide +kernel) (by decide +kernel)
private theorem row118 : Paid 118 := certify 118 3209 364 (by decide +kernel) (by decide +kernel)
private theorem row119 : Paid 119 := certify 119 3372 350 (by decide +kernel) (by decide +kernel)
private theorem row120 : Paid 120 := certify 120 3325 370 (by decide +kernel) (by decide +kernel)
private theorem row121 : Paid 121 := certify 121 3396 348 (by decide +kernel) (by decide +kernel)
private theorem row122 : Paid 122 := certify 122 3350 365 (by decide +kernel) (by decide +kernel)
private theorem row123 : Paid 123 := certify 123 3309 352 (by decide +kernel) (by decide +kernel)
private theorem row124 : Paid 124 := certify 124 3511 361 (by decide +kernel) (by decide +kernel)
private theorem row125 : Paid 125 := certify 125 3473 375 (by decide +kernel) (by decide +kernel)
private theorem row126 : Paid 126 := certify 126 3428 324 (by decide +kernel) (by decide +kernel)
private theorem row127 : Paid 127 := certify 127 3637 330 (by decide +kernel) (by decide +kernel)
private theorem row128 : Paid 128 := certify 128 3604 370 (by decide +kernel) (by decide +kernel)
private theorem row129 : Paid 129 := certify 129 3774 342 (by decide +kernel) (by decide +kernel)
private theorem row130 : Paid 130 := certify 130 3543 341 (by decide +kernel) (by decide +kernel)
private theorem row131 : Paid 131 := certify 131 3702 364 (by decide +kernel) (by decide +kernel)
private theorem row132 : Paid 132 := certify 132 3674 380 (by decide +kernel) (by decide +kernel)
private theorem row133 : Paid 133 := certify 133 3489 369 (by decide +kernel) (by decide +kernel)
private theorem row134 : Paid 134 := certify 134 3601 346 (by decide +kernel) (by decide +kernel)
private theorem row135 : Paid 135 := certify 135 3749 361 (by decide +kernel) (by decide +kernel)
private theorem row136 : Paid 136 := certify 136 3705 300 (by decide +kernel) (by decide +kernel)
private theorem row137 : Paid 137 := certify 137 3689 322 (by decide +kernel) (by decide +kernel)
private theorem row138 : Paid 138 := certify 138 3892 354 (by decide +kernel) (by decide +kernel)
private theorem row139 : Paid 139 := certify 139 3786 377 (by decide +kernel) (by decide +kernel)
private theorem row140 : Paid 140 := certify 140 3756 355 (by decide +kernel) (by decide +kernel)
private theorem row141 : Paid 141 := certify 141 3960 395 (by decide +kernel) (by decide +kernel)
private theorem row142 : Paid 142 := certify 142 3925 340 (by decide +kernel) (by decide +kernel)
private theorem row143 : Paid 143 := certify 143 3889 372 (by decide +kernel) (by decide +kernel)
private theorem row144 : Paid 144 := certify 144 3854 332 (by decide +kernel) (by decide +kernel)
private theorem row145 : Paid 145 := certify 145 3816 333 (by decide +kernel) (by decide +kernel)
private theorem row146 : Paid 146 := certify 146 4068 376 (by decide +kernel) (by decide +kernel)
private theorem row147 : Paid 147 := certify 147 4042 335 (by decide +kernel) (by decide +kernel)
private theorem row148 : Paid 148 := certify 148 4017 338 (by decide +kernel) (by decide +kernel)
private theorem row149 : Paid 149 := certify 149 4024 305 (by decide +kernel) (by decide +kernel)
private theorem row150 : Paid 150 := certify 150 4082 389 (by decide +kernel) (by decide +kernel)
private theorem row151 : Paid 151 := certify 151 4038 357 (by decide +kernel) (by decide +kernel)
private theorem row152 : Paid 152 := certify 152 3993 418 (by decide +kernel) (by decide +kernel)
private theorem row153 : Paid 153 := certify 153 4011 379 (by decide +kernel) (by decide +kernel)
private theorem row154 : Paid 154 := certify 154 3977 358 (by decide +kernel) (by decide +kernel)
private theorem row155 : Paid 155 := certify 155 4161 364 (by decide +kernel) (by decide +kernel)
private theorem row156 : Paid 156 := certify 156 4121 334 (by decide +kernel) (by decide +kernel)
private theorem row157 : Paid 157 := certify 157 4435 319 (by decide +kernel) (by decide +kernel)
private theorem row158 : Paid 158 := certify 158 4202 346 (by decide +kernel) (by decide +kernel)
private theorem row159 : Paid 159 := certify 159 4166 356 (by decide +kernel) (by decide +kernel)
private theorem row160 : Paid 160 := certify 160 4495 323 (by decide +kernel) (by decide +kernel)
private theorem row161 : Paid 161 := certify 161 4457 350 (by decide +kernel) (by decide +kernel)
private theorem row162 : Paid 162 := certify 162 4499 334 (by decide +kernel) (by decide +kernel)
private theorem row163 : Paid 163 := certify 163 4434 389 (by decide +kernel) (by decide +kernel)
private theorem row164 : Paid 164 := certify 164 4385 366 (by decide +kernel) (by decide +kernel)
private theorem row165 : Paid 165 := certify 165 4453 348 (by decide +kernel) (by decide +kernel)
private theorem row166 : Paid 166 := certify 166 4678 347 (by decide +kernel) (by decide +kernel)
private theorem row167 : Paid 167 := certify 167 4642 363 (by decide +kernel) (by decide +kernel)
private theorem row168 : Paid 168 := certify 168 4602 311 (by decide +kernel) (by decide +kernel)
private theorem row169 : Paid 169 := certify 169 4546 352 (by decide +kernel) (by decide +kernel)
private theorem row170 : Paid 170 := certify 170 4658 364 (by decide +kernel) (by decide +kernel)
private theorem row171 : Paid 171 := certify 171 4606 362 (by decide +kernel) (by decide +kernel)
private theorem row172 : Paid 172 := certify 172 4576 382 (by decide +kernel) (by decide +kernel)
private theorem row173 : Paid 173 := certify 173 4582 376 (by decide +kernel) (by decide +kernel)
private theorem row174 : Paid 174 := certify 174 4616 398 (by decide +kernel) (by decide +kernel)
private theorem row175 : Paid 175 := certify 175 4573 375 (by decide +kernel) (by decide +kernel)
private theorem row176 : Paid 176 := certify 176 4663 333 (by decide +kernel) (by decide +kernel)
private theorem row177 : Paid 177 := certify 177 4798 369 (by decide +kernel) (by decide +kernel)
private theorem row178 : Paid 178 := certify 178 4765 356 (by decide +kernel) (by decide +kernel)
private theorem row179 : Paid 179 := certify 179 4737 387 (by decide +kernel) (by decide +kernel)
private theorem row180 : Paid 180 := certify 180 4702 330 (by decide +kernel) (by decide +kernel)
private theorem row181 : Paid 181 := certify 181 4648 367 (by decide +kernel) (by decide +kernel)
private theorem row182 : Paid 182 := certify 182 4876 372 (by decide +kernel) (by decide +kernel)
private theorem row183 : Paid 183 := certify 183 4840 359 (by decide +kernel) (by decide +kernel)
private theorem row184 : Paid 184 := certify 184 4804 369 (by decide +kernel) (by decide +kernel)
private theorem row185 : Paid 185 := certify 185 4774 417 (by decide +kernel) (by decide +kernel)
private theorem row186 : Paid 186 := certify 186 4951 369 (by decide +kernel) (by decide +kernel)
private theorem row187 : Paid 187 := certify 187 5151 367 (by decide +kernel) (by decide +kernel)
private theorem row188 : Paid 188 := certify 188 5113 360 (by decide +kernel) (by decide +kernel)
private theorem row189 : Paid 189 := certify 189 5051 389 (by decide +kernel) (by decide +kernel)
private theorem row190 : Paid 190 := certify 190 5019 354 (by decide +kernel) (by decide +kernel)
private theorem row191 : Paid 191 := certify 191 4973 370 (by decide +kernel) (by decide +kernel)

private theorem bank0 (i : Fin 64) : Paid (0+i.val) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63

private theorem bank64 (i : Fin 64) : Paid (64+i.val) := by
  fin_cases i
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127

private theorem bank128 (i : Fin 64) : Paid (128+i.val) := by
  fin_cases i
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175
  · exact row176
  · exact row177
  · exact row178
  · exact row179
  · exact row180
  · exact row181
  · exact row182
  · exact row183
  · exact row184
  · exact row185
  · exact row186
  · exact row187
  · exact row188
  · exact row189
  · exact row190
  · exact row191

theorem certificates (t : ℕ) (hi : t<192) : Paid t := by
  by_cases h : t<64
  · simpa using bank0 ⟨t,h⟩
  by_cases m : t<128
  · have h := bank64 ⟨t-64, by omega⟩
    change Paid (64+(t-64)) at h
    rwa [Nat.add_sub_of_le (by omega : 64≤t)] at h
  have h := bank128 ⟨t-128, by omega⟩
  change Paid (128+(t-128)) at h
  rwa [Nat.add_sub_of_le (by omega : 128≤t)] at h

theorem pureComparison (t : ℕ) (hi : t<192) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  obtain ⟨lower, upper⟩ := certificates t hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms pureComparison
end CollatzConjecture.PureLaterBoth192
