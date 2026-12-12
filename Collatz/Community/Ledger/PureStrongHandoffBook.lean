import Collatz.Community.Ledger.PurePackedSteps
import Collatz.Community.Ledger.PureCurrentIndices
import Collatz.Community.Ledger.HeightThreeCurrentWallet
namespace CollatzConjecture.PureStrongHandoff1
open PurePackedSteps
set_option exponentiation.threshold 65000
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private theorem row0 : strong 0 := of_test 0 556 311 (by decide +kernel)
private theorem row1 : strong 1 := of_test 1 623 280 (by decide +kernel)
private theorem row2 : strong 2 := of_test 2 629 318 (by decide +kernel)
private theorem row3 : strong 3 := of_test 3 641 328 (by decide +kernel)
private theorem row4 : strong 4 := of_test 4 626 304 (by decide +kernel)
private theorem row5 : strong 5 := of_test 5 748 313 (by decide +kernel)
private theorem row6 : strong 6 := of_test 6 713 301 (by decide +kernel)
private theorem row7 : strong 7 := of_test 7 755 335 (by decide +kernel)
private theorem row8 : strong 8 := of_test 8 853 339 (by decide +kernel)
private theorem row9 : strong 9 := of_test 9 822 329 (by decide +kernel)
private theorem row10 : strong 10 := of_test 10 863 310 (by decide +kernel)
private theorem row11 : strong 11 := of_test 11 825 299 (by decide +kernel)
private theorem row12 : strong 12 := of_test 12 883 330 (by decide +kernel)
private theorem row13 : strong 13 := of_test 13 863 316 (by decide +kernel)
private theorem row14 : strong 14 := of_test 14 885 287 (by decide +kernel)
private theorem row15 : strong 15 := of_test 15 891 314 (by decide +kernel)
private theorem row16 : strong 16 := of_test 16 961 278 (by decide +kernel)
private theorem row17 : strong 17 := of_test 17 947 321 (by decide +kernel)
private theorem row18 : strong 18 := of_test 18 1036 327 (by decide +kernel)
private theorem row19 : strong 19 := of_test 19 984 280 (by decide +kernel)
private theorem row20 : strong 20 := of_test 20 960 337 (by decide +kernel)
private theorem row21 : strong 21 := of_test 21 1060 302 (by decide +kernel)
private theorem row22 : strong 22 := of_test 22 1000 304 (by decide +kernel)
private theorem row23 : strong 23 := of_test 23 1067 342 (by decide +kernel)
private theorem row24 : strong 24 := of_test 24 1022 313 (by decide +kernel)
private theorem row25 : strong 25 := of_test 25 1085 298 (by decide +kernel)
private theorem row26 : strong 26 := of_test 26 1180 304 (by decide +kernel)
private theorem row27 : strong 27 := of_test 27 1144 343 (by decide +kernel)
private theorem row28 : strong 28 := of_test 28 1247 317 (by decide +kernel)
private theorem row29 : strong 29 := of_test 29 1197 341 (by decide +kernel)
private theorem row30 : strong 30 := of_test 30 1292 326 (by decide +kernel)
private theorem row31 : strong 31 := of_test 31 1252 374 (by decide +kernel)
private theorem row32 : strong 32 := of_test 32 1314 281 (by decide +kernel)
private theorem row33 : strong 33 := of_test 33 1478 295 (by decide +kernel)
private theorem row34 : strong 34 := of_test 34 1432 318 (by decide +kernel)
private theorem row35 : strong 35 := of_test 35 1390 342 (by decide +kernel)
private theorem row36 : strong 36 := of_test 36 1485 293 (by decide +kernel)
private theorem row37 : strong 37 := of_test 37 1548 333 (by decide +kernel)
private theorem row38 : strong 38 := of_test 38 1494 291 (by decide +kernel)
private theorem row39 : strong 39 := of_test 39 1456 307 (by decide +kernel)
private theorem row40 : strong 40 := of_test 40 1458 338 (by decide +kernel)
private theorem row41 : strong 41 := of_test 41 1462 326 (by decide +kernel)
private theorem row42 : strong 42 := of_test 42 1632 345 (by decide +kernel)
private theorem row43 : strong 43 := of_test 43 1600 307 (by decide +kernel)
private theorem row44 : strong 44 := of_test 44 1601 329 (by decide +kernel)
private theorem row45 : strong 45 := of_test 45 1560 283 (by decide +kernel)
private theorem row46 : strong 46 := of_test 46 1606 364 (by decide +kernel)
private theorem row47 : strong 47 := of_test 47 1699 333 (by decide +kernel)

theorem verified (v : Fin 48) : strong (0+v.val) := by
  fin_cases v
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
#print axioms verified
end CollatzConjecture.PureStrongHandoff1

namespace CollatzConjecture.PureStrongHandoff2
open PurePackedSteps
set_option exponentiation.threshold 65000
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private theorem row48 : strong 48 := of_test 48 1755 307 (by decide +kernel)
private theorem row49 : strong 49 := of_test 49 1712 322 (by decide +kernel)
private theorem row50 : strong 50 := of_test 50 1662 331 (by decide +kernel)
private theorem row51 : strong 51 := of_test 51 1763 365 (by decide +kernel)
private theorem row52 : strong 52 := of_test 52 1709 343 (by decide +kernel)
private theorem row53 : strong 53 := of_test 53 1919 320 (by decide +kernel)
private theorem row54 : strong 54 := of_test 54 1878 350 (by decide +kernel)
private theorem row55 : strong 55 := of_test 55 2037 330 (by decide +kernel)
private theorem row56 : strong 56 := of_test 56 1992 339 (by decide +kernel)
private theorem row57 : strong 57 := of_test 57 1960 325 (by decide +kernel)
private theorem row58 : strong 58 := of_test 58 2045 288 (by decide +kernel)
private theorem row59 : strong 59 := of_test 59 2012 348 (by decide +kernel)
private theorem row60 : strong 60 := of_test 60 1980 373 (by decide +kernel)
private theorem row61 : strong 61 := of_test 61 1935 321 (by decide +kernel)
private theorem row62 : strong 62 := of_test 62 1989 336 (by decide +kernel)
private theorem row63 : strong 63 := of_test 63 2023 301 (by decide +kernel)
private theorem row64 : strong 64 := of_test 64 2078 312 (by decide +kernel)
private theorem row65 : strong 65 := of_test 65 2245 353 (by decide +kernel)
private theorem row66 : strong 66 := of_test 66 2210 333 (by decide +kernel)
private theorem row67 : strong 67 := of_test 67 2160 322 (by decide +kernel)
private theorem row68 : strong 68 := of_test 68 2244 319 (by decide +kernel)
private theorem row69 : strong 69 := of_test 69 2191 276 (by decide +kernel)
private theorem row70 : strong 70 := of_test 70 2327 353 (by decide +kernel)
private theorem row71 : strong 71 := of_test 71 2280 324 (by decide +kernel)
private theorem row72 : strong 72 := of_test 72 2244 338 (by decide +kernel)
private theorem row73 : strong 73 := of_test 73 2315 345 (by decide +kernel)
private theorem row74 : strong 74 := of_test 74 2287 383 (by decide +kernel)
private theorem row75 : strong 75 := of_test 75 2254 354 (by decide +kernel)
private theorem row76 : strong 76 := of_test 76 2336 316 (by decide +kernel)
private theorem row77 : strong 77 := of_test 77 2388 353 (by decide +kernel)
private theorem row78 : strong 78 := of_test 78 2343 318 (by decide +kernel)
private theorem row79 : strong 79 := of_test 79 2366 299 (by decide +kernel)
private theorem row80 : strong 80 := of_test 80 2325 339 (by decide +kernel)
private theorem row81 : strong 81 := of_test 81 2484 362 (by decide +kernel)
private theorem row82 : strong 82 := of_test 82 2444 351 (by decide +kernel)
private theorem row83 : strong 83 := of_test 83 2454 309 (by decide +kernel)
private theorem row84 : strong 84 := of_test 84 2529 340 (by decide +kernel)
private theorem row85 : strong 85 := of_test 85 2496 302 (by decide +kernel)
private theorem row86 : strong 86 := of_test 86 2627 340 (by decide +kernel)
private theorem row87 : strong 87 := of_test 87 2538 305 (by decide +kernel)
private theorem row88 : strong 88 := of_test 88 2503 311 (by decide +kernel)
private theorem row89 : strong 89 := of_test 89 2562 316 (by decide +kernel)
private theorem row90 : strong 90 := of_test 90 2692 344 (by decide +kernel)
private theorem row91 : strong 91 := of_test 91 2644 349 (by decide +kernel)
private theorem row92 : strong 92 := of_test 92 2749 348 (by decide +kernel)
private theorem row93 : strong 93 := of_test 93 2789 369 (by decide +kernel)
private theorem row94 : strong 94 := of_test 94 2880 335 (by decide +kernel)
private theorem row95 : strong 95 := of_test 95 2845 355 (by decide +kernel)

theorem verified (v : Fin 48) : strong (48+v.val) := by
  fin_cases v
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
#print axioms verified
end CollatzConjecture.PureStrongHandoff2

namespace CollatzConjecture.PureStrongHandoff3
open PurePackedSteps
set_option exponentiation.threshold 65000
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private theorem row96 : strong 96 := of_test 96 2898 303 (by decide +kernel)
private theorem row97 : strong 97 := of_test 97 2849 342 (by decide +kernel)
private theorem row98 : strong 98 := of_test 98 2862 352 (by decide +kernel)
private theorem row99 : strong 99 := of_test 99 2810 360 (by decide +kernel)
private theorem row100 : strong 100 := of_test 100 2961 325 (by decide +kernel)
private theorem row101 : strong 101 := of_test 101 2919 329 (by decide +kernel)
private theorem row102 : strong 102 := of_test 102 2924 345 (by decide +kernel)
private theorem row103 : strong 103 := of_test 103 2879 335 (by decide +kernel)
private theorem row104 : strong 104 := of_test 104 3092 345 (by decide +kernel)
private theorem row105 : strong 105 := of_test 105 3048 355 (by decide +kernel)
private theorem row106 : strong 106 := of_test 106 3161 352 (by decide +kernel)
private theorem row107 : strong 107 := of_test 107 3114 350 (by decide +kernel)
private theorem row108 : strong 108 := of_test 108 3077 311 (by decide +kernel)
private theorem row109 : strong 109 := of_test 109 3128 360 (by decide +kernel)
private theorem row110 : strong 110 := of_test 110 3089 377 (by decide +kernel)
private theorem row111 : strong 111 := of_test 111 3052 340 (by decide +kernel)
private theorem row112 : strong 112 := of_test 112 3146 371 (by decide +kernel)
private theorem row113 : strong 113 := of_test 113 3111 365 (by decide +kernel)
private theorem row114 : strong 114 := of_test 114 3353 347 (by decide +kernel)
private theorem row115 : strong 115 := of_test 115 3321 305 (by decide +kernel)
private theorem row116 : strong 116 := of_test 116 3288 368 (by decide +kernel)
private theorem row117 : strong 117 := of_test 117 3246 362 (by decide +kernel)
private theorem row118 : strong 118 := of_test 118 3209 364 (by decide +kernel)
private theorem row119 : strong 119 := of_test 119 3372 350 (by decide +kernel)
private theorem row120 : strong 120 := of_test 120 3325 370 (by decide +kernel)
private theorem row121 : strong 121 := of_test 121 3396 348 (by decide +kernel)
private theorem row122 : strong 122 := of_test 122 3350 365 (by decide +kernel)
private theorem row123 : strong 123 := of_test 123 3309 352 (by decide +kernel)
private theorem row124 : strong 124 := of_test 124 3511 361 (by decide +kernel)
private theorem row125 : strong 125 := of_test 125 3473 375 (by decide +kernel)
private theorem row126 : strong 126 := of_test 126 3428 324 (by decide +kernel)
private theorem row127 : strong 127 := of_test 127 3637 330 (by decide +kernel)
private theorem row128 : strong 128 := of_test 128 3604 370 (by decide +kernel)
private theorem row129 : strong 129 := of_test 129 3774 342 (by decide +kernel)
private theorem row130 : strong 130 := of_test 130 3543 341 (by decide +kernel)
private theorem row131 : strong 131 := of_test 131 3702 364 (by decide +kernel)
private theorem row132 : strong 132 := of_test 132 3674 380 (by decide +kernel)
private theorem row133 : strong 133 := of_test 133 3489 369 (by decide +kernel)
private theorem row134 : strong 134 := of_test 134 3601 346 (by decide +kernel)
private theorem row135 : strong 135 := of_test 135 3749 361 (by decide +kernel)
private theorem row136 : strong 136 := of_test 136 3705 300 (by decide +kernel)
private theorem row137 : strong 137 := of_test 137 3689 322 (by decide +kernel)
private theorem row138 : strong 138 := of_test 138 3892 354 (by decide +kernel)
private theorem row139 : strong 139 := of_test 139 3786 377 (by decide +kernel)
private theorem row140 : strong 140 := of_test 140 3756 355 (by decide +kernel)
private theorem row141 : strong 141 := of_test 141 3960 395 (by decide +kernel)
private theorem row142 : strong 142 := of_test 142 3925 340 (by decide +kernel)
private theorem row143 : strong 143 := of_test 143 3889 372 (by decide +kernel)

theorem verified (v : Fin 48) : strong (96+v.val) := by
  fin_cases v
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
#print axioms verified
end CollatzConjecture.PureStrongHandoff3

namespace CollatzConjecture.PureStrongHandoff4
open PurePackedSteps
set_option exponentiation.threshold 65000
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private theorem row144 : strong 144 := of_test 144 3854 332 (by decide +kernel)
private theorem row145 : strong 145 := of_test 145 3816 333 (by decide +kernel)
private theorem row146 : strong 146 := of_test 146 4068 376 (by decide +kernel)
private theorem row147 : strong 147 := of_test 147 4042 335 (by decide +kernel)
private theorem row148 : strong 148 := of_test 148 4017 338 (by decide +kernel)
private theorem row149 : strong 149 := of_test 149 4024 305 (by decide +kernel)
private theorem row150 : strong 150 := of_test 150 4082 389 (by decide +kernel)
private theorem row151 : strong 151 := of_test 151 4038 357 (by decide +kernel)
private theorem row152 : strong 152 := of_test 152 3993 418 (by decide +kernel)
private theorem row153 : strong 153 := of_test 153 4011 379 (by decide +kernel)
private theorem row154 : strong 154 := of_test 154 3977 358 (by decide +kernel)
private theorem row155 : strong 155 := of_test 155 4161 364 (by decide +kernel)
private theorem row156 : strong 156 := of_test 156 4121 334 (by decide +kernel)
private theorem row157 : strong 157 := of_test 157 4435 319 (by decide +kernel)
private theorem row158 : strong 158 := of_test 158 4202 346 (by decide +kernel)
private theorem row159 : strong 159 := of_test 159 4166 356 (by decide +kernel)
private theorem row160 : strong 160 := of_test 160 4495 323 (by decide +kernel)
private theorem row161 : strong 161 := of_test 161 4457 350 (by decide +kernel)
private theorem row162 : strong 162 := of_test 162 4499 334 (by decide +kernel)
private theorem row163 : strong 163 := of_test 163 4434 389 (by decide +kernel)
private theorem row164 : strong 164 := of_test 164 4385 366 (by decide +kernel)
private theorem row165 : strong 165 := of_test 165 4453 348 (by decide +kernel)
private theorem row166 : strong 166 := of_test 166 4678 347 (by decide +kernel)
private theorem row167 : strong 167 := of_test 167 4642 363 (by decide +kernel)
private theorem row168 : strong 168 := of_test 168 4602 311 (by decide +kernel)
private theorem row169 : strong 169 := of_test 169 4546 352 (by decide +kernel)
private theorem row170 : strong 170 := of_test 170 4658 364 (by decide +kernel)
private theorem row171 : strong 171 := of_test 171 4606 362 (by decide +kernel)
private theorem row172 : strong 172 := of_test 172 4576 382 (by decide +kernel)
private theorem row173 : strong 173 := of_test 173 4582 376 (by decide +kernel)
private theorem row174 : strong 174 := of_test 174 4616 398 (by decide +kernel)
private theorem row175 : strong 175 := of_test 175 4573 375 (by decide +kernel)
private theorem row176 : strong 176 := of_test 176 4663 333 (by decide +kernel)
private theorem row177 : strong 177 := of_test 177 4798 369 (by decide +kernel)
private theorem row178 : strong 178 := of_test 178 4765 356 (by decide +kernel)
private theorem row179 : strong 179 := of_test 179 4737 387 (by decide +kernel)
private theorem row180 : strong 180 := of_test 180 4702 330 (by decide +kernel)
private theorem row181 : strong 181 := of_test 181 4648 367 (by decide +kernel)
private theorem row182 : strong 182 := of_test 182 4876 372 (by decide +kernel)
private theorem row183 : strong 183 := of_test 183 4840 359 (by decide +kernel)
private theorem row184 : strong 184 := of_test 184 4804 369 (by decide +kernel)
private theorem row185 : strong 185 := of_test 185 4774 417 (by decide +kernel)
private theorem row186 : strong 186 := of_test 186 4951 369 (by decide +kernel)
private theorem row187 : strong 187 := of_test 187 5151 367 (by decide +kernel)
private theorem row188 : strong 188 := of_test 188 5113 360 (by decide +kernel)
private theorem row189 : strong 189 := of_test 189 5051 389 (by decide +kernel)
private theorem row190 : strong 190 := of_test 190 5019 354 (by decide +kernel)
private theorem row191 : strong 191 := of_test 191 4973 370 (by decide +kernel)

theorem verified (v : Fin 48) : strong (144+v.val) := by
  fin_cases v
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
#print axioms verified
end CollatzConjecture.PureStrongHandoff4

namespace CollatzConjecture.PureStrongHandoffBook
open Function PurePackedSteps

/-- A strong current-rank two-arm seed receipt at all 192 pure grades. -/
theorem all (t : ℕ) (bound : t<192) : strong t := by
  by_cases h₁ : t<48
  · simpa using PureStrongHandoff1.verified ⟨t,h₁⟩
  by_cases h₂ : t<96
  · have h:=PureStrongHandoff2.verified ⟨t-48,by omega⟩
    change strong (48+(t-48)) at h
    rwa [Nat.add_sub_of_le (by omega : 48≤t)] at h
  by_cases h₃ : t<144
  · have h:=PureStrongHandoff3.verified ⟨t-96,by omega⟩
    change strong (96+(t-96)) at h
    rwa [Nat.add_sub_of_le (by omega : 96≤t)] at h
  · have h:=PureStrongHandoff4.verified ⟨t-144,by omega⟩
    change strong (144+(t-144)) at h
    rwa [Nat.add_sub_of_le (by omega : 144≤t)] at h

/-- Both strong endpoint prices remain valid at the same two clocks on the whole
dyadic class. The period is stated directly in the original exponent. -/
theorem uniform (t : ℕ) (bound : t<192) :
    ∃ i j, i≤7*MixedLateSquare.exponent t ∧ j≤5*MixedLateSquare.exponent t ∧ ∀ q : ℕ,
      let b:=MixedLateSquare.source t+2^(7*MixedLateSquare.exponent t)*(576*q)
      2^500*shortcutStep^[i] b<b ∧ 2^500*shortcutStep^[j] (9*b-1)<b := by
  obtain ⟨i,j,l,r,cert⟩:=all t bound
  let a:=MixedLateSquare.exponent t
  let h:=max i j
  have span : h≤7*a := max_le l (r.trans (by unfold a;omega))
  refine ⟨i,j,l,r,?_⟩
  intro q
  have paid:=PureCurrentCylinder.prices cert (2^(7*a-h)*(576*q))
  have sh : (2:ℕ)^(7*a)*(576*q)=2^h*(2^(7*a-h)*(576*q)) := by
    rw [←Nat.mul_assoc (2^h) (2^(7*a-h)) (576*q),←pow_add,Nat.add_sub_of_le span]
  change 2^500*shortcutStep^[i] (MixedLateSquare.source t+2^(7*a)*(576*q))<_ ∧
    2^500*shortcutStep^[j] (9*(MixedLateSquare.source t+2^(7*a)*(576*q))-1)<_
  rw [sh];exact paid

open TriplingNineStackedThree
open private label positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

/-- The current-rank Below at each actual caller pays both strong intervals. -/
theorem pay (t q : ℕ) (bound : t<192) {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    let b:=MixedLateSquare.source t+2^(7*MixedLateSquare.exponent t)*(576*q)
    TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b ↔ P (9*b-1)) := by
  let b:=MixedLateSquare.source t+2^(7*MixedLateSquare.exponent t)*(576*q)
  change TriplingAgreementBelowWith ThreeHeightSixRank.W P b → _
  intro below
  have shape : b=244+576*(PureCurrentIndices.centre t+2^(7*MixedLateSquare.exponent t)*q) := by
    unfold b;rw [PureCurrentIndices.shape t];ring
  have bot : Bottom b := Or.inl (by rw [shape];omega)
  have pos : 0<b := by rw [shape];omega
  obtain ⟨i,j,_,_,p⟩:=uniform t bound
  obtain ⟨l,r⟩:=p q
  have finish (k x : ℕ) (xp : 0<x) (price : 2^500*shortcutStep^[k] x<b) : P x ↔ P 1 :=
    (label inv k x).trans (HeightThreeCurrentWallet.wallet inv bot below (positive k x xp) price)
  exact (finish i b pos l).trans (finish j (9*b-1) (by omega) r).symm

#print axioms pay
#print axioms uniform
#print axioms all
end CollatzConjecture.PureStrongHandoffBook
