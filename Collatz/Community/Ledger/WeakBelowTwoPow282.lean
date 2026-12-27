import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow264

/-! # The weak 3x + 1 conjecture below `2^282`

Continues `WeakBelowTwoPow264` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 259, 265, 271` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 271`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_two_hundred_seventyone`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 271`;
* `mem_of_forall_lt_two_pow_282`: the induction step holds outside the class `-1 (mod 2^282)`;
* `mem_of_lt_two_pow_282`: every positive integer below `2^282 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_282`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^282)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_2118959_mem : ((2118959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 13, 19, 7039] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12499919_mem : ((12499919 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [73, 76103] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17084107_mem : ((17084107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_2118959_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18841021_mem : ((18841021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 271, 74159] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22792499_mem : ((22792499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 23, 47, 1789] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25781083_mem : ((25781083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_12499919_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40646701_mem : ((40646701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [2711, 19991] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47591441_mem : ((47591441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_17084107_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56527747_mem : ((56527747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [16889, 23801] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_68687933_mem : ((68687933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 521, 36191] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4185072343_mem : ((4185072343 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 67]
    (by decide +kernel)) inv_47591441_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6114030779_mem : ((6114030779 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 29, 7933, 13499] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6619555909_mem : ((6619555909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [937, 3407, 11059] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19989624533_mem : ((19989624533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 41]
    (by decide +kernel)) inv_56527747_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_444160989341_mem : ((444160989341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [109, 1907]
    (by decide +kernel)) inv_22792499_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5344725859511_mem : ((5344725859511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 31]
    (by decide +kernel)) inv_19989624533_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9945892096541_mem : ((9945892096541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 47, 179]
    (by decide +kernel)) inv_6114030779_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28059810762433_mem : ((28059810762433 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_5344725859511_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1555288876596599_mem : ((1555288876596599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 139]
    (by decide +kernel)) inv_9945892096541_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5287194036637673_mem : ((5287194036637673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 131, 229]
    (by decide +kernel)) inv_6619555909_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13513230279880627_mem : ((13513230279880627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 22381]
    (by decide +kernel)) inv_444160989341_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22151811158813573_mem : ((22151811158813573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 24109, 28537]
    (by decide +kernel)) inv_68687933_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_112674596648971171_mem : ((112674596648971171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13, 7723, 9817]
    (by decide +kernel)) inv_40646701_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_291822216699714109_mem : ((291822216699714109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 97, 3407, 5813]
    (by decide +kernel)) inv_18841021_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_115417966565804897_mem : ((115417966565804897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_291822216699714109_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_157091302003612289_mem : ((157091302003612289 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_13513230279880627_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_147273095628386521_mem : ((147273095628386521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_157091302003612289_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_168529309917825827_mem : ((168529309917825827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_5287194036637673_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_522880550074131841_mem : ((522880550074131841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_112674596648971171_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12188118487004035351_mem : ((12188118487004035351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 643]
    (by decide +kernel)) inv_1555288876596599_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36652445746138814923_mem : ((36652445746138814923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 409]
    (by decide +kernel)) inv_522880550074131841_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1063285451669874184027_mem : ((1063285451669874184027 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13477]
    (by decide +kernel)) inv_147273095628386521_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2415625252456461271019_mem : ((2415625252456461271019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 37]
    (by decide +kernel)) inv_36652445746138814923_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4635260015873357770993_mem : ((4635260015873357770993 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_1063285451669874184027_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1047432363931210581837203_mem : ((1047432363931210581837203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 71]
    (by decide +kernel)) inv_2415625252456461271019_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_593783678966863030035641_mem : ((593783678966863030035641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_1047432363931210581837203_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4932488142387406093526729_mem : ((4932488142387406093526729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 14419, 17851]
    (by decide +kernel)) inv_168529309917825827_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11457322980073824081795769_mem : ((11457322980073824081795769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11, 43, 61, 109,
    12409, 80621] (by decide +kernel)) inv_4185072343_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63272179719229021699861217_mem : ((63272179719229021699861217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 23, 139, 1783]
    (by decide +kernel)) inv_12188118487004035351_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_98033201829949696108843739_mem : ((98033201829949696108843739 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_4932488142387406093526729_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2602845388128068707193333173_mem : ((2602845388128068707193333173 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 283, 4229, 10267]
    (by decide +kernel)) inv_22151811158813573_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_762647678848120522201679396381_mem :
    ((762647678848120522201679396381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 127]
    (by decide +kernel)) inv_2602845388128068707193333173_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1126096963299177958563417233719_mem :
    ((1126096963299177958563417233719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_762647678848120522201679396381_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1002930107938330369345543473781_mem :
    ((1002930107938330369345543473781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_1126096963299177958563417233719_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1456235596904319041738812533139_mem :
    ((1456235596904319041738812533139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 77471]
    (by decide +kernel)) inv_11457322980073824081795769_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5738444826572927376948768762581_mem :
    ((5738444826572927376948768762581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 31]
    (by decide +kernel)) inv_1002930107938330369345543473781_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107636344217840413139193500838915409_mem :
    ((107636344217840413139193500838915409 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 373, 5449, 32237]
    (by decide +kernel)) inv_98033201829949696108843739_mem
  exact inv_mem_of_iterate_eq_mul (k := 30) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1007715965875748226745472989687556259131_mem :
    ((1007715965875748226745472989687556259131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1259, 2441, 7127, 9049]
    (by decide +kernel)) inv_63272179719229021699861217_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1453023029482044854944519555964740294049_mem :
    ((1453023029482044854944519555964740294049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 22907, 25603]
    (by decide +kernel)) inv_5738444826572927376948768762581_mem
  exact inv_mem_of_iterate_eq_mul (k := 19) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_259_mem : ((((2 ^ 259 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 259 + 1) / 3 = [43, 1777].prod * 25781083 * 1456235596904319041738812533139 *
    107636344217840413139193500838915409 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [43, 1777] (by decide +kernel)) inv_25781083_mem)
    inv_1456235596904319041738812533139_mem) inv_107636344217840413139193500838915409_mem

theorem inv_two_pow_265_mem : ((((2 ^ 265 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 265 + 1) / 3 = [11, 107].prod * 28059810762433 * 593783678966863030035641 *
    1007715965875748226745472989687556259131 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [11, 107] (by decide +kernel)) inv_28059810762433_mem)
    inv_593783678966863030035641_mem) inv_1007715965875748226745472989687556259131_mem

theorem inv_two_pow_271_mem : ((((2 ^ 271 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 271 + 1) / 3 = [1627].prod * 115417966565804897 * 4635260015873357770993 *
    1453023029482044854944519555964740294049 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [1627] (by decide +kernel)) inv_115417966565804897_mem)
    inv_4635260015873357770993_mem) inv_1453023029482044854944519555964740294049_mem

theorem wild_le_two_hundred_seventyone (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 271) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 253 ∨ j = 259 ∨ j = 265 ∨ j = 271) with h | rfl | rfl | rfl
  · exact wild_le_two_hundred_fiftythree j hj hj7 h
  · exact inv_two_pow_259_mem
  · exact inv_two_pow_265_mem
  · exact inv_two_pow_271_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^282)`. -/
theorem mem_of_forall_lt_two_pow_282 {x : ℕ} (hx : 1 < x)
    (h : x % 7770675568902916283677847627294075626569627356208558085007249638955617140820833992704 ≠
      7770675568902916283677847627294075626569627356208558085007249638955617140820833992703)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 271) (by norm_num) wild_le_two_hundred_seventyone hx ?_
    ih
  intro hd
  have e : (2 : ℕ) ^ (271 + 11) =
    7770675568902916283677847627294075626569627356208558085007249638955617140820833992704 := by
    decide +kernel
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^282)`. -/
theorem exists_least_not_mem_two_pow_282 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧
      n % 7770675568902916283677847627294075626569627356208558085007249638955617140820833992704 =
        7770675568902916283677847627294075626569627356208558085007249638955617140820833992703 ∧
      (n : ℚ) ∉ S ∧ ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_282 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^282 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_282 {n : ℕ} (hn : 0 < n)
    (hlt : n <
      7770675568902916283677847627294075626569627356208558085007249638955617140820833992703) :
    (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_282 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
