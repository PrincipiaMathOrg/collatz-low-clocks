import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow2016

/-! # The weak 3x + 1 conjecture below `2^2022`

Continues `WeakBelowTwoPow2016` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 2011` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 2011`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_two_thousand_eleven`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 2011`;
* `mem_of_forall_lt_two_pow_2022`: the induction step holds outside the class `-1 (mod 2^2022)`;
* `mem_of_lt_two_pow_2022`: every positive integer below `2^2022 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_2022`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^2022)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_101737_mem : ((101737 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 239, 14951] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_102077_mem : ((102077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 1009, 3571] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_109579_mem : ((109579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [4801, 15277] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1891213381_mem : ((1891213381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 23, 97, 1663]
    (by decide +kernel)) inv_109397_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1412759_mem : ((1412759 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1891213381_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_110879_mem : ((110879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [419]
    (by decide +kernel)) inv_1412759_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_76441031_mem : ((76441031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [701, 2683]
    (by decide +kernel)) inv_108707_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_114547_mem : ((114547 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_76441031_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_123307_mem : ((123307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 193, 65921] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59843503_mem : ((59843503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 13, 1399, 67699] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_425959_mem : ((425959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_59843503_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17090807_mem : ((17090807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53551]
    (by decide +kernel)) inv_425959_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_128053_mem : ((128053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_17090807_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_142973_mem : ((142973 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 17, 167, 193] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6030313_mem : ((6030313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 997, 1013, 1597] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13855111_mem : ((13855111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6133]
    (by decide +kernel)) inv_6030313_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_144611_mem : ((144611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_13855111_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14966201_mem : ((14966201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 24571, 81457] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_162109_mem : ((162109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_14966201_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_165047_mem : ((165047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 887, 11311] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_173219_mem : ((173219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [79, 349, 4201] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26181079_mem : ((26181079 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 3119]
    (by decide +kernel)) inv_173219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_185797_mem : ((185797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_26181079_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5260897_mem : ((5260897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 1973]
    (by decide +kernel)) inv_185797_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_167023_mem : ((167023 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_5260897_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_178183_mem : ((178183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 37, 397, 1619] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31249627_mem : ((31249627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [389, 8539, 12619] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_181457_mem : ((181457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_31249627_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24759733_mem : ((24759733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 3467]
    (by decide +kernel)) inv_142973_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6196117_mem : ((6196117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [167]
    (by decide +kernel)) inv_24759733_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2397823_mem : ((2397823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1033]
    (by decide +kernel)) inv_6196117_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_987188869_mem : ((987188869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 50053]
    (by decide +kernel)) inv_2397823_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_184913_mem : ((184913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_987188869_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_29245373_mem : ((29245373 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 53, 79]
    (by decide +kernel)) inv_187379_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_186253_mem : ((186253 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_29245373_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_200903_mem : ((200903 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 53, 199, 271] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1257059873_mem : ((1257059873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59, 103, 3001]
    (by decide +kernel)) inv_184913_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_155893633411_mem : ((155893633411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [82759]
    (by decide +kernel)) inv_1257059873_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_203795213_mem : ((203795213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_155893633411_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_136709239_mem : ((136709239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [449]
    (by decide +kernel)) inv_203795213_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_204859_mem : ((204859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_136709239_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_209543_mem : ((209543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [167, 463, 3617] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28434139_mem : ((28434139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [127, 223, 1451, 1847] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_213043_mem : ((213043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_28434139_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_228457_mem : ((228457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [1997, 76343] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10753669_mem : ((10753669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 53, 673, 10589] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5303867_mem : ((5303867 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 139]
    (by decide +kernel)) inv_10753669_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153560461_mem : ((153560461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139, 139]
    (by decide +kernel)) inv_5303867_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_229423_mem : ((229423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_153560461_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_236231_mem : ((236231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 31, 47, 83, 523] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1071157_mem : ((1071157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 607]
    (by decide +kernel)) inv_236231_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_633271_mem : ((633271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 61]
    (by decide +kernel)) inv_1071157_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1359416791_mem : ((1359416791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 151, 179]
    (by decide +kernel)) inv_633271_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22341013_mem : ((22341013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_1359416791_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_233879_mem : ((233879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_22341013_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_54115631_mem : ((54115631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 73, 397, 71419] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2225593_mem : ((2225593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11]
    (by decide +kernel)) inv_54115631_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26901247_mem : ((26901247 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 523]
    (by decide +kernel)) inv_2225593_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1316394113_mem : ((1316394113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [241, 271]
    (by decide +kernel)) inv_26901247_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3733611319_mem : ((3733611319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3793]
    (by decide +kernel)) inv_1316394113_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_50617812569_mem : ((50617812569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 14519]
    (by decide +kernel)) inv_3733611319_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_188684689_mem : ((188684689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_50617812569_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_281339_mem : ((281339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_188684689_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_281833_mem : ((281833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 41, 59753] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1764047_mem : ((1764047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 113, 593, 607] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5106151_mem : ((5106151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 79]
    (by decide +kernel)) inv_1764047_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2775381431_mem : ((2775381431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 72689]
    (by decide +kernel)) inv_5106151_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14527171_mem : ((14527171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_2775381431_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_190604137_mem : ((190604137 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17599]
    (by decide +kernel)) inv_14527171_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_284201_mem : ((284201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_190604137_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_319589_mem : ((319589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2297]
    (by decide +kernel)) inv_186253_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_526307_mem : ((526307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_18522313_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_245764333069_mem : ((245764333069 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 2239, 55949]
    (by decide +kernel)) inv_526307_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_91885967_mem : ((91885967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_245764333069_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_376769_mem : ((376769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_91885967_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22047461_mem : ((22047461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 43, 109]
    (by decide +kernel)) inv_200903_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2536718183_mem : ((2536718183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 23, 61]
    (by decide +kernel)) inv_22047461_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_425045287_mem : ((425045287 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 31]
    (by decide +kernel)) inv_2536718183_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_636931_mem : ((636931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_425045287_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31639277_mem : ((31639277 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [167, 397]
    (by decide +kernel)) inv_636931_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2226346789_mem : ((2226346789 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43, 439]
    (by decide +kernel)) inv_31639277_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_417023_mem : ((417023 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2226346789_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_429701_mem : ((429701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 2273]
    (by decide +kernel)) inv_144611_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_452329_mem : ((452329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 37]
    (by decide +kernel)) inv_192917_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_458819_mem : ((458819 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59, 233]
    (by decide +kernel)) inv_178183_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_462773_mem : ((462773 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 37]
    (by decide +kernel)) inv_760297_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1420583_mem : ((1420583 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [97, 1579, 12379] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9587873_mem : ((9587873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4513]
    (by decide +kernel)) inv_1420583_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1673807_mem : ((1673807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [233]
    (by decide +kernel)) inv_9587873_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6860628640501_mem : ((6860628640501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 7, 149, 53681]
    (by decide +kernel)) inv_1673807_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2562485797_mem : ((2562485797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_6860628640501_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_479029_mem : ((479029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2562485797_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_491677_mem : ((491677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 23, 643, 17749] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1019023_mem : ((1019023 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 31, 691, 1873] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1324679_mem : ((1324679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 347]
    (by decide +kernel)) inv_1019023_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7143569_mem : ((7143569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7219]
    (by decide +kernel)) inv_1324679_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1402309_mem : ((1402309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [131]
    (by decide +kernel)) inv_7143569_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26299579_mem : ((26299579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12553]
    (by decide +kernel)) inv_1402309_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5025754963_mem : ((5025754963 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5101]
    (by decide +kernel)) inv_26299579_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_97630175611_mem : ((97630175611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 313]
    (by decide +kernel)) inv_5025754963_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2880770869_mem : ((2880770869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_97630175611_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_536923_mem : ((536923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2880770869_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_686040097_mem : ((686040097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 521, 1061]
    (by decide +kernel)) inv_128053_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5440305827239_mem : ((5440305827239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 257, 1087]
    (by decide +kernel)) inv_686040097_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3860774802697_mem : ((3860774802697 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 19]
    (by decide +kernel)) inv_5440305827239_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2886920341_mem : ((2886920341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3860774802697_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_539141_mem : ((539141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2886920341_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_552053_mem : ((552053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 37, 193, 2797] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_605147_mem : ((605147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [877]
    (by decide +kernel)) inv_462773_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_639719_mem : ((639719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 2129, 6949] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_701531_mem : ((701531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 103, 151, 2833] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_440226607_mem : ((440226607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 101, 379]
    (by decide +kernel)) inv_114547_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46532917_mem : ((46532917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [283]
    (by decide +kernel)) inv_440226607_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2441304631_mem : ((2441304631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157, 223]
    (by decide +kernel)) inv_46532917_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_857131357_mem : ((857131357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 47]
    (by decide +kernel)) inv_2441304631_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1175778271_mem : ((1175778271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1223]
    (by decide +kernel)) inv_857131357_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1905217981_mem : ((1905217981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 197]
    (by decide +kernel)) inv_1175778271_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_713743_mem : ((713743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1905217981_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7022273_mem : ((7022273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 8513, 22129] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_821941_mem : ((821941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157]
    (by decide +kernel)) inv_7022273_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32313313_mem : ((32313313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 607]
    (by decide +kernel)) inv_284201_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1400029_mem : ((1400029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_32313313_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1156449961_mem : ((1156449961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 47, 18859]
    (by decide +kernel)) inv_1400029_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_866471_mem : ((866471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1156449961_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1022186899_mem : ((1022186899 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [887, 26437]
    (by decide +kernel)) inv_233879_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7658743_mem : ((7658743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1022186899_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_881939_mem : ((881939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11]
    (by decide +kernel)) inv_7658743_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15063271_mem : ((15063271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 13, 13, 19, 29, 139, 223] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5969741_mem : ((5969741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 53]
    (by decide +kernel)) inv_15063271_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_896803_mem : ((896803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [401]
    (by decide +kernel)) inv_5969741_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1275656857_mem : ((1275656857 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 11, 11, 79, 859, 2971] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_953881_mem : ((953881 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1275656857_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_129250403_mem : ((129250403 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 13, 193, 1093, 9697] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15010349_mem : ((15010349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31]
    (by decide +kernel)) inv_129250403_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_997949_mem : ((997949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_15010349_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9988373_mem : ((9988373 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 31, 5021, 24593] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1000829_mem : ((1000829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_9988373_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1149559_mem : ((1149559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 79]
    (by decide +kernel)) inv_491677_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_632795897_mem : ((632795897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [79, 907, 1993, 2963] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1185307_mem : ((1185307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_632795897_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1613266321_mem : ((1613266321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 23, 29, 941]
    (by decide +kernel)) inv_181457_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1208741_mem : ((1208741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1613266321_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25810723_mem : ((25810723 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 14489]
    (by decide +kernel)) inv_953881_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_514757611_mem : ((514757611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13309]
    (by decide +kernel)) inv_25810723_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_652189151_mem : ((652189151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 89]
    (by decide +kernel)) inv_514757611_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1339781_mem : ((1339781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_652189151_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3104939_mem : ((3104939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 131, 199, 31793] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1366747_mem : ((1366747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 47]
    (by decide +kernel)) inv_3104939_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1437187_mem : ((1437187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [281, 337, 20357] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1442657_mem : ((1442657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 1783, 47093] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1051120397_mem : ((1051120397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 31, 137, 557, 21673] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1570399_mem : ((1570399 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1051120397_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44510107_mem : ((44510107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 4283, 32353] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1098990559_mem : ((1098990559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [16477]
    (by decide +kernel)) inv_44510107_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1646839_mem : ((1646839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1098990559_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6712451_mem : ((6712451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37, 1747]
    (by decide +kernel)) inv_110879_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1890379_mem : ((1890379 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1511]
    (by decide +kernel)) inv_6712451_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_167047424041_mem : ((167047424041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [21599, 65701, 78791] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_117198951263803_mem : ((117198951263803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [37] (by decide +kernel)) inv_101737_mem) inv_167047424041_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_611624745661_mem : ((611624745661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_117198951263803_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43076468101_mem : ((43076468101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_611624745661_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8068769_mem : ((8068769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_43076468101_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_151337783_mem : ((151337783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [25033]
    (by decide +kernel)) inv_8068769_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5157293783_mem : ((5157293783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 653]
    (by decide +kernel)) inv_151337783_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1055650637677_mem : ((1055650637677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 5939]
    (by decide +kernel)) inv_5157293783_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9837698537_mem : ((9837698537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_1055650637677_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7370903_mem : ((7370903 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9837698537_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1982633_mem : ((1982633 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [359]
    (by decide +kernel)) inv_7370903_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2084273_mem : ((2084273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [39551]
    (by decide +kernel)) inv_281339_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2098171_mem : ((2098171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 89, 691, 13049] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2263091863_mem : ((2263091863 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 223, 607]
    (by decide +kernel)) inv_167023_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_190030334563_mem : ((190030334563 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37, 607]
    (by decide +kernel)) inv_2263091863_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_92231809627201_mem : ((92231809627201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 4219]
    (by decide +kernel)) inv_190030334563_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_137522578967_mem : ((137522578967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_92231809627201_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1363487942177_mem : ((1363487942177 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 1291]
    (by decide +kernel)) inv_137522578967_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2033033711_mem : ((2033033711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1363487942177_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2293255933_mem : ((2293255933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3011]
    (by decide +kernel)) inv_2033033711_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31357583_mem : ((31357583 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73] (by decide +kernel))
    inv_2293255933_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3494999_mem : ((3494999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 23]
    (by decide +kernel)) inv_31357583_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2155133_mem : ((2155133 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [823]
    (by decide +kernel)) inv_3494999_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2262643_mem : ((2262643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [431, 449, 15683] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10244471_mem : ((10244471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 11717, 37643] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_420476471_mem : ((420476471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [27527]
    (by decide +kernel)) inv_10244471_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_529901167_mem : ((529901167 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 29]
    (by decide +kernel)) inv_420476471_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_246016117_mem : ((246016117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 113]
    (by decide +kernel)) inv_529901167_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2304097_mem : ((2304097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_246016117_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8472794177_mem : ((8472794177 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 73, 787]
    (by decide +kernel)) inv_2098171_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_315834773_mem : ((315834773 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_8472794177_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2354633_mem : ((2354633 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_315834773_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3796339_mem : ((3796339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 127]
    (by decide +kernel)) inv_539141_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2803877_mem : ((2803877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3943]
    (by decide +kernel)) inv_3796339_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20777582977_mem : ((20777582977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 179, 947, 1063, 61559] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2132763887_mem : ((2132763887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [137]
    (by decide +kernel)) inv_20777582977_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6592301798503_mem : ((6592301798503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 97, 4253]
    (by decide +kernel)) inv_2132763887_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1471907544421_mem : ((1471907544421 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [149]
    (by decide +kernel)) inv_6592301798503_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_275157193_mem : ((275157193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1471907544421_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2880509_mem : ((2880509 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_275157193_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3203869_mem : ((3203869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [131, 1061]
    (by decide +kernel)) inv_123307_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3403999_mem : ((3403999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 149]
    (by decide +kernel)) inv_896803_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3404143_mem : ((3404143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 823]
    (by decide +kernel)) inv_552053_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3486611_mem : ((3486611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1367]
    (by decide +kernel)) inv_3404143_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3500327_mem : ((3500327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [67, 3271, 21317] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9525127237_mem : ((9525127237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 53, 73, 107]
    (by decide +kernel)) inv_162109_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3550619_mem : ((3550619 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9525127237_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_349591909_mem : ((349591909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 32687]
    (by decide +kernel)) inv_376769_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40902777217_mem : ((40902777217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [78079]
    (by decide +kernel)) inv_349591909_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25920000473_mem : ((25920000473 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 17]
    (by decide +kernel)) inv_40902777217_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5150438341_mem : ((5150438341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 19]
    (by decide +kernel)) inv_25920000473_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3847439_mem : ((3847439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5150438341_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4164767_mem : ((4164767 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [197, 277, 433, 941] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4317097_mem : ((4317097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 191]
    (by decide +kernel)) inv_605147_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4383751_mem : ((4383751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 79]
    (by decide +kernel)) inv_1000829_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4851071_mem : ((4851071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 23, 6163, 36541] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16969637_mem : ((16969637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 24229, 49199] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7314353_mem : ((7314353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [577]
    (by decide +kernel)) inv_16969637_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8756864651_mem : ((8756864651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7] (by decide +kernel)) inv_458819_mem) inv_7314353_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_985800121_mem : ((985800121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [151]
    (by decide +kernel)) inv_8756864651_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_226829062507_mem : ((226829062507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 1583]
    (by decide +kernel)) inv_985800121_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3889464541_mem : ((3889464541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_226829062507_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5810953_mem : ((5810953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3889464541_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6094357_mem : ((6094357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 17, 31, 61, 23117] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_124959127_mem : ((124959127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 2113]
    (by decide +kernel)) inv_917789_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6634171_mem : ((6634171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71] (by decide +kernel))
    inv_124959127_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7019953_mem : ((7019953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [26711]
    (by decide +kernel)) inv_701531_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7144351_mem : ((7144351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 23, 23]
    (by decide +kernel)) inv_1646839_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9281603_mem : ((9281603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [353, 5647, 12491] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9527879_mem : ((9527879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [239, 1783, 59981] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_451346713_mem : ((451346713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 71551]
    (by decide +kernel)) inv_1208741_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11440697_mem : ((11440697 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_451346713_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_78938861_mem : ((78938861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 151, 461]
    (by decide +kernel)) inv_319589_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46631381_mem : ((46631381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 79]
    (by decide +kernel)) inv_78938861_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1532454559_mem : ((1532454559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 619]
    (by decide +kernel)) inv_46631381_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_478822775393_mem : ((478822775393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_417023_mem) inv_1532454559_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1788431681_mem : ((1788431681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_478822775393_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1216953761_mem : ((1216953761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13]
    (by decide +kernel)) inv_1788431681_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13221151_mem : ((13221151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_1216953761_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13988081_mem : ((13988081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 17, 467]
    (by decide +kernel)) inv_429701_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14249093_mem : ((14249093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 131]
    (by decide +kernel)) inv_2084273_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18747361_mem : ((18747361 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 19889]
    (by decide +kernel)) inv_229423_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25271453_mem : ((25271453 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [62819]
    (by decide +kernel)) inv_536923_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20355287_mem : ((20355287 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 227]
    (by decide +kernel)) inv_25271453_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30141851_mem : ((30141851 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 11, 15277, 87313] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32120017_mem : ((32120017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 173]
    (by decide +kernel)) inv_3550619_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_172697123077_mem : ((172697123077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 281, 293, 4391, 4919] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32283859_mem : ((32283859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_172697123077_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1829018537_mem : ((1829018537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_1366747_mem) inv_7144351_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34191523_mem : ((34191523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_1829018537_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35902591_mem : ((35902591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [35837]
    (by decide +kernel)) inv_1339781_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45805129_mem : ((45805129 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 2789]
    (by decide +kernel)) inv_1570399_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_50281379_mem : ((50281379 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 23, 421]
    (by decide +kernel)) inv_204859_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58565047_mem : ((58565047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 149]
    (by decide +kernel)) inv_14249093_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_527457054791_mem : ((527457054791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 107, 1873]
    (by decide +kernel)) inv_50281379_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_790395187_mem : ((790395187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_527457054791_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_97817297_mem : ((97817297 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83] (by decide +kernel))
    inv_790395187_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13072108193_mem : ((13072108193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 27179]
    (by decide +kernel)) inv_97817297_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3066216613_mem : ((3066216613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157]
    (by decide +kernel)) inv_13072108193_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22132244989_mem : ((22132244989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 197]
    (by decide +kernel)) inv_3066216613_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_74828987647_mem : ((74828987647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 19, 19]
    (by decide +kernel)) inv_22132244989_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_359257398113_mem : ((359257398113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6427]
    (by decide +kernel)) inv_74828987647_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39104060729_mem : ((39104060729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73] (by decide +kernel))
    inv_359257398113_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_73246867_mem : ((73246867 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_39104060729_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_116669183_mem : ((116669183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29, 1193]
    (by decide +kernel)) inv_452329_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_125399437_mem : ((125399437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [40387]
    (by decide +kernel)) inv_4164767_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_135097273_mem : ((135097273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5297]
    (by decide +kernel)) inv_3403999_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1180040623_mem : ((1180040623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 51581]
    (by decide +kernel)) inv_4383751_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4948325227_mem : ((4948325227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103, 109]
    (by decide +kernel)) inv_1180040623_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_154421384851_mem : ((154421384851 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 6427]
    (by decide +kernel)) inv_4948325227_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1157003383_mem : ((1157003383 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_154421384851_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_140880143_mem : ((140880143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [163]
    (by decide +kernel)) inv_1157003383_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_184233174132479_mem : ((184233174132479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [181, 577, 2549, 7879, 58733] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_756934106869_mem : ((756934106869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_184233174132479_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_141078673_mem : ((141078673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_756934106869_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_161706641_mem : ((161706641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 2207]
    (by decide +kernel)) inv_7019953_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_175570519_mem : ((175570519 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 28813, 96157] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35152739599_mem : ((35152739599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1549, 10529]
    (by decide +kernel)) inv_1442657_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_129695752649_mem : ((129695752649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 449]
    (by decide +kernel)) inv_35152739599_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_193383329_mem : ((193383329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_129695752649_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_200357357_mem : ((200357357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 151]
    (by decide +kernel)) inv_73246867_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_218070241_mem : ((218070241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [1123, 1979, 65677] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_218136883_mem : ((218136883 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 43, 173]
    (by decide +kernel)) inv_2803877_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_256235251939_mem : ((256235251939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 401, 2927]
    (by decide +kernel)) inv_58565047_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_383968909_mem : ((383968909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_256235251939_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_583444957_mem : ((583444957 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 17, 137, 2267, 8719] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11273081921_mem : ((11273081921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 157, 2389]
    (by decide +kernel)) inv_1149559_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_136839560591_mem : ((136839560591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 953]
    (by decide +kernel)) inv_11273081921_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1025271433_mem : ((1025271433 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_136839560591_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1231736147_mem : ((1231736147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 541]
    (by decide +kernel)) inv_218136883_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1510007209_mem : ((1510007209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 11, 29, 97, 1667, 3559] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1565517367_mem : ((1565517367 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 37, 191]
    (by decide +kernel)) inv_3847439_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5954222997713_mem : ((5954222997713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 2897, 10903]
    (by decide +kernel)) inv_6634171_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1669616369_mem : ((1669616369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5954222997713_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1904598083_mem : ((1904598083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 19, 4139]
    (by decide +kernel)) inv_9281603_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2178439061_mem : ((2178439061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19993]
    (by decide +kernel)) inv_583444957_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14469438240151_mem : ((14469438240151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 647, 821]
    (by decide +kernel)) inv_200357357_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_378309515741_mem : ((378309515741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_14469438240151_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2409313849_mem : ((2409313849 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_378309515741_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3081456041_mem : ((3081456041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [277, 1123]
    (by decide +kernel)) inv_13221151_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6096916011449_mem : ((6096916011449 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41, 173, 521, 4019]
    (by decide +kernel)) inv_109579_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_198326006501167211_mem : ((198326006501167211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 31, 20047]
    (by decide +kernel)) inv_6096916011449_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_297191817933817_mem : ((297191817933817 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_198326006501167211_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19149722534197_mem : ((19149722534197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_297191817933817_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3569158027_mem : ((3569158027 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_19149722534197_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4343620019_mem : ((4343620019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 31, 137, 239]
    (by decide +kernel)) inv_228457_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6397337567_mem : ((6397337567 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4483]
    (by decide +kernel)) inv_1904598083_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_877772515621_mem : ((877772515621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 373, 3169, 5189, 10103] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_877334067811_mem : ((877334067811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 29]
    (by decide +kernel)) inv_877772515621_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_671640422417_mem : ((671640422417 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 67]
    (by decide +kernel)) inv_877334067811_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26775820040999_mem : ((26775820040999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [26737]
    (by decide +kernel)) inv_671640422417_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_461421474233_mem : ((461421474233 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_26775820040999_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13137374641_mem : ((13137374641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_461421474233_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6988663333_mem : ((6988663333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 71]
    (by decide +kernel)) inv_13137374641_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7882446881_mem : ((7882446881 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1621, 6053]
    (by decide +kernel)) inv_2155133_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8012284793_mem : ((8012284793 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61091]
    (by decide +kernel)) inv_175570519_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_223789698299_mem : ((223789698299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4519, 21799]
    (by decide +kernel)) inv_6094357_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_508198375511_mem : ((508198375511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1523]
    (by decide +kernel)) inv_223789698299_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8351865733_mem : ((8351865733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_508198375511_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9470329031_mem : ((9470329031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 53, 97, 691]
    (by decide +kernel)) inv_713743_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10977072419_mem : ((10977072419 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5023]
    (by decide +kernel)) inv_116669183_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_228659765779_mem : ((228659765779 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13901]
    (by decide +kernel)) inv_10977072419_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_99582748596691_mem : ((99582748596691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59, 9901]
    (by decide +kernel)) inv_228659765779_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_259845641219_mem : ((259845641219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_99582748596691_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11486682941_mem : ((11486682941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59] (by decide +kernel))
    inv_259845641219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148949996821_mem : ((148949996821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 6791]
    (by decide +kernel)) inv_3081456041_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15815727479_mem : ((15815727479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71] (by decide +kernel))
    inv_148949996821_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_73837195261_mem : ((73837195261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_4851071_mem) inv_20355287_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_128750851373_mem : ((128750851373 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [9337]
    (by decide +kernel)) inv_73837195261_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18328667653_mem : ((18328667653 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19]
    (by decide +kernel)) inv_128750851373_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19508584937_mem : ((19508584937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_479029_mem) inv_218070241_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_845546512121_mem : ((845546512121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13, 17, 41]
    (by decide +kernel)) inv_3569158027_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19738542209_mem : ((19738542209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5]
    (by decide +kernel)) inv_845546512121_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30913476701_mem : ((30913476701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4057, 12373]
    (by decide +kernel)) inv_821941_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36732356533_mem : ((36732356533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 587]
    (by decide +kernel)) inv_8351865733_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36752376137_mem : ((36752376137 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1789, 38189]
    (by decide +kernel)) inv_2880509_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_163508491093_mem : ((163508491093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 59, 101]
    (by decide +kernel)) inv_1669616369_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35640352131913_mem : ((35640352131913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 6143]
    (by decide +kernel)) inv_163508491093_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32993087691407_mem : ((32993087691407 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [619]
    (by decide +kernel)) inv_35640352131913_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_83871123566129_mem : ((83871123566129 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 83]
    (by decide +kernel)) inv_32993087691407_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_78160217041_mem : ((78160217041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_83871123566129_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_140994510127_mem : ((140994510127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3907, 4231]
    (by decide +kernel)) inv_11440697_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_187019475163_mem : ((187019475163 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_3486611_mem) inv_35902591_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_212294539099_mem : ((212294539099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 19, 307]
    (by decide +kernel)) inv_11486682941_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_306473647541_mem : ((306473647541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 3613]
    (by decide +kernel)) inv_6397337567_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_345615130339_mem : ((345615130339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 1879]
    (by decide +kernel)) inv_9470329031_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2044099912685797_mem : ((2044099912685797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 151, 5413]
    (by decide +kernel)) inv_36752376137_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_382122366529_mem : ((382122366529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2044099912685797_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_128909399113147_mem : ((128909399113147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [179] (by decide +kernel)) inv_639719_mem) inv_1510007209_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_672737917837_mem : ((672737917837 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_128909399113147_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_761510256589_mem : ((761510256589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 9467, 30829]
    (by decide +kernel)) inv_997949_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_762677108147_mem : ((762677108147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 31, 61]
    (by decide +kernel)) inv_30913476701_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1021243813529_mem : ((1021243813529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 233, 317, 461]
    (by decide +kernel)) inv_32120017_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19586040814969_mem : ((19586040814969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [13] (by decide +kernel)) inv_102077_mem) inv_19738542209_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_270032020756427_mem : ((270032020756427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [18401]
    (by decide +kernel)) inv_19586040814969_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2377279903013_mem : ((2377279903013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_270032020756427_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2109543916235869_mem : ((2109543916235869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [163] (by decide +kernel)) inv_1890379_mem) inv_36732356533_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3151709038201_mem : ((3151709038201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2109543916235869_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3278034059779_mem : ((3278034059779 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_45805129_mem) inv_383968909_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13063169030503_mem : ((13063169030503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 53233]
    (by decide +kernel)) inv_15815727479_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20997559373629_mem : ((20997559373629 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17317, 57847]
    (by decide +kernel)) inv_13988081_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22099009238671_mem : ((22099009238671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [283, 1867, 19421]
    (by decide +kernel)) inv_1437187_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23962809481309_mem : ((23962809481309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_125399437_mem) inv_1025271433_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32537159690489_mem : ((32537159690489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 17, 5147, 16619]
    (by decide +kernel)) inv_2304097_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10609026351326761_mem : ((10609026351326761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [197, 683, 7529]
    (by decide +kernel)) inv_6988663333_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_71944112647195211_mem : ((71944112647195211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3023]
    (by decide +kernel)) inv_10609026351326761_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_375453868188643_mem : ((375453868188643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_71944112647195211_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36738310288091_mem : ((36738310288091 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7]
    (by decide +kernel)) inv_375453868188643_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_167145961798601_mem : ((167145961798601 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 229, 3671]
    (by decide +kernel)) inv_212294539099_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59861965339459_mem : ((59861965339459 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [239]
    (by decide +kernel)) inv_167145961798601_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_67353896923877_mem : ((67353896923877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 401, 1153]
    (by decide +kernel)) inv_78160217041_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_259592083458617807_mem : ((259592083458617807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 17, 53, 379]
    (by decide +kernel)) inv_59861965339459_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7571737418370411523_mem : ((7571737418370411523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 2789]
    (by decide +kernel)) inv_259592083458617807_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9898312113158531_mem : ((9898312113158531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_7571737418370411523_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_162348061498127_mem : ((162348061498127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_9898312113158531_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_292161693966803_mem : ((292161693966803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_209543_mem) inv_187019475163_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_311236656660599_mem : ((311236656660599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [89, 257] (by decide +kernel)) inv_281833_mem) inv_32283859_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_393663064723361_mem : ((393663064723361 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 19, 59, 181, 769]
    (by decide +kernel)) inv_135097273_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_885338101681861_mem : ((885338101681861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [90907]
    (by decide +kernel)) inv_13063169030503_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2189190945098671_mem : ((2189190945098671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [311, 45737, 47819]
    (by decide +kernel)) inv_4317097_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7361671269975961_mem : ((7361671269975961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 1087, 3391]
    (by decide +kernel)) inv_140994510127_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10956415420048368937_mem : ((10956415420048368937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5, 7] (by decide +kernel)) inv_140880143_mem) inv_2377279903013_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8209102462573703_mem : ((8209102462573703 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_10956415420048368937_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24121767326795609_mem : ((24121767326795609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 313]
    (by decide +kernel)) inv_7361671269975961_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30159649650151319_mem : ((30159649650151319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 311, 1609]
    (by decide +kernel)) inv_762677108147_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_723856946971128967_mem : ((723856946971128967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 109, 11987]
    (by decide +kernel)) inv_67353896923877_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1550272310980747073_mem : ((1550272310980747073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 61]
    (by decide +kernel)) inv_723856946971128967_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44138622240710581_mem : ((44138622240710581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_1550272310980747073_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153571130206847543_mem : ((153571130206847543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 317]
    (by decide +kernel)) inv_8209102462573703_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_223834027515380411_mem : ((223834027515380411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [53, 167, 911] (by decide +kernel)) inv_3203869_mem) inv_5810953_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2108853480477895757_mem : ((2108853480477895757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [2857] (by decide +kernel)) inv_164449_mem) inv_23962809481309_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6789197319696977707_mem : ((6789197319696977707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [173] (by decide +kernel)) inv_9527879_mem) inv_22099009238671_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7102891545227516029_mem : ((7102891545227516029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 311, 431, 1051,
    2003] (by decide +kernel)) inv_4343620019_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7570781727835552489_mem : ((7570781727835552489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 193]
    (by decide +kernel)) inv_6789197319696977707_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14770036095525607489_mem : ((14770036095525607489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 1523]
    (by decide +kernel)) inv_223834027515380411_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_185580572643901359829_mem : ((185580572643901359829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [17] (by decide +kernel)) inv_165047_mem) inv_44138622240710581_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3735682571541517895581_mem : ((3735682571541517895581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_306473647541_mem) inv_32537159690489_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_351612766891488544471_mem : ((351612766891488544471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 101]
    (by decide +kernel)) inv_3735682571541517895581_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_632876642653543821989_mem : ((632876642653543821989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 83, 27367, 29167]
    (by decide +kernel)) inv_345615130339_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3714369483571344057659_mem : ((3714369483571344057659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 953, 10459, 50311]
    (by decide +kernel)) inv_382122366529_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1561115156334501897991_mem : ((1561115156334501897991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 41]
    (by decide +kernel)) inv_3714369483571344057659_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_29267417621528617715293_mem : ((29267417621528617715293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [25147]
    (by decide +kernel)) inv_1561115156334501897991_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_743345766283844374243_mem : ((743345766283844374243 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_29267417621528617715293_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2497861129479318922001_mem : ((2497861129479318922001 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [29] (by decide +kernel)) inv_18328667653_mem) inv_3151709038201_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4509203916748421693107_mem : ((4509203916748421693107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 23, 1171, 87589]
    (by decide +kernel)) inv_393663064723361_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16554731644145054943559_mem : ((16554731644145054943559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [181, 1433, 36749, 47111,
    56509] (by decide +kernel)) inv_3500327_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_75440986753394807859023_mem : ((75440986753394807859023 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 23, 37, 78853]
    (by decide +kernel)) inv_30159649650151319_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_83618730694924154163689_mem : ((83618730694924154163689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 263, 617, 2053,
    10847] (by decide +kernel)) inv_672737917837_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_71016419301900161638133773_mem : ((71016419301900161638133773 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 67, 58733]
    (by decide +kernel)) inv_743345766283844374243_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48926465588023174033873694159_mem :
    ((48926465588023174033873694159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [367, 1259]
    (by decide +kernel)) inv_71016419301900161638133773_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1132350415972211636890543918651_mem :
    ((1132350415972211636890543918651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 2213]
    (by decide +kernel)) inv_48926465588023174033873694159_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2648477452790096872935723679369087219_mem :
    ((2648477452790096872935723679369087219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_1565517367_mem) inv_1132350415972211636890543918651_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_922428537063011580844835172022351178982289997_mem :
    ((922428537063011580844835172022351178982289997 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 35759] (by decide +kernel)) inv_1185307_mem)
    inv_2648477452790096872935723679369087219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_441364697666681527891045912497478835018913381633925387_mem :
    ((441364697666681527891045912497478835018913381633925387 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel)) inv_141121_mem) inv_2262643_mem)
    inv_922428537063011580844835172022351178982289997_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8329909903780398456459553439626832142318266388443069878448155907_mem :
    ((8329909903780398456459553439626832142318266388443069878448155907 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [1601] (by decide +kernel)) inv_7882446881_mem)
    inv_441364697666681527891045912497478835018913381633925387_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p17048203623176217203_mem :
    (((17048203623176217203727919120 * 10 ^ 100 +
      53948165868308600823459638680333693407651082220532 * 10 ^ 50 +
      88601116263316075298208530753033336514658305551497 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 197]
    (by decide +kernel)) inv_34191523_mem) inv_311236656660599_mem) inv_351612766891488544471_mem)
    inv_75440986753394807859023_mem)
    inv_8329909903780398456459553439626832142318266388443069878448155907_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p71957299041423450399_mem :
    (((71957299041423450399694846 * 10 ^ 150 +
      16854448899130295427184870806037871558087068685491 * 10 ^ 100 +
      85432466866477363572941264813882114241941567891237 * 10 ^ 50 +
      27175647943176382371415958031142611267868318880223 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1061, 3527] (by decide +kernel))
    inv_2354633_mem) inv_153571130206847543_mem) inv_185580572643901359829_mem)
    inv_p17048203623176217203_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p82235026093844903083_mem :
    (((822350260938449030838844 * 10 ^ 200 +
      75782097778092499446372569598144267076655538137454 * 10 ^ 150 +
      68625811940924245290902605846609526185572566595131 * 10 ^ 100 +
      13509838434079796942146796943999282048581496328118 * 10 ^ 50 +
      23892585262271060122165319615376323657799931447401 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_36738310288091_mem) inv_885338101681861_mem) inv_83618730694924154163689_mem)
    inv_p71957299041423450399_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p75300243566749684304_mem :
    (((7530024356674968430401151386000534465479340681 * 10 ^ 250 +
      37796357962258651058904322643895120737155466403100 * 10 ^ 200 +
      16747681073445789527889586964347169792139019917850 * 10 ^ 150 +
      19414688169271044524534965633891344787009719727993 * 10 ^ 100 +
      1221599186432793342708986270085737377443191012140 * 10 ^ 50 +
      60879199886225761166559080468294152546242613280119 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel)) inv_213043_mem)
    inv_1021243813529_mem) inv_162348061498127_mem) inv_4509203916748421693107_mem)
    inv_16554731644145054943559_mem)
    inv_p82235026093844903083_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1025) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p32099819066596041255_mem :
    (((32099819066596041255575 * 10 ^ 350 +
      60626725119722113352242935790146956002461888589101 * 10 ^ 300 +
      99235544212324409780948876054572507657357689355347 * 10 ^ 250 +
      50723972897005145257378294027336356454286702484134 * 10 ^ 200 +
      51170212928797653389793776218629724822063427665382 * 10 ^ 150 +
      96766501799871426202219830158767676866954493647267 * 10 ^ 100 +
      67596788793999010299772153476589102291994127112314 * 10 ^ 50 +
      60695824720649901518201724245095653023236426318887 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [8779, 47819]
    (by decide +kernel)) inv_866471_mem) inv_141078673_mem) inv_8012284793_mem)
    inv_761510256589_mem) inv_24121767326795609_mem) inv_7570781727835552489_mem)
    inv_p75300243566749684304_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p28099879361008132652_mem :
    (((2809987936100813 * 10 ^ 400 +
      26529933707490399715483101023301189438853509465356 * 10 ^ 350 +
      30908267371908709777703035682333665084236312221800 * 10 ^ 300 +
      57855207552114287028149634816150533686455206743617 * 10 ^ 250 +
      58188030486880291899516505815547625400486086263175 * 10 ^ 200 +
      58501326157490823086081743699260014787236439973740 * 10 ^ 150 +
      98355600935036587426460158796689714669007889360679 * 10 ^ 100 +
      40643359247113254403693373514859381388627045217105 * 10 ^ 50 +
      65816092383838710195123745613674308930539524816659 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19]
    (by decide +kernel)) inv_18747361_mem) inv_30141851_mem) inv_3278034059779_mem)
    inv_2108853480477895757_mem)
    inv_p32099819066596041255_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p13887649752801503429_mem :
    (((1388 * 10 ^ 450 +
      76497528015034297879520582800292103379055861153218 * 10 ^ 400 +
      3167526157650611186670088633876589053091509351266 * 10 ^ 350 +
      7744127248032662185443488443432542268169260956767 * 10 ^ 300 +
      96344228687586608155765015751364357513760866401651 * 10 ^ 250 +
      88185287181714320077143274457646175402773302077144 * 10 ^ 200 +
      14205157582254775108466449889409118726410323097707 * 10 ^ 150 +
      32247118006459650330792470945635748043045259074488 * 10 ^ 100 +
      28557969379173411111844052437551426309048833188017 * 10 ^ 50 +
      13569323068590006640925260222302933282980075548547 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [293, 2411] (by decide +kernel))
    inv_193383329_mem) inv_20997559373629_mem) inv_292161693966803_mem)
    inv_p28099879361008132652_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p50000561966995232181_mem :
    (((500005 * 10 ^ 500 +
      61966995232181885010489879387445409292960909224520 * 10 ^ 450 +
      80952841402243600481493332803228812089088457411033 * 10 ^ 400 +
      70516224382242503355526284029653855672882041118539 * 10 ^ 350 +
      46662617285980916460341469424689241914128400426191 * 10 ^ 300 +
      63432923454385282239296498288570632323508103884904 * 10 ^ 250 +
      70582205923362823974195773272646287944997499916532 * 10 ^ 200 +
      45376282240963166178563802588080212046021690576253 * 10 ^ 150 +
      14422914108402280424208418532929032034877434963529 * 10 ^ 100 +
      56442973249511518694281561551782534080815440183317 * 10 ^ 50 +
      59690630543989179954348625901028381730903355779929 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand []
    (by decide +kernel)) inv_881939_mem) inv_19508584937_mem) inv_7102891545227516029_mem)
    inv_2497861129479318922001_mem)
    inv_p13887649752801503429_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p29174113431255000551_mem :
    (((291741134312550 * 10 ^ 550 +
      551359562068196431005290399575243706354631871444 * 10 ^ 500 +
      22134757989357539060376170417066722878174974251897 * 10 ^ 450 +
      34173046251796855212176233131019735120794828313278 * 10 ^ 400 +
      69854887319937077625827262058282705716467231700682 * 10 ^ 350 +
      88938761749117224656174448064511088665159159425914 * 10 ^ 300 +
      5274207066051129743828726818680458590876939143730 * 10 ^ 250 +
      7164513593189778855501686619798375986914461999295 * 10 ^ 200 +
      18728324717218353038130956609333756054669254194627 * 10 ^ 150 +
      45340326620246545746593235445282947952004226481960 * 10 ^ 100 +
      36663088168555894029787605731701299070111559202029 * 10 ^ 50 +
      62899048857793761925695229012367541207245916837993 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11,
    16487] (by decide +kernel)) inv_161706641_mem) inv_2178439061_mem)
    inv_14770036095525607489_mem) inv_632876642653543821989_mem)
    inv_p50000561966995232181_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1012) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_2011_mem : ((((2 ^ 2011 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17737]
    (by decide +kernel)) inv_1982633_mem) inv_1231736147_mem) inv_2409313849_mem)
    inv_2189190945098671_mem)
    inv_p29174113431255000551_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1009) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem wild_le_two_thousand_eleven (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 2011) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 2005 ∨ j = 2011) with h | rfl
  · exact wild_le_two_thousand_five j hj hj7 h
  · exact inv_two_pow_2011_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^2022)`. -/
theorem mem_of_forall_lt_two_pow_2022 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 2022 ≠ 2 ^ 2022 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 2011) (by norm_num)
    wild_le_two_thousand_eleven hx ?_ ih
  intro hd
  rw [show 2011 + 11 = 2022 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^2022)`. -/
theorem exists_least_not_mem_two_pow_2022 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 2022 = 2 ^ 2022 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_2022 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^2022 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_2022 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 2022 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_2022 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 2022 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
