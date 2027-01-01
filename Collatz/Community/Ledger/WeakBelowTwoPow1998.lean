import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow1992

/-! # The weak 3x + 1 conjecture below `2^1998`

Continues `WeakBelowTwoPow1992` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 1987` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 1987`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_thousand_ninehundred_eightyseven`:
  `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 1987`;
* `mem_of_forall_lt_two_pow_1998`: the induction step holds outside the class `-1 (mod 2^1998)`;
* `mem_of_lt_two_pow_1998`: every positive integer below `2^1998 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_1998`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^1998)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_3196639_mem : ((3196639 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 31, 613, 9781] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27090797_mem : ((27090797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11311]
    (by decide +kernel)) inv_3196639_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_101489_mem : ((101489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_27090797_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10562897_mem : ((10562897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 61, 5903, 15739] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35515637_mem : ((35515637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 643]
    (by decide +kernel)) inv_10562897_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_113093_mem : ((113093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_35515637_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_464617_mem : ((464617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17123, 72647] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_118873_mem : ((118873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 137]
    (by decide +kernel)) inv_464617_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_61760329_mem : ((61760329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43, 3407]
    (by decide +kernel)) inv_113093_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6649760947_mem : ((6649760947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 8861]
    (by decide +kernel)) inv_61760329_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9944807_mem : ((9944807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_6649760947_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33771319_mem : ((33771319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 911]
    (by decide +kernel)) inv_9944807_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_119831_mem : ((119831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_33771319_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_273367_mem : ((273367 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 83, 101, 7937] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_126323_mem : ((126323 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2467]
    (by decide +kernel)) inv_273367_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_714341_mem : ((714341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 449, 38723] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_601522043_mem : ((601522043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [227, 4951]
    (by decide +kernel)) inv_714341_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_51714452501_mem : ((51714452501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 8237]
    (by decide +kernel)) inv_601522043_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13918178941_mem : ((13918178941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19]
    (by decide +kernel)) inv_51714452501_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5214103_mem : ((5214103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_13918178941_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_130223_mem : ((130223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_5214103_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1417979_mem : ((1417979 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 59, 103, 223, 401] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_173996489_mem : ((173996489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 6211]
    (by decide +kernel)) inv_1417979_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_130367_mem : ((130367 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_173996489_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_135701_mem : ((135701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31, 37]
    (by decide +kernel)) inv_126323_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_797591_mem : ((797591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 617]
    (by decide +kernel)) inv_101489_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_880109_mem : ((880109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 137]
    (by decide +kernel)) inv_797591_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_135841_mem : ((135841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103]
    (by decide +kernel)) inv_880109_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_518207_mem : ((518207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [181, 1069, 14341] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_140423_mem : ((140423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1451]
    (by decide +kernel)) inv_518207_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12666427_mem : ((12666427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 56431]
    (by decide +kernel)) inv_119831_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_146369_mem : ((146369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_12666427_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56649119_mem : ((56649119 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 271, 2339, 8537] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6577438327769_mem : ((6577438327769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73, 163, 26177]
    (by decide +kernel)) inv_56649119_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15177947168117_mem : ((15177947168117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1543]
    (by decide +kernel)) inv_6577438327769_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56860441439_mem : ((56860441439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_15177947168117_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_29631764933437_mem : ((29631764933437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 10433]
    (by decide +kernel)) inv_56860441439_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11100811039_mem : ((11100811039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_29631764933437_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_692159292679_mem : ((692159292679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43, 389]
    (by decide +kernel)) inv_11100811039_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_782828011213_mem : ((782828011213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3019]
    (by decide +kernel)) inv_692159292679_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15174101609_mem : ((15174101609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_782828011213_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11369207_mem : ((11369207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15174101609_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10561157_mem : ((10561157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 89]
    (by decide +kernel)) inv_11369207_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_120957427_mem : ((120957427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7643]
    (by decide +kernel)) inv_10561157_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11968632166279_mem : ((11968632166279 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 97, 7039]
    (by decide +kernel)) inv_120957427_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196695648151_mem : ((196695648151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_11968632166279_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_191642783799121_mem : ((191642783799121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [457, 1427]
    (by decide +kernel)) inv_196695648151_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4416832767171491_mem : ((4416832767171491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 29, 41]
    (by decide +kernel)) inv_191642783799121_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6618630520237_mem : ((6618630520237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4416832767171491_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_151351829483521_mem : ((151351829483521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 829]
    (by decide +kernel)) inv_6618630520237_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_113400471641_mem : ((113400471641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_151351829483521_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_847115077_mem : ((847115077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_113400471641_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_158359_mem : ((158359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_847115077_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14312707_mem : ((14312707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [1009, 1481, 12809] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_166219_mem : ((166219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_14312707_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_192529_mem : ((192529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 17, 31, 14341] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196171_mem : ((196171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [103, 293, 8719] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1161757_mem : ((1161757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [18427, 42073] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2021743_mem : ((2021743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [9337]
    (by decide +kernel)) inv_1161757_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_209927_mem : ((209927 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139]
    (by decide +kernel)) inv_2021743_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_234585721_mem : ((234585721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 211, 2557, 52861] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_80010403703_mem : ((80010403703 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 4159]
    (by decide +kernel)) inv_234585721_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_835098647_mem : ((835098647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_80010403703_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6848473_mem : ((6848473 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_835098647_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_218077_mem : ((218077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_6848473_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20264401_mem : ((20264401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [401, 3967, 8501] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_258113_mem : ((258113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_20264401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10570477_mem : ((10570477 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 23, 1217, 46049] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148015631_mem : ((148015631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23, 163]
    (by decide +kernel)) inv_10570477_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2966597_mem : ((2966597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107]
    (by decide +kernel)) inv_148015631_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_267613_mem : ((267613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11]
    (by decide +kernel)) inv_2966597_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9066691_mem : ((9066691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [107, 167, 877, 1549] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3366043_mem : ((3366043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [991]
    (by decide +kernel)) inv_9066691_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_269317_mem : ((269317 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107]
    (by decide +kernel)) inv_3366043_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1403833_mem : ((1403833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 29, 53, 139, 877] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_98655463_mem : ((98655463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 12163]
    (by decide +kernel)) inv_1403833_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2003021281_mem : ((2003021281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 797]
    (by decide +kernel)) inv_98655463_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20968817_mem : ((20968817 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_2003021281_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_319623041_mem : ((319623041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 11, 53]
    (by decide +kernel)) inv_20968817_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_356360727078457_mem : ((356360727078457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [149, 631, 15859]
    (by decide +kernel)) inv_319623041_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_531352972781_mem : ((531352972781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_356360727078457_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_793854043_mem : ((793854043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_531352972781_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15623499611_mem : ((15623499611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [26267]
    (by decide +kernel)) inv_793854043_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_222412457_mem : ((222412457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_15623499611_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23089663_mem : ((23089663 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [557]
    (by decide +kernel)) inv_222412457_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1017647_mem : ((1017647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59] (by decide +kernel))
    inv_23089663_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_276587_mem : ((276587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1451]
    (by decide +kernel)) inv_1017647_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_53526296059_mem : ((53526296059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 23, 29, 43, 7639, 9619] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_400246481_mem : ((400246481 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_53526296059_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_299287_mem : ((299287 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_400246481_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1575437581_mem : ((1575437581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 1367, 3851, 4871] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1174531_mem : ((1174531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1575437581_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_327491_mem : ((327491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 17]
    (by decide +kernel)) inv_1174531_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_354323_mem : ((354323 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [71, 739, 9013] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_363401_mem : ((363401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13331, 72911] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1014451_mem : ((1014451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [157, 1721, 5021] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1105207_mem : ((1105207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 139, 1627, 2609] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_359787979_mem : ((359787979 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 73, 2663, 42589] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21937406268707_mem : ((21937406268707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [37] (by decide +kernel)) inv_1105207_mem) inv_359787979_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_386260524961_mem : ((386260524961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_21937406268707_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_288828907_mem : ((288828907 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_386260524961_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153207083_mem : ((153207083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1423]
    (by decide +kernel)) inv_288828907_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1320091_mem : ((1320091 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_153207083_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41138266511_mem : ((41138266511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [41] (by decide +kernel)) inv_1014451_mem) inv_1320091_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84593893_mem : ((84593893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_41138266511_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10721393_mem : ((10721393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_84593893_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12478838302597_mem : ((12478838302597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [191, 1319, 6197]
    (by decide +kernel)) inv_10721393_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2337444737_mem : ((2337444737 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_12478838302597_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1946515237_mem : ((1946515237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1117]
    (by decide +kernel)) inv_2337444737_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_364607_mem : ((364607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1946515237_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_369947_mem : ((369947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 769]
    (by decide +kernel)) inv_258113_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_370571_mem : ((370571 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1361]
    (by decide +kernel)) inv_363401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_379837_mem : ((379837 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [8573, 29567] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_219540427_mem : ((219540427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 59, 881, 1093, 2063] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2343747583_mem : ((2343747583 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 23, 59]
    (by decide +kernel)) inv_219540427_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_415863761_mem : ((415863761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 17]
    (by decide +kernel)) inv_2343747583_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_388319_mem : ((388319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_415863761_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_513134131_mem : ((513134131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [67, 823, 2113, 2939] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_767399_mem : ((767399 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_513134131_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_271128401_mem : ((271128401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31, 43, 283]
    (by decide +kernel)) inv_767399_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_404267_mem : ((404267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_271128401_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_418009_mem : ((418009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [97, 491, 5857] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_427439_mem : ((427439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 19, 47, 67, 1907] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_443161_mem : ((443161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11329, 52313] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_348012331_mem : ((348012331 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [71, 79, 463, 59797] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_521497_mem : ((521497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_348012331_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_858628039_mem : ((858628039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 61, 5659, 60661] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_715665617_mem : ((715665617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 43]
    (by decide +kernel)) inv_858628039_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_536213_mem : ((536213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_715665617_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_126632717_mem : ((126632717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 34183]
    (by decide +kernel)) inv_521497_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1256799671_mem : ((1256799671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 10597]
    (by decide +kernel)) inv_126632717_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_544278379_mem : ((544278379 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 17]
    (by decide +kernel)) inv_1256799671_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7838503139_mem : ((7838503139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 1483]
    (by decide +kernel)) inv_544278379_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_738530297_mem : ((738530297 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [503]
    (by decide +kernel)) inv_7838503139_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_552241_mem : ((552241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_738530297_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_580837_mem : ((580837 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 37, 397, 8461] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2285357_mem : ((2285357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [197, 1801, 8597] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16615036981_mem : ((16615036981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [991, 9811]
    (by decide +kernel)) inv_2285357_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3096739_mem : ((3096739 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_16615036981_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3285283_mem : ((3285283 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1423]
    (by decide +kernel)) inv_3096739_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_623353_mem : ((623353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [127]
    (by decide +kernel)) inv_3285283_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_630493_mem : ((630493 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [677]
    (by decide +kernel)) inv_623353_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2411729_mem : ((2411729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 389, 821, 919] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_632087_mem : ((632087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [701]
    (by decide +kernel)) inv_2411729_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_651437_mem : ((651437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13933, 31357] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6873613_mem : ((6873613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 3709, 85717] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5057651_mem : ((5057651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 197]
    (by decide +kernel)) inv_6873613_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_123122981_mem : ((123122981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [32491]
    (by decide +kernel)) inv_5057651_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2229174781_mem : ((2229174781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 1559]
    (by decide +kernel)) inv_123122981_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_62349174913_mem : ((62349174913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 193]
    (by decide +kernel)) inv_2229174781_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_76244222609_mem : ((76244222609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1637]
    (by decide +kernel)) inv_62349174913_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20022677341_mem : ((20022677341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [701]
    (by decide +kernel)) inv_76244222609_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7501003_mem : ((7501003 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_20022677341_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14751339209_mem : ((14751339209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1123, 9349]
    (by decide +kernel)) inv_7501003_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_110194267_mem : ((110194267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_14751339209_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1394614879649_mem : ((1394614879649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1949, 34667]
    (by decide +kernel)) inv_110194267_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2599307057_mem : ((2599307057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1394614879649_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48688319_mem : ((48688319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_2599307057_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_366603343_mem : ((366603343 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101, 199]
    (by decide +kernel)) inv_48688319_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10406569_mem : ((10406569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_366603343_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_57689603_mem : ((57689603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 181]
    (by decide +kernel)) inv_10406569_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1859992621_mem : ((1859992621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89, 967]
    (by decide +kernel)) inv_57689603_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_695411_mem : ((695411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1859992621_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_440451247_mem : ((440451247 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 29, 37, 1433, 10061] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1559749073_mem : ((1559749073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 19]
    (by decide +kernel)) inv_440451247_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1456439_mem : ((1456439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1559749073_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_720241_mem : ((720241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [331]
    (by decide +kernel)) inv_1456439_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_241023941_mem : ((241023941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 29, 61, 7937, 18329] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_765203_mem : ((765203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_241023941_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_804751_mem : ((804751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [71, 271, 56101] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_897443_mem : ((897443 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [67, 1709, 41843] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_899681_mem : ((899681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 13, 29]
    (by decide +kernel)) inv_140423_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11191847_mem : ((11191847 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [25717]
    (by decide +kernel)) inv_580837_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_961451_mem : ((961451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23]
    (by decide +kernel)) inv_11191847_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_633872819_mem : ((633872819 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 11, 97, 4549, 31849] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_150158863_mem : ((150158863 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 41]
    (by decide +kernel)) inv_633872819_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84914387_mem : ((84914387 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3019]
    (by decide +kernel)) inv_150158863_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1392731_mem : ((1392731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_84914387_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1483019_mem : ((1483019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 3391, 63103] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6330679_mem : ((6330679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [509, 691, 24071] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1527497_mem : ((1527497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 19]
    (by decide +kernel)) inv_6330679_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_77521679_mem : ((77521679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 7, 7, 139, 233, 3733] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12826981_mem : ((12826981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [443]
    (by decide +kernel)) inv_77521679_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10741319_mem : ((10741319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 59]
    (by decide +kernel)) inv_12826981_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1782619_mem : ((1782619 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [443]
    (by decide +kernel)) inv_10741319_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1881263_mem : ((1881263 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [109, 139]
    (by decide +kernel)) inv_166219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2008063_mem : ((2008063 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 79]
    (by decide +kernel)) inv_135701_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2136707_mem : ((2136707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [61, 3511, 6691] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_54806699705753_mem : ((54806699705753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 75521, 81931]
    (by decide +kernel)) inv_695411_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_204299327929_mem : ((204299327929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_54806699705753_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_990019109_mem : ((990019109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_204299327929_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_888946441_mem : ((888946441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [601]
    (by decide +kernel)) inv_990019109_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2548210039_mem : ((2548210039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 769]
    (by decide +kernel)) inv_888946441_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_169107907_mem : ((169107907 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 71]
    (by decide +kernel)) inv_2548210039_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_188839115791_mem : ((188839115791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 349, 389]
    (by decide +kernel)) inv_169107907_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1341454337_mem : ((1341454337 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_188839115791_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26054143_mem : ((26054143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_1341454337_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2956963397_mem : ((2956963397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 6899]
    (by decide +kernel)) inv_26054143_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2208887_mem : ((2208887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2956963397_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3147038561_mem : ((3147038561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 167, 3251]
    (by decide +kernel)) inv_536213_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2357921_mem : ((2357921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3147038561_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2657843_mem : ((2657843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 109, 193, 9133] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5528461_mem : ((5528461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17627]
    (by decide +kernel)) inv_209927_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2686219_mem : ((2686219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1297]
    (by decide +kernel)) inv_5528461_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3407771_mem : ((3407771 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 61]
    (by decide +kernel)) inv_2136707_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43352893_mem : ((43352893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [347, 5639]
    (by decide +kernel)) inv_118873_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3425999_mem : ((3425999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_43352893_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4081867_mem : ((4081867 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 97]
    (by decide +kernel)) inv_804751_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4098613_mem : ((4098613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 10391, 24001] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4173409_mem : ((4173409 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [59, 619, 76259] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4853599_mem : ((4853599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 61, 89, 97, 199] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_411661111_mem : ((411661111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 23873]
    (by decide +kernel)) inv_267613_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_610089169_mem : ((610089169 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 43]
    (by decide +kernel)) inv_411661111_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_625783271_mem : ((625783271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 37]
    (by decide +kernel)) inv_610089169_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2651826731_mem : ((2651826731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [22691]
    (by decide +kernel)) inv_625783271_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_261771857_mem : ((261771857 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 31]
    (by decide +kernel)) inv_2651826731_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4903319_mem : ((4903319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_261771857_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5349437593273_mem : ((5349437593273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 373, 1453, 6907]
    (by decide +kernel)) inv_765203_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_773700964037_mem : ((773700964037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_5349437593273_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32654958517_mem : ((32654958517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [113]
    (by decide +kernel)) inv_773700964037_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6086287_mem : ((6086287 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_32654958517_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10209007_mem : ((10209007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 33871, 73361] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_644536631_mem : ((644536631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [84263]
    (by decide +kernel)) inv_10209007_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6727271_mem : ((6727271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_644536631_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_54552229_mem : ((54552229 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7523]
    (by decide +kernel)) inv_4853599_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15637673_mem : ((15637673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [769]
    (by decide +kernel)) inv_54552229_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9926837_mem : ((9926837 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3389]
    (by decide +kernel)) inv_15637673_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_124521053_mem : ((124521053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 673]
    (by decide +kernel)) inv_2975243_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14327207561_mem : ((14327207561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 61, 101]
    (by decide +kernel)) inv_124521053_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10734671_mem : ((10734671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_14327207561_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_99130464709_mem : ((99130464709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [797, 2243, 6709, 22063] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36952211_mem : ((36952211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_99130464709_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11432779_mem : ((11432779 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 83]
    (by decide +kernel)) inv_36952211_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12341603_mem : ((12341603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 9293, 61121] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_68958289_mem : ((68958289 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 29, 5449]
    (by decide +kernel)) inv_212851_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20896321_mem : ((20896321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1621]
    (by decide +kernel)) inv_68958289_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_67781267_mem : ((67781267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17317]
    (by decide +kernel)) inv_20896321_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13381891_mem : ((13381891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 31]
    (by decide +kernel)) inv_67781267_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13424459_mem : ((13424459 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 5, 5, 7, 43, 76421] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2672574283_mem : ((2672574283 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [619, 1877]
    (by decide +kernel)) inv_12341603_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13947331_mem : ((13947331 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_2672574283_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24002197_mem : ((24002197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 8563]
    (by decide +kernel)) inv_299287_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21757607929_mem : ((21757607929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59, 10253]
    (by decide +kernel)) inv_24002197_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20230662917_mem : ((20230662917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 73]
    (by decide +kernel)) inv_21757607929_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15112547_mem : ((15112547 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_20230662917_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_923679637_mem : ((923679637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 1721, 2833, 3623] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17215699_mem : ((17215699 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_923679637_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20731231_mem : ((20731231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 11, 29]
    (by decide +kernel)) inv_13947331_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20844721_mem : ((20844721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 1979]
    (by decide +kernel)) inv_369947_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22562777_mem : ((22562777 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 1181]
    (by decide +kernel)) inv_418009_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1425899243_mem : ((1425899243 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 37, 61, 857, 15901] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28044347_mem : ((28044347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_1425899243_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6074765821_mem : ((6074765821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13, 37, 4789]
    (by decide +kernel)) inv_404267_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28305631_mem : ((28305631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_6074765821_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_151237608941_mem : ((151237608941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 37, 24373]
    (by decide +kernel)) inv_4081867_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_225952603_mem : ((225952603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_151237608941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1744755889_mem : ((1744755889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5153]
    (by decide +kernel)) inv_225952603_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_231535697_mem : ((231535697 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_1744755889_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_247793273191_mem : ((247793273191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 37589]
    (by decide +kernel)) inv_231535697_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6201001981_mem : ((6201001981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_247793273191_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8922845383_mem : ((8922845383 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 167]
    (by decide +kernel)) inv_6201001981_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31692559_mem : ((31692559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_8922845383_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23861702327_mem : ((23861702327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 929, 3049]
    (by decide +kernel)) inv_158359_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35685497_mem : ((35685497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_23861702327_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33659158199_mem : ((33659158199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 13, 67, 33469, 59567] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_50438299_mem : ((50438299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_33659158199_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196576304621_mem : ((196576304621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 31, 631, 6211, 69661] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_146552911_mem : ((146552911 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_196576304621_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_51024013_mem : ((51024013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [467]
    (by decide +kernel)) inv_146552911_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_51775027_mem : ((51775027 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29, 71]
    (by decide +kernel)) inv_13424459_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48621195859_mem : ((48621195859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [457, 1091, 4289, 15173] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_420599942976989_mem : ((420599942976989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [137, 181, 467]
    (by decide +kernel)) inv_48621195859_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_313568545957_mem : ((313568545957 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_420599942976989_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58735367_mem : ((58735367 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_313568545957_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_61463089_mem : ((61463089 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11, 137]
    (by decide +kernel)) inv_9926837_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_80813729_mem : ((80813729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 17, 6211]
    (by decide +kernel)) inv_146369_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_88278847_mem : ((88278847 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 859, 2677, 4099] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4900337833_mem : ((4900337833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 113, 21491]
    (by decide +kernel)) inv_269317_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_106157717_mem : ((106157717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_4900337833_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_119308369_mem : ((119308369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 683, 773, 60623] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_841938513733_mem : ((841938513733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31, 37, 14563]
    (by decide +kernel)) inv_6727271_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_322297826547381709_mem : ((322297826547381709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5003, 51061]
    (by decide +kernel)) inv_841938513733_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_240281679831547_mem : ((240281679831547 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_322297826547381709_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_129982547081701_mem : ((129982547081701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19]
    (by decide +kernel)) inv_240281679831547_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_49571266082357_mem : ((49571266082357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [509]
    (by decide +kernel)) inv_129982547081701_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31960095752149_mem : ((31960095752149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1721]
    (by decide +kernel)) inv_49571266082357_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2566593643536589_mem : ((2566593643536589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53591]
    (by decide +kernel)) inv_31960095752149_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_961511105221_mem : ((961511105221 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2566593643536589_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_180103229_mem : ((180103229 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_961511105221_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_999249059_mem : ((999249059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1481]
    (by decide +kernel)) inv_180103229_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_134015171_mem : ((134015171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [179]
    (by decide +kernel)) inv_999249059_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148478479_mem : ((148478479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 113, 15017, 23473] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5350633501_mem : ((5350633501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [3823, 18371, 50993] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15376001760279157_mem : ((15376001760279157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [29567] (by decide +kernel)) inv_130367_mem) inv_5350633501_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5743028545921_mem : ((5743028545921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15376001760279157_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4302968441_mem : ((4302968441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5743028545921_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_160398923_mem : ((160398923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_4302968441_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_193448603_mem : ((193448603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [263, 5569]
    (by decide +kernel)) inv_354323_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_199405669_mem : ((199405669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 2297]
    (by decide +kernel)) inv_3407771_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_219324557_mem : ((219324557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [59, 52783, 93997] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2596727453_mem : ((2596727453 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 103, 271]
    (by decide +kernel)) inv_1782619_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_229379747_mem : ((229379747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 43]
    (by decide +kernel)) inv_2596727453_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_252443839_mem : ((252443839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 1483]
    (by decide +kernel)) inv_2686219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_445344932299_mem : ((445344932299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1373, 2039]
    (by decide +kernel)) inv_106157717_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11154551182542811_mem : ((11154551182542811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1181, 14153]
    (by decide +kernel)) inv_445344932299_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_258310074695339_mem : ((258310074695339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_11154551182542811_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_387078034009_mem : ((387078034009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_258310074695339_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_290018507_mem : ((290018507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_387078034009_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_459044427884243_mem : ((459044427884243 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [73, 193] (by decide +kernel)) inv_218077_mem) inv_199405669_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28546968667127_mem : ((28546968667127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83] (by decide +kernel))
    inv_459044427884243_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11491126298229131_mem : ((11491126298229131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 22621]
    (by decide +kernel)) inv_28546968667127_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1134332584759007_mem : ((1134332584759007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 31]
    (by decide +kernel)) inv_11491126298229131_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_370719999376543_mem : ((370719999376543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 7]
    (by decide +kernel)) inv_1134332584759007_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7593846208565069_mem : ((7593846208565069 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13697]
    (by decide +kernel)) inv_370719999376543_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5661416159467_mem : ((5661416159467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_7593846208565069_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8466724067_mem : ((8466724067 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5661416159467_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3162025663361231_mem : ((3162025663361231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 17, 43, 26357]
    (by decide +kernel)) inv_8466724067_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4738300194847_mem : ((4738300194847 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3162025663361231_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17163679973941_mem : ((17163679973941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 13, 23]
    (by decide +kernel)) inv_4738300194847_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3198996019_mem : ((3198996019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_17163679973941_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8558829329_mem : ((8558829329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1789]
    (by decide +kernel)) inv_3198996019_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21482576113_mem : ((21482576113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 67]
    (by decide +kernel)) inv_8558829329_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_212423949209_mem : ((212423949209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 31, 61]
    (by decide +kernel)) inv_21482576113_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_413369811521_mem : ((413369811521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 521]
    (by decide +kernel)) inv_212423949209_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_309717641_mem : ((309717641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_413369811521_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_346292257_mem : ((346292257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [151, 7949]
    (by decide +kernel)) inv_192529_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_382364711_mem : ((382364711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 34757]
    (by decide +kernel)) inv_388319_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_457966529_mem : ((457966529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103, 10067]
    (by decide +kernel)) inv_2357921_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5265230969_mem : ((5265230969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 30983]
    (by decide +kernel)) inv_13381891_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6397806823_mem : ((6397806823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 13]
    (by decide +kernel)) inv_5265230969_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46343815940629327073087_mem : ((46343815940629327073087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5689, 81527] (by decide +kernel)) inv_20844721_mem) inv_6397806823_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_95014036160584480207_mem : ((95014036160584480207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_46343815940629327073087_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16079661686222174707_mem : ((16079661686222174707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [227]
    (by decide +kernel)) inv_95014036160584480207_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24095397132201061_mem : ((24095397132201061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_16079661686222174707_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4513373588699_mem : ((4513373588699 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_24095397132201061_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2798314169317_mem : ((2798314169317 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 331]
    (by decide +kernel)) inv_4513373588699_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_524159747_mem : ((524159747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2798314169317_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_598580831_mem : ((598580831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_327491_mem) inv_4903319_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_676967899_mem : ((676967899 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [787, 797]
    (by decide +kernel)) inv_720241_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_896068447_mem : ((896068447 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 379]
    (by decide +kernel)) inv_252443839_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_972719989_mem : ((972719989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31, 557]
    (by decide +kernel)) inv_15112547_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3021590700179_mem : ((3021590700179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7681, 15671]
    (by decide +kernel)) inv_134015171_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107296089595361_mem : ((107296089595361 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7583]
    (by decide +kernel)) inv_3021590700179_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_80391675521_mem : ((80391675521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_107296089595361_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1023969893_mem : ((1023969893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_80391675521_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1084461701_mem : ((1084461701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 83]
    (by decide +kernel)) inv_896068447_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1250541839_mem : ((1250541839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1151]
    (by decide +kernel)) inv_290018507_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1663729807_mem : ((1663729807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 3361, 3739, 5197] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17644556603_mem : ((17644556603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 257, 283]
    (by decide +kernel)) inv_4098613_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11218748271397_mem : ((11218748271397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 29, 587]
    (by decide +kernel)) inv_17644556603_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2101413887_mem : ((2101413887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_11218748271397_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6479005051_mem : ((6479005051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7717]
    (by decide +kernel)) inv_160398923_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2270227913_mem : ((2270227913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 47]
    (by decide +kernel)) inv_6479005051_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3227711797_mem : ((3227711797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_196171_mem) inv_88278847_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4475401813_mem : ((4475401813 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 167]
    (by decide +kernel)) inv_1023969893_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2782119258601_mem : ((2782119258601 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89, 9341]
    (by decide +kernel)) inv_4475401813_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63261409583_mem : ((63261409583 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_2782119258601_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3662419753_mem : ((3662419753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31]
    (by decide +kernel)) inv_63261409583_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3847036877_mem : ((3847036877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 673]
    (by decide +kernel)) inv_61463089_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22813499147_mem : ((22813499147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [659, 5849]
    (by decide +kernel)) inv_31692559_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3855322139_mem : ((3855322139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [113]
    (by decide +kernel)) inv_22813499147_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4410787273_mem : ((4410787273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 547]
    (by decide +kernel)) inv_457966529_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4922061817_mem : ((4922061817 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 15359]
    (by decide +kernel)) inv_2008063_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4967674223_mem : ((4967674223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 97, 14633, 93889] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7300271543_mem : ((7300271543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 47]
    (by decide +kernel)) inv_4410787273_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8773946843_mem : ((8773946843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [25577]
    (by decide +kernel)) inv_229379747_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12357443561_mem : ((12357443561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 73, 2857]
    (by decide +kernel)) inv_651437_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_98713566407801_mem : ((98713566407801 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 7] (by decide +kernel)) inv_897443_mem) inv_2101413887_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2502182846321_mem : ((2502182846321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_98713566407801_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5222079347261977_mem : ((5222079347261977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_1392731_mem) inv_2502182846321_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39009556876957_mem : ((39009556876957 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_5222079347261977_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14613969859_mem : ((14613969859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_39009556876957_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107056714139_mem : ((107056714139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 20261]
    (by decide +kernel)) inv_972719989_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_325308726797_mem : ((325308726797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 307]
    (by decide +kernel)) inv_107056714139_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17027625281_mem : ((17027625281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_325308726797_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38168432717081_mem : ((38168432717081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [3581] (by decide +kernel)) inv_630493_mem) inv_22562777_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28597726811_mem : ((28597726811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_38168432717081_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38446186417_mem : ((38446186417 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 1229]
    (by decide +kernel)) inv_3227711797_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_60536750893_mem : ((60536750893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2141, 2203]
    (by decide +kernel)) inv_17215699_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47410456743707_mem : ((47410456743707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1627, 7829]
    (by decide +kernel)) inv_4967674223_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_70902976187_mem : ((70902976187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_47410456743707_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_77507795501_mem : ((77507795501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59, 179]
    (by decide +kernel)) inv_4922061817_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38693530952968657_mem : ((38693530952968657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [43, 101, 197] (by decide +kernel)) inv_276587_mem) inv_219324557_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196462941765799979_mem : ((196462941765799979 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 257]
    (by decide +kernel)) inv_38693530952968657_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_605646817247700979_mem : ((605646817247700979 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 827]
    (by decide +kernel)) inv_196462941765799979_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2117564402175141975641_mem : ((2117564402175141975641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 79, 9133]
    (by decide +kernel)) inv_605646817247700979_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3157402190121981077_mem : ((3157402190121981077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2117564402175141975641_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_96511051040010853_mem : ((96511051040010853 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41] (by decide +kernel))
    inv_3157402190121981077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26971994533909127_mem : ((26971994533909127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [373]
    (by decide +kernel)) inv_96511051040010853_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_175948025972941_mem : ((175948025972941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_26971994533909127_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66178253525287_mem : ((66178253525287 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [251]
    (by decide +kernel)) inv_175948025972941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24854998187736361_mem : ((24854998187736361 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 11, 593]
    (by decide +kernel)) inv_66178253525287_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8131543117220787937_mem : ((8131543117220787937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 8929]
    (by decide +kernel)) inv_24854998187736361_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6080416089646651_mem : ((6080416089646651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_8131543117220787937_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_52095353869541322523_mem : ((52095353869541322523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [353] (by decide +kernel)) inv_130223_mem) inv_6080416089646651_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37861508431659652483_mem : ((37861508431659652483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 97]
    (by decide +kernel)) inv_52095353869541322523_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_49495248821268221_mem : ((49495248821268221 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_37861508431659652483_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_73947084892333_mem : ((73947084892333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_49495248821268221_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_175411941135709_mem : ((175411941135709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1583]
    (by decide +kernel)) inv_73947084892333_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_818967603659_mem : ((818967603659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_175411941135709_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3960775961041_mem : ((3960775961041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 631]
    (by decide +kernel)) inv_818967603659_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_100397402591_mem : ((100397402591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_3960775961041_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2015703755081_mem : ((2015703755081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 28019]
    (by decide +kernel)) inv_1663729807_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_101060693983_mem : ((101060693983 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [269]
    (by decide +kernel)) inv_2015703755081_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_151457094869_mem : ((151457094869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 1009]
    (by decide +kernel)) inv_14613969859_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_192014118349_mem : ((192014118349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 37, 59]
    (by decide +kernel)) inv_12357443561_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_82400594571135167_mem : ((82400594571135167 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7691, 74471]
    (by decide +kernel)) inv_192014118349_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_123231198261917_mem : ((123231198261917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_82400594571135167_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_184110355969_mem : ((184110355969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_123231198261917_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46690835527324207_mem : ((46690835527324207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [151, 2971] (by decide +kernel)) inv_899681_mem) inv_309717641_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42563036138943097_mem : ((42563036138943097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 73]
    (by decide +kernel)) inv_46690835527324207_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63463771578941_mem : ((63463771578941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_42563036138943097_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_237751392029_mem : ((237751392029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_63463771578941_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_288627808303_mem : ((288627808303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 31, 173, 223, 1621, 39821]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_432906944473_mem : ((432906944473 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23, 653]
    (by decide +kernel)) inv_3847036877_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_588710121673_mem : ((588710121673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [181, 29383]
    (by decide +kernel)) inv_148478479_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_605174112929_mem : ((605174112929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [151] (by decide +kernel)) inv_379837_mem) inv_28305631_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_881131739819_mem : ((881131739819 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5] (by decide +kernel)) inv_135841_mem) inv_346292257_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_982876080113_mem : ((982876080113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 139, 33827]
    (by decide +kernel)) inv_58735367_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1043624221817_mem : ((1043624221817 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 2593]
    (by decide +kernel)) inv_38446186417_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3157338398146021_mem : ((3157338398146021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7, 27059] (by decide +kernel)) inv_552241_mem) inv_80813729_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9401046049624591_mem : ((9401046049624591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1987]
    (by decide +kernel)) inv_3157338398146021_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1230196703901523_mem : ((1230196703901523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7]
    (by decide +kernel)) inv_9401046049624591_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1609803762583_mem : ((1609803762583 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_1230196703901523_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4055859666619_mem : ((4055859666619 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_1483019_mem) inv_7300271543_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12451587935789_mem : ((12451587935789 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_2657843_mem) inv_1250541839_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17013272950463_mem : ((17013272950463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1823, 20809]
    (by decide +kernel)) inv_598580831_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_451741311674309_mem : ((451741311674309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [233, 1319]
    (by decide +kernel)) inv_982876080113_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27111214405901_mem : ((27111214405901 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 23]
    (by decide +kernel)) inv_451741311674309_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_67155255347113_mem : ((67155255347113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5, 23] (by decide +kernel)) inv_1527497_mem) inv_51024013_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_100223833858409_mem : ((100223833858409 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 13, 151]
    (by decide +kernel)) inv_12451587935789_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_285755000465471_mem : ((285755000465471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [239] (by decide +kernel)) inv_4173409_mem) inv_382364711_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_157311553390613_mem : ((157311553390613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2939]
    (by decide +kernel)) inv_285755000465471_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_774803993650711_mem : ((774803993650711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1597, 2729]
    (by decide +kernel)) inv_237751392029_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_496190330923927_mem : ((496190330923927 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [859]
    (by decide +kernel)) inv_774803993650711_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_577871275200917_mem : ((577871275200917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 43, 181, 30133]
    (by decide +kernel)) inv_193448603_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_936920726797493_mem : ((936920726797493 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 29, 89, 15641]
    (by decide +kernel)) inv_3662419753_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1742462592464443_mem : ((1742462592464443 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [23, 257] (by decide +kernel)) inv_364607_mem) inv_1084461701_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4033680070453753_mem : ((4033680070453753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 47, 1069, 3797, 10103, 36457]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_167278381284576811_mem : ((167278381284576811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19, 47, 61, 67]
    (by decide +kernel)) inv_1609803762583_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8397341318231753_mem : ((8397341318231753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_167278381284576811_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4863789717831158747_mem : ((4863789717831158747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [557, 1847] (by decide +kernel)) inv_370571_mem) inv_17027625281_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48134788321656569803_mem : ((48134788321656569803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 2647]
    (by decide +kernel)) inv_4863789717831158747_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_251200436072263411_mem : ((251200436072263411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_48134788321656569803_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1574834205552018273529_mem : ((1574834205552018273529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 37, 47, 127]
    (by decide +kernel)) inv_251200436072263411_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1179945708455558147_mem : ((1179945708455558147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1574834205552018273529_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10116333733031003_mem : ((10116333733031003 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_1179945708455558147_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18153311156800139_mem : ((18153311156800139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 479]
    (by decide +kernel)) inv_10116333733031003_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_781759412734695907_mem : ((781759412734695907 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1571, 4243]
    (by decide +kernel)) inv_157311553390613_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_88181527382673617_mem : ((88181527382673617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [151]
    (by decide +kernel)) inv_781759412734695907_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26099453059832077_mem : ((26099453059832077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [397]
    (by decide +kernel)) inv_88181527382673617_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32118924509290819_mem : ((32118924509290819 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 6659]
    (by decide +kernel)) inv_496190330923927_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41510088871506599_mem : ((41510088871506599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 139]
    (by decide +kernel)) inv_18153311156800139_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14628258178575134827_mem : ((14628258178575134827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [3109] (by decide +kernel)) inv_20731231_mem) inv_151457094869_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_109602334005308203_mem : ((109602334005308203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_14628258178575134827_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_55482096016106563_mem : ((55482096016106563 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 97]
    (by decide +kernel)) inv_109602334005308203_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_62929985007466267_mem : ((62929985007466267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 1483, 4969]
    (by decide +kernel)) inv_881131739819_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_640349913722076642101_mem : ((640349913722076642101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 61, 349, 709, 7583]
    (by decide +kernel)) inv_288627808303_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_202894169979037703449_mem : ((202894169979037703449 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 17]
    (by decide +kernel)) inv_640349913722076642101_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_222251206175839002829_mem : ((222251206175839002829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 43]
    (by decide +kernel)) inv_202894169979037703449_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_83260941374565061_mem : ((83260941374565061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_222251206175839002829_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_97964462421865877_mem : ((97964462421865877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173, 1747, 4519, 99571]
    (by decide +kernel)) inv_961451_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_98012583569872177_mem : ((98012583569872177 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 59, 139, 149,
    76943] (by decide +kernel)) inv_10734671_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1146361801771566719_mem : ((1146361801771566719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1069, 4019, 16369,
    39397] (by decide +kernel)) inv_2208887_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_344165700457091753_mem : ((344165700457091753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 73]
    (by decide +kernel)) inv_1146361801771566719_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_357139892239946357_mem : ((357139892239946357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 523]
    (by decide +kernel)) inv_41510088871506599_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_415009520290865677_mem : ((415009520290865677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 31] (by decide +kernel)) inv_105337_mem) inv_17013272950463_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_531740933594658731_mem : ((531740933594658731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [24373, 27901]
    (by decide +kernel)) inv_1043624221817_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2523636973268176261_mem : ((2523636973268176261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17191]
    (by decide +kernel)) inv_97964462421865877_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7179368113484835733_mem : ((7179368113484835733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 2683]
    (by decide +kernel)) inv_357139892239946357_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15662804830015618433_mem : ((15662804830015618433 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [31, 199] (by decide +kernel)) inv_28044347_mem) inv_60536750893_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12727975097950067663_mem : ((12727975097950067663 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 109]
    (by decide +kernel)) inv_15662804830015618433_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16662701069374496441_mem : ((16662701069374496441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [101, 6121] (by decide +kernel)) inv_632087_mem) inv_28597726811_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43497757306354466131_mem : ((43497757306354466131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139, 331]
    (by decide +kernel)) inv_2523636973268176261_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30800577396875602236449_mem : ((30800577396875602236449 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_524159747_mem) inv_62929985007466267_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22706779514263167194607469_mem : ((22706779514263167194607469 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101, 4871]
    (by decide +kernel)) inv_30800577396875602236449_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_85065357820666210769009_mem : ((85065357820666210769009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_22706779514263167194607469_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32106029909530579923587_mem : ((32106029909530579923587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 47]
    (by decide +kernel)) inv_85065357820666210769009_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48110933930365504381_mem : ((48110933930365504381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_32106029909530579923587_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_83497695835790892077_mem : ((83497695835790892077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [15569]
    (by decide +kernel)) inv_7179368113484835733_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_403854943139234659991_mem : ((403854943139234659991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [77969] (by decide +kernel)) inv_3425999_mem) inv_4055859666619_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1012353197223972818615598825324647_mem :
    ((1012353197223972818615598825324647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [43, 43, 281, 21001] (by decide +kernel)) inv_3855322139_mem) inv_32118924509290819_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5175605405042291454018242254968017_mem :
    ((5175605405042291454018242254968017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 211]
    (by decide +kernel)) inv_1012353197223972818615598825324647_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_50161185585648450970852745512861_mem :
    ((50161185585648450970852745512861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_5175605405042291454018242254968017_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_74942010337124179737329799073_mem :
    ((74942010337124179737329799073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_50161185585648450970852745512861_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3246989491698109381049647669_mem : ((3246989491698109381049647669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_74942010337124179737329799073_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_605179452975542255414323_mem : ((605179452975542255414323 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3246989491698109381049647669_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8615192012888588551103_mem : ((8615192012888588551103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_605179452975542255414323_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_509940186577071799853_mem : ((509940186577071799853 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_8615192012888588551103_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_632813039643105432804359_mem : ((632813039643105432804359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [38803] (by decide +kernel)) inv_101060693983_mem) inv_432906944473_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_948271288176481667539_mem : ((948271288176481667539 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_632813039643105432804359_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3167227804644067508378701_mem : ((3167227804644067508378701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 317, 2659, 6659]
    (by decide +kernel)) inv_26099453059832077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1186523902838686629013_mem : ((1186523902838686629013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3167227804644067508378701_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2672528140192185921031_mem : ((2672528140192185921031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [1031] (by decide +kernel)) inv_51775027_mem) inv_67155255347113_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33120301442317237325427577_mem : ((33120301442317237325427577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 71, 757, 823, 4801]
    (by decide +kernel)) inv_83260941374565061_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24765928296847385836561_mem : ((24765928296847385836561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_33120301442317237325427577_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26976707105484469615291241_mem : ((26976707105484469615291241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 263, 359, 373]
    (by decide +kernel)) inv_48110933930365504381_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40223718348137877159977_mem : ((40223718348137877159977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_26976707105484469615291241_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_55724493817447633002359_mem : ((55724493817447633002359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 31, 1129]
    (by decide +kernel)) inv_43497757306354466131_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1305436552212610733414617_mem : ((1305436552212610733414617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [36943] (by decide +kernel)) inv_50438299_mem) inv_936920726797493_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3223209608203484918462063_mem : ((3223209608203484918462063 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 353, 449, 7717]
    (by decide +kernel)) inv_344165700457091753_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6315419506609114273620191_mem : ((6315419506609114273620191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 1597]
    (by decide +kernel)) inv_55724493817447633002359_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10088999566256072683461263_mem : ((10088999566256072683461263 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 23]
    (by decide +kernel)) inv_3223209608203484918462063_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1145678934365831798196526861_mem : ((1145678934365831798196526861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11, 2011]
    (by decide +kernel)) inv_6315419506609114273620191_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1496593542373508309495807471522321_mem :
    ((1496593542373508309495807471522321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [137] (by decide +kernel)) inv_588710121673_mem) inv_24765928296847385836561_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p15515962286345736341_mem :
    (((1551596228634573634136614338235683663876579 * 10 ^ 50 +
      30422866182479918358505613984401713854492811376421 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand []
    (by decide +kernel)) inv_77507795501_mem) inv_100397402591_mem) inv_8397341318231753_mem)
    inv_10088999566256072683461263_mem) inv_1496593542373508309495807471522321_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p12988252336160104520_mem :
    (((12988252336160104 * 10 ^ 150 +
      52051102534087377592027432990843979209982056463283 * 10 ^ 100 +
      82428403455514336022760718438500008368693909991705 * 10 ^ 50 +
      61023686051859888224325777267510886887481542674911 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [5, 5, 19, 307] (by decide +kernel)) inv_35685497_mem)
    inv_27111214405901_mem) inv_577871275200917_mem) inv_4033680070453753_mem)
    inv_403854943139234659991_mem)
    inv_p15515962286345736341_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p12659122979840466699_mem :
    (((126591229798404666995134697469147656419715635 * 10 ^ 200 +
      96036227192105734108549387499495148485791843255157 * 10 ^ 150 +
      4943182302271302881793256260176554779470491624680 * 10 ^ 100 +
      5309409566682484517811273500980001754563175491946 * 10 ^ 50 +
      97040665730355465453094087889643503631400565162749 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [179] (by decide +kernel))
    inv_427439_mem) inv_443161_mem) inv_70902976187_mem) inv_55482096016106563_mem)
    inv_948271288176481667539_mem) inv_1186523902838686629013_mem)
    inv_p12988252336160104520_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1015) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p88113626493785100943_mem :
    (((8811362649378510094324915465 * 10 ^ 300 +
      6557670934723813290425089962054826489319149883876 * 10 ^ 250 +
      82232738586152726049798060591923914257399415820026 * 10 ^ 200 +
      83154097046341139982672152660678658517786708956786 * 10 ^ 150 +
      57182072782453315489175342756495488127151876372270 * 10 ^ 100 +
      13092281874471444032940144052901892266256930221387 * 10 ^ 50 +
      33098301110649227334276724401840291169484721506101 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41,
    353, 1063] (by decide +kernel)) inv_676967899_mem) inv_509940186577071799853_mem)
    inv_1305436552212610733414617_mem) inv_1145678934365831798196526861_mem)
    inv_p12659122979840466699_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p10846042350814463865_mem :
    (((108460423508144 * 10 ^ 350 +
      63865324881141087437508487568863794929990345706769 * 10 ^ 300 +
      71824368898174588605526073569121222531622703866251 * 10 ^ 250 +
      88874047972528063278400429428696114793821570027339 * 10 ^ 200 +
      35183719669333754057790222395457213042582935168087 * 10 ^ 150 +
      24234221116702900847565818274421741269535574087203 * 10 ^ 100 +
      66609421757008218135249526044367522759498570731687 * 10 ^ 50 +
      99793500273778181911621973711070305024112991539447 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [11, 10861] (by decide +kernel))
    inv_415009520290865677_mem) inv_531740933594658731_mem)
    inv_p88113626493785100943_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p17055863820053937522_mem :
    (((17055863820053937522636296144858899 * 10 ^ 400 +
      11223836997655612355247513105876296456918761124465 * 10 ^ 350 +
      94316128177675556137378868764691122598868148348108 * 10 ^ 300 +
      21426037213440112430859164709163367319189333357001 * 10 ^ 250 +
      47164028846293956239176437024977245214095420682712 * 10 ^ 200 +
      95669569604539685919943567449431004149503770864171 * 10 ^ 150 +
      48975159311279581702873781320638359221185764803958 * 10 ^ 100 +
      34852158207786055469197753897254874768698808226833 * 10 ^ 50 +
      8737600110892055528508733104577284884082826269869 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [13, 47, 4787, 30937] (by decide +kernel))
    inv_11432779_mem) inv_2270227913_mem) inv_184110355969_mem) inv_605174112929_mem)
    inv_40223718348137877159977_mem)
    inv_p10846042350814463865_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p17071643561714563075_mem :
    (((170716435617145630754300229111 * 10 ^ 450 +
      33181947316982140191861179113865687688072497952790 * 10 ^ 400 +
      44623969971889736559343425912038188257481883714012 * 10 ^ 350 +
      68857920260616591672186342100356933638364603905543 * 10 ^ 300 +
      53860450009969631393250600872120770315310583857976 * 10 ^ 250 +
      20064803933833090659693522866547221310330582900180 * 10 ^ 200 +
      61943252656121921797611023716742055171476620099440 * 10 ^ 150 +
      20534224159324954725677300886468920383825357094833 * 10 ^ 100 +
      26199759664573188134512404492747220742033557458109 * 10 ^ 50 +
      18899371642728944287753893868633517637902636444961 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 167] (by decide +kernel))
    inv_100223833858409_mem) inv_1742462592464443_mem) inv_98012583569872177_mem)
    inv_p17055863820053937522_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p73905451708309788611_mem :
    (((739054517083097886116543752904324666 * 10 ^ 500 +
      48659200068831261050647507889500390394740551011976 * 10 ^ 450 +
      47349604027150088843164688763302920197295352559138 * 10 ^ 400 +
      4648359312326963762368032170983592249409214133179 * 10 ^ 350 +
      18101551302324557890337549839450432032076947388799 * 10 ^ 300 +
      31133731004383917463708017776470051528368836051605 * 10 ^ 250 +
      27573245510431717307220367958583470771997513890897 * 10 ^ 200 +
      33151734921126547871487905172460182804281620118682 * 10 ^ 150 +
      71238743667352433444691004560164350453627935306011 * 10 ^ 100 +
      63420544809765054682304693760468524548020782053376 * 10 ^ 50 +
      68973109534838077678217656262001793288167184271807 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5,
    83] (by decide +kernel)) inv_6086287_mem) inv_8773946843_mem) inv_83497695835790892077_mem)
    inv_2672528140192185921031_mem)
    inv_p17071643561714563075_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1987_cofactor_mem : ((((2 ^ 1987 + 1) / 3 / 11923 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 137,
    81649] (by decide +kernel)) inv_1881263_mem) inv_119308369_mem) inv_12727975097950067663_mem)
    inv_16662701069374496441_mem)
    inv_p73905451708309788611_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1987_mem : ((((2 ^ 1987 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1987 + 1) / 3 = [11923].prod *
    ((2 ^ 1987 + 1) / 3 / 11923)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11923] (by decide +kernel))
    inv_two_pow_1987_cofactor_mem

theorem wild_le_one_thousand_ninehundred_eightyseven (j : ℕ) (hj : j % 6 = 1)
    (hj7 : 7 ≤ j) (hjJ : j ≤ 1987) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 1981 ∨ j = 1987) with h | rfl
  · exact wild_le_one_thousand_ninehundred_eightyone j hj hj7 h
  · exact inv_two_pow_1987_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^1998)`. -/
theorem mem_of_forall_lt_two_pow_1998 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 1998 ≠ 2 ^ 1998 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 1987) (by norm_num)
    wild_le_one_thousand_ninehundred_eightyseven hx ?_ ih
  intro hd
  rw [show 1987 + 11 = 1998 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^1998)`. -/
theorem exists_least_not_mem_two_pow_1998 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 1998 = 2 ^ 1998 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_1998 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^1998 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_1998 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 1998 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_1998 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 1998 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
