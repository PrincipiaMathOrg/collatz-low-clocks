import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow1854

/-! # The weak 3x + 1 conjecture below `2^1860`

Continues `WeakBelowTwoPow1854` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 1849` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 1849`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_thousand_eighthundred_fortynine`:
  `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 1849`;
* `mem_of_forall_lt_two_pow_1860`: the induction step holds outside the class `-1 (mod 2^1860)`;
* `mem_of_lt_two_pow_1860`: every positive integer below `2^1860 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_1860`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^1860)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_110923_mem : ((110923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 47, 307] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_121259_mem : ((121259 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 7349] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_122387_mem : ((122387 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 5021] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_135731_mem : ((135731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 29, 1783] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_156799_mem : ((156799 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 41813] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_199961_mem : ((199961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [173, 12329] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_234721_mem : ((234721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_110923_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_302663_mem : ((302663 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 107, 397] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_317887_mem : ((317887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_154127_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_335477_mem : ((335477 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [139, 1609] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_364513_mem : ((364513 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 69431] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_366193_mem : ((366193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 17, 373] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_400123_mem : ((400123 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 13, 14923] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_433681_mem : ((433681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 19, 97, 251] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_461627_mem : ((461627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 43, 421] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_563417_mem : ((563417 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [61, 83, 1187] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_580981_mem : ((580981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 15809] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_712321_mem : ((712321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 467, 1627] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_862013_mem : ((862013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [109, 21089] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1162129_mem : ((1162129 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 7207] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_871597_mem : ((871597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1162129_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1046599_mem : ((1046599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 113, 1051] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12208117_mem : ((12208117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [227, 71707] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1144511_mem : ((1144511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_12208117_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14311861_mem : ((14311861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [1613, 82813] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1341737_mem : ((1341737 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_14311861_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1784173_mem : ((1784173 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [311]
    (by decide +kernel)) inv_122387_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1808077_mem : ((1808077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [101, 23869] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1891007_mem : ((1891007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [43, 43, 10909] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2152369_mem : ((2152369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 23, 23, 31] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2159281_mem : ((2159281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 227, 1153] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3145097_mem : ((3145097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_335477_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2358823_mem : ((2358823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3145097_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2515757_mem : ((2515757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1341737_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2891137_mem : ((2891137 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [53, 72733] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2710441_mem : ((2710441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2891137_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2903507_mem : ((2903507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 101, 16139] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3631807_mem : ((3631807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 13, 33863] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4955869_mem : ((4955869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 61, 619] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6243893_mem : ((6243893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 47, 15121] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7178609_mem : ((7178609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [359, 53323] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8635259_mem : ((8635259 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 2377, 3989] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9958913_mem : ((9958913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 463, 45887] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21531619_mem : ((21531619 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 41]
    (by decide +kernel)) inv_400123_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22245731_mem : ((22245731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7]
    (by decide +kernel)) inv_302663_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23482181_mem : ((23482181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_2159281_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24066173_mem : ((24066173 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 107, 29989] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25376551_mem : ((25376551 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_21531619_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27814439_mem : ((27814439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_234721_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35715191_mem : ((35715191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13]
    (by decide +kernel)) inv_1046599_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_202810501_mem : ((202810501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 13]
    (by decide +kernel)) inv_1891007_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38026969_mem : ((38026969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_202810501_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38048723_mem : ((38048723 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13]
    (by decide +kernel)) inv_6243893_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48319723_mem : ((48319723 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_4955869_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_55670191_mem : ((55670191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 1901, 31237] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59656279_mem : ((59656279 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 23, 197, 3511] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148073147_mem : ((148073147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71] (by decide +kernel))
    inv_22245731_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_168066139_mem : ((168066139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19]
    (by decide +kernel)) inv_2358823_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_252833579_mem : ((252833579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_2515757_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_417526433_mem : ((417526433 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_55670191_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_391431031_mem : ((391431031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_417526433_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5315627309_mem : ((5315627309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 103, 2791, 3793] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1993360241_mem : ((1993360241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5315627309_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_934387613_mem : ((934387613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1993360241_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3007775423_mem : ((3007775423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 563]
    (by decide +kernel)) inv_712321_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3447978043_mem : ((3447978043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 1061]
    (by decide +kernel)) inv_1784173_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3881705059_mem : ((3881705059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 19, 607, 89753] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4251292687_mem : ((4251292687 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 77863]
    (by decide +kernel)) inv_156799_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5822557589_mem : ((5822557589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3881705059_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6376939031_mem : ((6376939031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4251292687_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9113524691_mem : ((9113524691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11, 233]
    (by decide +kernel)) inv_862013_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20870067787_mem : ((20870067787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61561]
    (by decide +kernel)) inv_1808077_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41663361911_mem : ((41663361911 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [769]
    (by decide +kernel)) inv_252833579_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42325511351_mem : ((42325511351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [617, 4547, 40231] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46342368829_mem : ((46342368829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 23, 41, 157, 83471] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_108614926943_mem : ((108614926943 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_46342368829_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_109244824009_mem : ((109244824009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 51421]
    (by decide +kernel)) inv_871597_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_333383054881_mem : ((333383054881 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 173, 6449]
    (by decide +kernel)) inv_121259_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_670838188739_mem : ((670838188739 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 2243]
    (by decide +kernel)) inv_25376551_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1324309056661_mem : ((1324309056661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 31]
    (by decide +kernel)) inv_9113524691_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1329143452289_mem : ((1329143452289 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 43, 71, 4523, 8167] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1472134191677_mem : ((1472134191677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 53]
    (by decide +kernel)) inv_42325511351_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1668690556163_mem : ((1668690556163 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 277, 12781]
    (by decide +kernel)) inv_199961_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2144905071391_mem : ((2144905071391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [733]
    (by decide +kernel)) inv_109244824009_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2469614273299_mem : ((2469614273299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 191]
    (by decide +kernel)) inv_3447978043_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3859455043201_mem : ((3859455043201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 89, 1031]
    (by decide +kernel)) inv_1144511_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5974738063211_mem : ((5974738063211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_461627_mem) inv_48319723_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11519240227213_mem : ((11519240227213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12043, 24379]
    (by decide +kernel)) inv_366193_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16311656979659_mem : ((16311656979659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173, 21649]
    (by decide +kernel)) inv_2903507_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36004652477971_mem : ((36004652477971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29]
    (by decide +kernel)) inv_1324309056661_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38748972036647_mem : ((38748972036647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [887, 4057]
    (by decide +kernel)) inv_7178609_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_189475199517277_mem : ((189475199517277 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107, 1481]
    (by decide +kernel)) inv_6376939031_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_222041249434309_mem : ((222041249434309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_189475199517277_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41632734268933_mem : ((41632734268933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_222041249434309_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43310911586321_mem : ((43310911586321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 829, 1049]
    (by decide +kernel)) inv_2710441_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58123458054971_mem : ((58123458054971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_38748972036647_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_87185187082457_mem : ((87185187082457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_58123458054971_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_111261037033459_mem : ((111261037033459 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 113, 281]
    (by decide +kernel)) inv_934387613_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_134571170082187_mem : ((134571170082187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_16311656979659_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_530157166457057_mem : ((530157166457057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_135731_mem) inv_41663361911_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1438555586860541_mem : ((1438555586860541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_87185187082457_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1772653738497281_mem : ((1772653738497281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [191]
    (by decide +kernel)) inv_43310911586321_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1828970214379249_mem : ((1828970214379249 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 20147, 42967]
    (by decide +kernel)) inv_563417_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4353856500241891_mem : ((4353856500241891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 29, 97]
    (by decide +kernel)) inv_108614926943_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7351633673438987_mem : ((7351633673438987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 103, 9133]
    (by decide +kernel)) inv_168066139_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7526807109003353_mem : ((7526807109003353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [53] (by decide +kernel)) inv_9958913_mem) inv_38026969_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9153453013294823_mem : ((9153453013294823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [43] (by decide +kernel)) inv_27814439_mem) inv_35715191_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24479064699952649_mem : ((24479064699952649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [39119]
    (by decide +kernel)) inv_1668690556163_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27538947787446731_mem : ((27538947787446731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_24479064699952649_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_818948323519249127_mem : ((818948323519249127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 1733]
    (by decide +kernel)) inv_36004652477971_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10516933048787056013_mem : ((10516933048787056013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 1217]
    (by decide +kernel)) inv_1772653738497281_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23630384576150131687_mem : ((23630384576150131687 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 163, 45293]
    (by decide +kernel)) inv_5974738063211_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_247899284150432411207_mem : ((247899284150432411207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 199, 829, 3491]
    (by decide +kernel)) inv_20870067787_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1257299746907628349183_mem : ((1257299746907628349183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 113, 449, 787]
    (by decide +kernel)) inv_2469614273299_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8642532351670710592313_mem : ((8642532351670710592313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 59, 229, 2887, 4079, 55487, 84211]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_53448582591906722542019227_mem : ((53448582591906722542019227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 17, 23, 31, 61519]
    (by decide +kernel)) inv_7351633673438987_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2771470966858956830129629771_mem : ((2771470966858956830129629771 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 433, 3323, 14767]
    (by decide +kernel)) inv_9153453013294823_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_361643583977124430304546033087645589208748327877268843_mem :
    ((361643583977124430304546033087645589208748327877268843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [59, 199] (by decide +kernel)) inv_2152369_mem)
    inv_27538947787446731_mem) inv_2771470966858956830129629771_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2286104084426822291568023137732616760355301929795592329_mem :
    ((2286104084426822291568023137732616760355301929795592329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59] (by decide +kernel))
    inv_361643583977124430304546033087645589208748327877268843_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_61327585894608946674332641124450595390430924229052332747255363888484156365789_mem :
    ((61327585894608946674332641124450595390430924229052332747255363888484156365789 : ℕ) : ℚ)⁻¹ ∈
      S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 101] (by decide +kernel)) inv_247899284150432411207_mem)
    inv_2286104084426822291568023137732616760355301929795592329_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p29650595930202421004_mem :
    (((2965059593020242100460 * 10 ^ 100 +
      75504587253127054553368066929612562373282434205798 * 10 ^ 50 +
      59485907500045618584510579952544700534949661002717 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 139, 139]
    (by decide +kernel)) inv_391431031_mem) inv_41632734268933_mem) inv_818948323519249127_mem)
    inv_61327585894608946674332641124450595390430924229052332747255363888484156365789_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p17192357373235938648_mem :
    (((171923573732359386 * 10 ^ 150 +
      48720395281726966352019245382058602417676027412735 * 10 ^ 100 +
      45060708884100969622591686280440413679316428329427 * 10 ^ 50 +
      54443202238128735491894072474589087054380418821199 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_8635259_mem) inv_23630384576150131687_mem) inv_1257299746907628349183_mem)
    inv_p29650595930202421004_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p49887164661522571621_mem :
    (((498871646615225716216091182 * 10 ^ 200 +
      31509287272379843110753633049190456771733608430635 * 10 ^ 150 +
      27951113479996015464166791479119199190296564519637 * 10 ^ 100 +
      34901935413736113364152823995103573042633522496748 * 10 ^ 50 +
      69060754530891172826427807467429102835350918628819 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [11, 29] (by decide +kernel)) inv_433681_mem)
    inv_24066173_mem) inv_3007775423_mem) inv_111261037033459_mem) inv_8642532351670710592313_mem)
    inv_p17192357373235938648_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p59366337205201631652_mem :
    (((593663372052016316529587991565817170174456742 * 10 ^ 250 +
      72779177329677349428444899575550420670776606329206 * 10 ^ 200 +
      87933757569670473819835884098875964708606899610672 * 10 ^ 150 +
      51421614597006116910084201724757632189386903880573 * 10 ^ 100 +
      24341538661602700352942189250162544130705449510537 * 10 ^ 50 +
      46931088365900482221680030079811295243243839066349 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [13, 29] (by decide +kernel)) inv_317887_mem)
    inv_59656279_mem) inv_3859455043201_mem) inv_1828970214379249_mem)
    inv_53448582591906722542019227_mem)
    inv_p49887164661522571621_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 17) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p76124317815148986432_mem :
    (((7612431781514898643200684794705589774180 * 10 ^ 300 +
      7618216841362325138630357796100814505795925210821 * 10 ^ 250 +
      8888982936373279835683536637767793473607915859158 * 10 ^ 200 +
      47126685689783471539015920388119632382454973128337 * 10 ^ 150 +
      19981032707831187792860466367580888486972427996214 * 10 ^ 100 +
      11998974336638184690402550937262582874381609356199 * 10 ^ 50 +
      55456775873300350904361940333794285857910438933821 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 107] (by decide +kernel))
    inv_5822557589_mem) inv_530157166457057_mem) inv_10516933048787056013_mem)
    inv_p59366337205201631652_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p73269298031325240298_mem :
    (((7326929803132524029831176439 * 10 ^ 350 +
      96066926789871569285260235407030079204555370564594 * 10 ^ 300 +
      37466794646426047848072998277544645891863193478075 * 10 ^ 250 +
      94878479020697186886430358558334013185499791994979 * 10 ^ 200 +
      77129694960629968689809698292197970065115817809380 * 10 ^ 150 +
      12863660665968208383380005925764823431399643209008 * 10 ^ 100 +
      11912807890669034447294340760701426051843637879465 * 10 ^ 50 +
      25678814818458458189744654888555306915294810977137 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 13, 4243]
    (by decide +kernel)) inv_580981_mem) inv_670838188739_mem) inv_4353856500241891_mem)
    inv_p76124317815148986432_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p41557395172894762255_mem :
    (((415573951728 * 10 ^ 400 +
      94762255464468949654072398606907435890231659113327 * 10 ^ 350 +
      20569552553527093443279100305006363477949169210182 * 10 ^ 300 +
      49320202459040113726079043960016579279734338865722 * 10 ^ 250 +
      85233651077690976358204941887467424538563453214474 * 10 ^ 200 +
      60941174299180395449942597405353510639012120747904 * 10 ^ 150 +
      51254402458919493088562284612519675635422524552388 * 10 ^ 100 +
      33386608753800758179089960212561392393161535986676 * 10 ^ 50 +
      34085544752812438751396867449355980456909986065167 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [13, 61, 1861, 9323, 39581] (by decide +kernel))
    inv_23482181_mem) inv_134571170082187_mem)
    inv_p73269298031325240298_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p48014794570345941554_mem :
    (((48014794 * 10 ^ 450 +
      57034594155491018926944751795948347081009613294650 * 10 ^ 400 +
      55904688754054718578098353682916456711305391659722 * 10 ^ 350 +
      39682582210152866023993050428467623314306167552157 * 10 ^ 300 +
      1679693069522178088313097196486860512550809848581 * 10 ^ 250 +
      86259233751882310411606067685663031137358636091398 * 10 ^ 200 +
      18614089728248392774763830746660770123812152136492 * 10 ^ 150 +
      70781740160475239628618036389163599464345750319740 * 10 ^ 100 +
      23992231822132093272041724753518287532262412467105 * 10 ^ 50 +
      19413987718112284276235980569759825694398355192929 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19,
    349, 80233] (by decide +kernel)) inv_364513_mem) inv_3631807_mem) inv_1329143452289_mem)
    inv_11519240227213_mem)
    inv_p41557395172894762255_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p40518077090918307912_mem :
    (((405180770909183079124526119820952839926241199 * 10 ^ 450 +
      6914032894060421726864262001935378386116659897649 * 10 ^ 400 +
      89364510848005859378700567579786481260089843123558 * 10 ^ 350 +
      91706724580717323007424598332569885889274507067028 * 10 ^ 300 +
      47088341681313373439679431884987105422994082450873 * 10 ^ 250 +
      33725051307077658131599558547471918257277503963867 * 10 ^ 200 +
      77558779393595334976208089397814369141717797619186 * 10 ^ 150 +
      98121238621280575463766380052480017087812512686534 * 10 ^ 100 +
      81734978215226980855291894604328282196048425747695 * 10 ^ 50 +
      1417490316278902134268714231360444372262983412011 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2003] (by decide +kernel))
    inv_148073147_mem) inv_333383054881_mem) inv_1438555586860541_mem)
    inv_p48014794570345941554_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1849_cofactor_mem :
    ((((2 ^ 1849 + 1) / 3 / 111560035628087696369 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 89] (by decide +kernel))
    inv_1472134191677_mem) inv_2144905071391_mem) inv_7526807109003353_mem)
    inv_p40518077090918307912_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 11) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1849_mem : ((((2 ^ 1849 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1849 + 1) / 3 = 38048723 * 2932031007403 *
    ((2 ^ 1849 + 1) / 3 / 111560035628087696369)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_38048723_mem) inv_2932031007403_mem)
    inv_two_pow_1849_cofactor_mem

theorem wild_le_one_thousand_eighthundred_fortynine (j : ℕ) (hj : j % 6 = 1)
    (hj7 : 7 ≤ j) (hjJ : j ≤ 1849) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 1843 ∨ j = 1849) with h | rfl
  · exact wild_le_one_thousand_eighthundred_fortythree j hj hj7 h
  · exact inv_two_pow_1849_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^1860)`. -/
theorem mem_of_forall_lt_two_pow_1860 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 1860 ≠ 2 ^ 1860 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 1849) (by norm_num)
    wild_le_one_thousand_eighthundred_fortynine hx ?_ ih
  intro hd
  rw [show 1849 + 11 = 1860 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^1860)`. -/
theorem exists_least_not_mem_two_pow_1860 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 1860 = 2 ^ 1860 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_1860 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^1860 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_1860 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 1860 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_1860 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 1860 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
