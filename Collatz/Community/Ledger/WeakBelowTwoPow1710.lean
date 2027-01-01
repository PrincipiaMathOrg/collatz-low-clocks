import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow1704

/-! # The weak 3x + 1 conjecture below `2^1710`

Continues `WeakBelowTwoPow1704` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 1699` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 1699`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_thousand_sixhundred_ninetynine`:
  `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 1699`;
* `mem_of_forall_lt_two_pow_1710`: the induction step holds outside the class `-1 (mod 2^1710)`;
* `mem_of_lt_two_pow_1710`: every positive integer below `2^1710 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_1710`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^1710)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_124097_mem : ((124097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 31, 61] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_116341_mem : ((116341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_124097_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_118931_mem : ((118931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 45307] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_125921_mem : ((125921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [127, 661] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_135589_mem : ((135589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 19, 173] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_388541_mem : ((388541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 13633] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_145703_mem : ((145703 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_388541_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148793_mem : ((148793 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 5153] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_725111_mem : ((725111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 37, 29863] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_155381_mem : ((155381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_725111_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_171571_mem : ((171571 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 17597] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_204913_mem : ((204913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 23, 1697] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_217313_mem : ((217313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 89, 5209] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_295843_mem : ((295843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 89071] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_311659_mem : ((311659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 71, 571] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_327421_mem : ((327421 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [53, 8237] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_404531_mem : ((404531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_148793_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_501317_mem : ((501317 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 10781] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_608207_mem : ((608207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 19081] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1254427_mem : ((1254427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_608207_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1881641_mem : ((1881641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1254427_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_504011_mem : ((504011 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1881641_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_596059_mem : ((596059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 97, 2521] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2220301_mem : ((2220301 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [307, 9643] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_832613_mem : ((832613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2220301_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_836971_mem : ((836971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 31, 31, 929] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1366279_mem : ((1366279 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [449, 16229] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1519313_mem : ((1519313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [137, 29573] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1925321_mem : ((1925321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 31, 5711] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2222219_mem : ((2222219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [173, 347, 691] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2861861_mem : ((2861861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [53, 311, 463] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4409747_mem : ((4409747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [197, 14923] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5904781_mem : ((5904781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 61, 79, 1307] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6635467_mem : ((6635467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 79, 10181] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10834463_mem : ((10834463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 311, 929] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20561147_mem : ((20561147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [1447, 9473] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27457799_mem : ((27457799 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 1427, 3947] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27678661_mem : ((27678661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_5904781_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34523339_mem : ((34523339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 61, 163, 197] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36613559_mem : ((36613559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103]
    (by decide +kernel)) inv_6635467_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_67654589_mem : ((67654589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [8423, 21419] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_381914821_mem : ((381914821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_10834463_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_71609029_mem : ((71609029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_381914821_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_80353913_mem : ((80353913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 317, 18269] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_108903271_mem : ((108903271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 1373, 6221] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_131598991_mem : ((131598991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 347]
    (by decide +kernel)) inv_404531_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_163247431_mem : ((163247431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 233, 32213] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_169629463_mem : ((169629463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_20561147_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_176027351_mem : ((176027351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 47, 461, 1223] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_316922339_mem : ((316922339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 271]
    (by decide +kernel)) inv_135589_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_491957581_mem : ((491957581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_34523339_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_516538453_mem : ((516538453 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [113, 761, 8009] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2306051161_mem : ((2306051161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_491957581_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4323845927_mem : ((4323845927 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2306051161_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_926538413_mem : ((926538413 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4323845927_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_927807533_mem : ((927807533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 59, 331, 14479] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1219248683_mem : ((1219248683 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 107]
    (by decide +kernel)) inv_1519313_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2073369751_mem : ((2073369751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 10177]
    (by decide +kernel)) inv_217313_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5423653757_mem : ((5423653757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_516538453_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15133485877_mem : ((15133485877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1193]
    (by decide +kernel)) inv_67654589_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8107224577_mem : ((8107224577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_15133485877_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8707316881_mem : ((8707316881 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 1069]
    (by decide +kernel)) inv_204913_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9624158437_mem : ((9624158437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 13, 179]
    (by decide +kernel)) inv_501317_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10840080967_mem : ((10840080967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [211, 1597]
    (by decide +kernel)) inv_171571_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_154148312629_mem : ((154148312629 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 4621, 6719, 10903] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14451404309_mem : ((14451404309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_154148312629_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17758424083_mem : ((17758424083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 79, 4409]
    (by decide +kernel)) inv_155381_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18053298203_mem : ((18053298203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 59, 251]
    (by decide +kernel)) inv_606829_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58412748607_mem : ((58412748607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [983]
    (by decide +kernel)) inv_316922339_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66372364633_mem : ((66372364633 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 293]
    (by decide +kernel)) inv_27457799_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_106143197521_mem : ((106143197521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 13007]
    (by decide +kernel)) inv_836971_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_130828403753_mem : ((130828403753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29]
    (by decide +kernel)) inv_9624158437_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_133683279127_mem : ((133683279127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 74453]
    (by decide +kernel)) inv_504011_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_239473591967_mem : ((239473591967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 19, 23, 23]
    (by decide +kernel)) inv_1925321_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_365784606437_mem : ((365784606437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 439, 15901, 27947] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2772165645163_mem : ((2772165645163 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [28087]
    (by decide +kernel)) inv_131598991_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3290286005437_mem : ((3290286005437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [293, 1571, 2749, 3467] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4396030971209_mem : ((4396030971209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 67, 84059]
    (by decide +kernel)) inv_145703_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5979857533103_mem : ((5979857533103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7691]
    (by decide +kernel)) inv_2073369751_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8761882961593_mem : ((8761882961593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 131]
    (by decide +kernel)) inv_8107224577_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8827626633233_mem : ((8827626633233 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 31]
    (by decide +kernel)) inv_58412748607_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8913379128211_mem : ((8913379128211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 1153, 4663]
    (by decide +kernel)) inv_116341_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9409441729183_mem : ((9409441729183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_295843_mem) inv_169629463_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13021679996503_mem : ((13021679996503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 19, 63761]
    (by decide +kernel)) inv_4409747_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19065339046207_mem : ((19065339046207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 71, 99409]
    (by decide +kernel)) inv_327421_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21357089718883_mem : ((21357089718883 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_8761882961593_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_69015761672941_mem : ((69015761672941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [99317]
    (by decide +kernel)) inv_926538413_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_368146571198017_mem : ((368146571198017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 31, 409]
    (by decide +kernel)) inv_10840080967_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_957549746192989_mem : ((957549746192989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 107]
    (by decide +kernel)) inv_4396030971209_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1209543148221019_mem : ((1209543148221019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2741, 64279]
    (by decide +kernel)) inv_36613559_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5155456189306331_mem : ((5155456189306331 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41, 26003]
    (by decide +kernel)) inv_18053298203_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12176959477591453_mem : ((12176959477591453 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 101, 24103]
    (by decide +kernel)) inv_80353913_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16432100839559869_mem : ((16432100839559869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 13, 13, 601]
    (by decide +kernel)) inv_66372364633_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_105197015046573077_mem : ((105197015046573077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37, 71]
    (by decide +kernel)) inv_21357089718883_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_152688790404377551_mem : ((152688790404377551 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 79]
    (by decide +kernel)) inv_368146571198017_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_160151074962059591_mem : ((160151074962059591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 17]
    (by decide +kernel)) inv_69015761672941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_314360710833255503_mem : ((314360710833255503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 67, 179]
    (by decide +kernel)) inv_9409441729183_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_421899270920895479_mem : ((421899270920895479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59011]
    (by decide +kernel)) inv_19065339046207_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11379710487412394189_mem : ((11379710487412394189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_927807533_mem) inv_130828403753_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_29428864959278818291_mem : ((29428864959278818291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [373]
    (by decide +kernel)) inv_105197015046573077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_525048731558431772430181_mem : ((525048731558431772430181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7, 7, 11] (by decide +kernel)) inv_5423653757_mem) inv_239473591967_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14063805309600851047237_mem : ((14063805309600851047237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_525048731558431772430181_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2636963495550159571357_mem : ((2636963495550159571357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_14063805309600851047237_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_141265901547329977037_mem : ((141265901547329977037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2636963495550159571357_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_210931062248822592289_mem : ((210931062248822592289 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173]
    (by decide +kernel)) inv_11379710487412394189_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_222562909082187001457_mem : ((222562909082187001457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_17758424083_mem) inv_133683279127_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1243834082126750062931_mem : ((1243834082126750062931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [1129] (by decide +kernel)) inv_27678661_mem) inv_106143197521_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27343282647876311035889_mem : ((27343282647876311035889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 107, 223, 661, 9257,
    52879] (by decide +kernel)) inv_2222219_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20507461985907233276917_mem : ((20507461985907233276917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_27343282647876311035889_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1922574561178803119711_mem : ((1922574561178803119711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_20507461985907233276917_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2883861841768204679567_mem : ((2883861841768204679567 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1922574561178803119711_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_76688592481636863368461_mem : ((76688592481636863368461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 20431]
    (by decide +kernel)) inv_160151074962059591_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_133757195974724414245117_mem : ((133757195974724414245117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [229, 12041] (by decide +kernel)) inv_71609029_mem) inv_14451404309_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_440919543063415523365211_mem : ((440919543063415523365211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 31, 9281]
    (by decide +kernel)) inv_314360710833255503_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_556448335866283715950801_mem : ((556448335866283715950801 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 1483]
    (by decide +kernel)) inv_29428864959278818291_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2210132993341973511394785860203688668257567573523456250423969_mem :
    ((2210132993341973511394785860203688668257567573523456250423969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [1193] (by decide +kernel)) inv_152688790404377551_mem)
    inv_421899270920895479_mem) inv_76688592481636863368461_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p18600249643325969835_mem :
    (((18600249643325969835176849 * 10 ^ 100 +
      95018476245006763500068885163252841842450563748991 * 10 ^ 50 +
      40100092734757920389821660283793085831809994784311 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 41,
    839, 14869] (by decide +kernel)) inv_125921_mem) inv_13021679996503_mem)
    inv_957549746192989_mem) inv_133757195974724414245117_mem)
    inv_2210132993341973511394785860203688668257567573523456250423969_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p12809186622965212715_mem :
    (((12809186622 * 10 ^ 150 +
      96521271580258786431018235791941828696774616326551 * 10 ^ 100 +
      88509550867795035639286876234848748859948037300892 * 10 ^ 50 +
      94204809960810949249608428157453259792908778049909 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [263] (by decide +kernel)) inv_8827626633233_mem)
    inv_210931062248822592289_mem)
    inv_p18600249643325969835_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p89858001388529622899_mem :
    (((89858001388529622899 * 10 ^ 200 +
      84829234957658613164582762747602221396147654840108 * 10 ^ 150 +
      10991652949877895909606942686774578879237899283523 * 10 ^ 100 +
      10294606025947968359665265464005558906741210019446 * 10 ^ 50 +
      58214157336837951651006288824172744358437124052587 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67,
    6469] (by decide +kernel)) inv_2861861_mem) inv_2772165645163_mem) inv_3290286005437_mem)
    inv_440919543063415523365211_mem)
    inv_p12809186622965212715_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p96680381578775197749_mem :
    (((96680381578775197749075106610754557285713201 * 10 ^ 250 +
      44844656628896644513816952716461444622942711851943 * 10 ^ 200 +
      4169368622699491818773094743631083386919370105091 * 10 ^ 150 +
      8631642829448252132363618196067466083324309052817 * 10 ^ 100 +
      88454700638600851440587899369500565874625964423298 * 10 ^ 50 +
      78601249165234363860589673209503278847750732511179 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [191] (by decide +kernel))
    inv_596059_mem) inv_832613_mem) inv_163247431_mem) inv_1209543148221019_mem)
    inv_16432100839559869_mem) inv_1243834082126750062931_mem)
    inv_p89858001388529622899_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p24377608145359793284_mem :
    (((243776081453597932849204645062498967967 * 10 ^ 300 +
      30815594792475227160183753021071824285127618288885 * 10 ^ 250 +
      11275559363766110392033653547349761039637302678459 * 10 ^ 200 +
      20766170787227868602233040573695530653684137379302 * 10 ^ 150 +
      30617605876840523030163196043097573311794672968188 * 10 ^ 100 +
      72161210883552101062423045950610812092210098999841 * 10 ^ 50 +
      1733551528458551892571861084573927114984111498807 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41] (by decide +kernel))
    inv_365784606437_mem) inv_8913379128211_mem) inv_222562909082187001457_mem)
    inv_p96680381578775197749_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p57366112796569861095_mem :
    (((57366112796569861095239628330604634 * 10 ^ 350 +
      26695555010858781311698615120813254677261244151573 * 10 ^ 300 +
      70744467980512087213497779211235103626713761338664 * 10 ^ 250 +
      44678737631303772779822984243691991001290686771638 * 10 ^ 200 +
      14728974563371711511398020518275279190211099982717 * 10 ^ 150 +
      57476000379912574786906045728521516871547596605322 * 10 ^ 100 +
      188276104969364205500604013451226742889121997632 * 10 ^ 50 +
      93522451093179515884723685447305543066413433641741 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [127, 1723] (by decide +kernel))
    inv_176027351_mem) inv_5979857533103_mem) inv_141265901547329977037_mem)
    inv_p24377608145359793284_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p14035925877008226056_mem :
    (((1403592587700822605634990059 * 10 ^ 400 +
      14028389599988980134260790284628344612241983539007 * 10 ^ 350 +
      3792658700873983720638364511919408186954421562792 * 10 ^ 300 +
      42638221532023753657692159648412656271456562377392 * 10 ^ 250 +
      43140952617003559103281088305540326662885499823491 * 10 ^ 200 +
      598109617301741837079813257443380753516225919553 * 10 ^ 150 +
      26598334398235790853943014721564249383896116019024 * 10 ^ 100 +
      55710783430501825567339921803500377120156715770826 * 10 ^ 50 +
      20729177332169684188467604154276659992925254207877 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13,
    79] (by decide +kernel)) inv_1366279_mem) inv_108903271_mem) inv_8707316881_mem)
    inv_12176959477591453_mem)
    inv_p57366112796569861095_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 11) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1699_cofactor_mem :
    ((((2 ^ 1699 + 1) / 3 / 613143560050391252161 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5867]
    (by decide +kernel)) inv_311659_mem) inv_1219248683_mem) inv_2883861841768204679567_mem)
    inv_556448335866283715950801_mem)
    inv_p14035925877008226056_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1699_mem : ((((2 ^ 1699 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1699 + 1) / 3 = 118931 * 5155456189306331 *
    ((2 ^ 1699 + 1) / 3 / 613143560050391252161)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_118931_mem) inv_5155456189306331_mem)
    inv_two_pow_1699_cofactor_mem

theorem wild_le_one_thousand_sixhundred_ninetynine (j : ℕ) (hj : j % 6 = 1)
    (hj7 : 7 ≤ j) (hjJ : j ≤ 1699) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 1693 ∨ j = 1699) with h | rfl
  · exact wild_le_one_thousand_sixhundred_ninetythree j hj hj7 h
  · exact inv_two_pow_1699_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^1710)`. -/
theorem mem_of_forall_lt_two_pow_1710 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 1710 ≠ 2 ^ 1710 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 1699) (by norm_num)
    wild_le_one_thousand_sixhundred_ninetynine hx ?_ ih
  intro hd
  rw [show 1699 + 11 = 1710 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^1710)`. -/
theorem exists_least_not_mem_two_pow_1710 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 1710 = 2 ^ 1710 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_1710 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^1710 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_1710 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 1710 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_1710 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 1710 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
