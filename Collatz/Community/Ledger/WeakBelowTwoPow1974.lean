import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow1968

/-! # The weak 3x + 1 conjecture below `2^1974`

Continues `WeakBelowTwoPow1968` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 1963` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 1963`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_thousand_ninehundred_sixtythree`:
  `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 1963`;
* `mem_of_forall_lt_two_pow_1974`: the induction step holds outside the class `-1 (mod 2^1974)`;
* `mem_of_lt_two_pow_1974`: every positive integer below `2^1974 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_1974`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^1974)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_103643_mem : ((103643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [149, 317, 5869] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26251223_mem : ((26251223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 241, 821, 7699] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3284681_mem : ((3284681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [167]
    (by decide +kernel)) inv_26251223_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_164683_mem : ((164683 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [269]
    (by decide +kernel)) inv_3284681_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2891350379_mem : ((2891350379 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [419, 1103, 3257, 5153] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_878937463_mem : ((878937463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 233]
    (by decide +kernel)) inv_2891350379_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107912071237_mem : ((107912071237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_164683_mem) inv_878937463_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_80611607_mem : ((80611607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_107912071237_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_216052729_mem : ((216052729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 719]
    (by decide +kernel)) inv_80611607_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_274886088643_mem : ((274886088643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 47, 3613]
    (by decide +kernel)) inv_216052729_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42959490307_mem : ((42959490307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 43]
    (by decide +kernel)) inv_274886088643_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_321874303_mem : ((321874303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_42959490307_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5632157197_mem : ((5632157197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11677]
    (by decide +kernel)) inv_321874303_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2109949_mem : ((2109949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5632157197_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_110441_mem : ((110441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_2109949_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_110731_mem : ((110731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [2539, 29191] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_117779_mem : ((117779 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 31, 37, 4051] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_120233_mem : ((120233 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 127, 137, 401] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2838013_mem : ((2838013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 41, 2767, 6691] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32189723_mem : ((32189723 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 3187]
    (by decide +kernel)) inv_2838013_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_131968619_mem : ((131968619 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 509]
    (by decide +kernel)) inv_32189723_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2336671_mem : ((2336671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19]
    (by decide +kernel)) inv_131968619_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2221385407_mem : ((2221385407 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 503, 1009]
    (by decide +kernel)) inv_2336671_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41950730923_mem : ((41950730923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73, 347]
    (by decide +kernel)) inv_2221385407_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11629698133_mem : ((11629698133 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37]
    (by decide +kernel)) inv_41950730923_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2413656131_mem : ((2413656131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [277]
    (by decide +kernel)) inv_11629698133_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4201705069_mem : ((4201705069 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 467]
    (by decide +kernel)) inv_2413656131_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_955407589_mem : ((955407589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 61]
    (by decide +kernel)) inv_4201705069_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_356141_mem : ((356141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_955407589_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_127549_mem : ((127549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [239]
    (by decide +kernel)) inv_356141_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_128213_mem : ((128213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5693]
    (by decide +kernel)) inv_120233_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_133033_mem : ((133033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 23, 743, 1039] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2476129_mem : ((2476129 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [97, 2273, 7517] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17317981_mem : ((17317981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 19, 79]
    (by decide +kernel)) inv_2476129_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2460431_mem : ((2460431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19]
    (by decide +kernel)) inv_17317981_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_834439_mem : ((834439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [227]
    (by decide +kernel)) inv_2460431_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3082489_mem : ((3082489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 991]
    (by decide +kernel)) inv_834439_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_145643_mem : ((145643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 23]
    (by decide +kernel)) inv_3082489_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148073_mem : ((148073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 17, 17, 2749] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153887_mem : ((153887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 41]
    (by decide +kernel)) inv_148073_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1826311_mem : ((1826311 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 541]
    (by decide +kernel)) inv_110441_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16466843_mem : ((16466843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6029]
    (by decide +kernel)) inv_1826311_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_172213_mem : ((172213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_16466843_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_179903_mem : ((179903 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 2719, 25357] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_180391_mem : ((180391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [211, 971, 1181] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1417771_mem : ((1417771 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [33617, 56401] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3305989_mem : ((3305989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12511]
    (by decide +kernel)) inv_1417771_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1047499_mem : ((1047499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 17]
    (by decide +kernel)) inv_3305989_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1051814581_mem : ((1051814581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [151, 8893]
    (by decide +kernel)) inv_1047499_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196039_mem : ((196039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1051814581_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_203897_mem : ((203897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 29, 337, 2539] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_578489_mem : ((578489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 61, 79, 11467] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_706863217_mem : ((706863217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 97, 409, 683, 3181] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1053971_mem : ((1053971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_706863217_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_671047169459_mem : ((671047169459 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 23, 23, 37, 457]
    (by decide +kernel)) inv_1053971_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1005565189_mem : ((1005565189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_671047169459_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9183529_mem : ((9183529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7]
    (by decide +kernel)) inv_1005565189_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1487705125967_mem : ((1487705125967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7, 107] (by decide +kernel)) inv_578489_mem) inv_9183529_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4032297672217_mem : ((4032297672217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1447]
    (by decide +kernel)) inv_1487705125967_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1488813684517_mem : ((1488813684517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 283]
    (by decide +kernel)) inv_4032297672217_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40235707801_mem : ((40235707801 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29]
    (by decide +kernel)) inv_1488813684517_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_227283012017_mem : ((227283012017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 569]
    (by decide +kernel)) inv_40235707801_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_338891171_mem : ((338891171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_227283012017_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_281833823_mem : ((281833823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 97]
    (by decide +kernel)) inv_338891171_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4215354945649_mem : ((4215354945649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [223, 44893]
    (by decide +kernel)) inv_281833823_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_323731679767_mem : ((323731679767 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41]
    (by decide +kernel)) inv_4215354945649_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1028469239398267_mem : ((1028469239398267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 197, 223]
    (by decide +kernel)) inv_323731679767_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1541162696401_mem : ((1541162696401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1028469239398267_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_52146768703_mem : ((52146768703 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [181]
    (by decide +kernel)) inv_1541162696401_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39334734809_mem : ((39334734809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4027]
    (by decide +kernel)) inv_52146768703_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_208472139481_mem : ((208472139481 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7109]
    (by decide +kernel)) inv_39334734809_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_522219591671_mem : ((522219591671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 67]
    (by decide +kernel)) inv_208472139481_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1173820261_mem : ((1173820261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_522219591671_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_219433_mem : ((219433 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1173820261_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_213469961_mem : ((213469961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 31, 137, 677, 9929] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_399059_mem : ((399059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_213469961_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2158073_mem : ((2158073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [28871]
    (by decide +kernel)) inv_399059_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_340897_mem : ((340897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 13]
    (by decide +kernel)) inv_2158073_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2079251_mem : ((2079251 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23, 71]
    (by decide +kernel)) inv_340897_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9942036089_mem : ((9942036089 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [701, 4561]
    (by decide +kernel)) inv_2079251_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_662967941_mem : ((662967941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_9942036089_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_174623971_mem : ((174623971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1409]
    (by decide +kernel)) inv_662967941_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_227827_mem : ((227827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_174623971_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_230143_mem : ((230143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 4021, 7639] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_52856789_mem : ((52856789 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 81929]
    (by decide +kernel)) inv_172213_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1762333_mem : ((1762333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_52856789_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_758101_mem : ((758101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [577]
    (by decide +kernel)) inv_1762333_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_897319_mem : ((897319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3169]
    (by decide +kernel)) inv_758101_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_231131_mem : ((231131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [691]
    (by decide +kernel)) inv_897319_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_345176641_mem : ((345176641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 857, 2357, 9337] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_72226925437_mem : ((72226925437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 12203]
    (by decide +kernel)) inv_345176641_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27058039_mem : ((27058039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_72226925437_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7060373_mem : ((7060373 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7]
    (by decide +kernel)) inv_27058039_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16273331_mem : ((16273331 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23, 107]
    (by decide +kernel)) inv_7060373_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2899597_mem : ((2899597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [239]
    (by decide +kernel)) inv_16273331_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_766604807_mem : ((766604807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [829, 853]
    (by decide +kernel)) inv_2899597_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_83859367_mem : ((83859367 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73] (by decide +kernel))
    inv_766604807_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8081459549_mem : ((8081459549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [401, 1283]
    (by decide +kernel)) inv_83859367_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_735043289_mem : ((735043289 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_8081459549_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1095989_mem : ((1095989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_735043289_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48705871_mem : ((48705871 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 5419]
    (by decide +kernel)) inv_1095989_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_254941_mem : ((254941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_48705871_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_267719_mem : ((267719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 17, 19, 19, 1721] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_274163_mem : ((274163 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [6917, 52901] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_275027_mem : ((275027 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 1699, 27961] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_275531_mem : ((275531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 23]
    (by decide +kernel)) inv_145643_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2670463_mem : ((2670463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 19, 139, 70457] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_324517_mem : ((324517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [163]
    (by decide +kernel)) inv_2670463_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1315597_mem : ((1315597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 181, 409, 19013] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6071605669_mem : ((6071605669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1213, 2539]
    (by decide +kernel)) inv_1315597_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1135021_mem : ((1135021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_6071605669_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3121873_mem : ((3121873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 263]
    (by decide +kernel)) inv_1135021_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1391783150201_mem : ((1391783150201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 9433, 11003]
    (by decide +kernel)) inv_3121873_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1040715217_mem : ((1040715217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1391783150201_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2224840679_mem : ((2224840679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101, 113]
    (by decide +kernel)) inv_1040715217_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31577669_mem : ((31577669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_2224840679_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1787860741_mem : ((1787860741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37783]
    (by decide +kernel)) inv_31577669_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_334889_mem : ((334889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1787860741_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17106209_mem : ((17106209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 29, 1277, 28163] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_369841_mem : ((369841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_17106209_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_409351_mem : ((409351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1523]
    (by decide +kernel)) inv_179903_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_445969_mem : ((445969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11177, 26627] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_461191_mem : ((461191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1117]
    (by decide +kernel)) inv_275531_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23264163589_mem : ((23264163589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 733, 89599, 95027] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4357673_mem : ((4357673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_23264163589_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_478321_mem : ((478321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [293]
    (by decide +kernel)) inv_4357673_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_489113_mem : ((489113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 1597, 41081] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11649007_mem : ((11649007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 101, 733, 22817] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1650083_mem : ((1650083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19]
    (by decide +kernel)) inv_11649007_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_158238203_mem : ((158238203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 677]
    (by decide +kernel)) inv_1650083_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6986924071_mem : ((6986924071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 2741]
    (by decide +kernel)) inv_158238203_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_89067655087_mem : ((89067655087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17099]
    (by decide +kernel)) inv_6986924071_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_133201877_mem : ((133201877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_89067655087_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_498013_mem : ((498013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_133201877_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_599021_mem : ((599021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 1879, 20023] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11781563_mem : ((11781563 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 47, 829, 40559] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_614843_mem : ((614843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_11781563_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_626947_mem : ((626947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 181]
    (by decide +kernel)) inv_369841_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_631927_mem : ((631927 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [71, 101, 431, 1097] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_646537_mem : ((646537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [9011, 47881] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_677627_mem : ((677627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 41, 53, 127, 173] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2078123_mem : ((2078123 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 7, 43, 26459] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10745533_mem : ((10745533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [27743]
    (by decide +kernel)) inv_2078123_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1067861423_mem : ((1067861423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_133033_mem) inv_10745533_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_106892503_mem : ((106892503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_1067861423_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_192617740897_mem : ((192617740897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 181, 1063]
    (by decide +kernel)) inv_106892503_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_287203391_mem : ((287203391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_192617740897_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5268216847_mem : ((5268216847 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12241]
    (by decide +kernel)) inv_287203391_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_53073887496787_mem : ((53073887496787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173, 38861]
    (by decide +kernel)) inv_5268216847_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1352032099069_mem : ((1352032099069 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_53073887496787_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1007976217_mem : ((1007976217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1352032099069_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_753721_mem : ((753721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1007976217_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36113707237_mem : ((36113707237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 5, 349, 1307]
    (by decide +kernel)) inv_677627_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13461869_mem : ((13461869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_36113707237_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1502861_mem : ((1502861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [149]
    (by decide +kernel)) inv_13461869_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1373587597_mem : ((1373587597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [257, 19081]
    (by decide +kernel)) inv_1502861_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35506073_mem : ((35506073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_1373587597_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12562704641_mem : ((12562704641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43, 2203]
    (by decide +kernel)) inv_35506073_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12330526783_mem : ((12330526783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 131]
    (by decide +kernel)) inv_12562704641_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_99018797_mem : ((99018797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_12330526783_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_756667_mem : ((756667 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41] (by decide +kernel))
    inv_99018797_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3745087_mem : ((3745087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 101, 191]
    (by decide +kernel)) inv_103643_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_932549_mem : ((932549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [167]
    (by decide +kernel)) inv_3745087_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_959333_mem : ((959333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1373]
    (by decide +kernel)) inv_932549_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_435654953_mem : ((435654953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 60913]
    (by decide +kernel)) inv_959333_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_816037_mem : ((816037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_435654953_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_900587_mem : ((900587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 199, 61757] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5254139557_mem : ((5254139557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [151, 91081]
    (by decide +kernel)) inv_254941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_984167_mem : ((984167 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5254139557_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_995987_mem : ((995987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 19, 353, 3187] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1122937_mem : ((1122937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 67]
    (by decide +kernel)) inv_478321_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1279249_mem : ((1279249 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 59, 61, 49937] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2698277_mem : ((2698277 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [283, 2357, 5399] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1320161_mem : ((1320161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [653]
    (by decide +kernel)) inv_2698277_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1378943_mem : ((1378943 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 223, 19289] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_893246873_mem : ((893246873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 487, 6491, 10193] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56604859_mem : ((56604859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_893246873_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_111753599_mem : ((111753599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 31]
    (by decide +kernel)) inv_56604859_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2078980447_mem : ((2078980447 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 1531]
    (by decide +kernel)) inv_111753599_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16661809_mem : ((16661809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_2078980447_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1473097_mem : ((1473097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59] (by decide +kernel))
    inv_16661809_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1539661_mem : ((1539661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 431]
    (by decide +kernel)) inv_217369_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10421236781_mem : ((10421236781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 223, 12713]
    (by decide +kernel)) inv_984167_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10894517353_mem : ((10894517353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 79]
    (by decide +kernel)) inv_10421236781_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_310183561_mem : ((310183561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_10894517353_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12863890007_mem : ((12863890007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 11, 103]
    (by decide +kernel)) inv_310183561_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3474657490657_mem : ((3474657490657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 53, 179]
    (by decide +kernel)) inv_12863890007_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5180900831_mem : ((5180900831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3474657490657_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_250741842228259121_mem : ((250741842228259121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1009, 1637, 39107]
    (by decide +kernel)) inv_5180900831_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7855072791990327054959_mem : ((7855072791990327054959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 71] (by decide +kernel)) inv_117779_mem) inv_250741842228259121_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2645495919080658350053_mem : ((2645495919080658350053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 31]
    (by decide +kernel)) inv_7855072791990327054959_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24776747493887284747_mem : ((24776747493887284747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_2645495919080658350053_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_702229582286479468357_mem : ((702229582286479468357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 15131]
    (by decide +kernel)) inv_24776747493887284747_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_524573891150258567_mem : ((524573891150258567 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_702229582286479468357_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1611094630065870073_mem : ((1611094630065870073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [127, 173]
    (by decide +kernel)) inv_524573891150258567_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1784105133797782127_mem : ((1784105133797782127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 233]
    (by decide +kernel)) inv_1611094630065870073_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2028200688356058993787_mem : ((2028200688356058993787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 24923]
    (by decide +kernel)) inv_1784105133797782127_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16682607855371372581_mem : ((16682607855371372581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_2028200688356058993787_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3124864108773359_mem : ((3124864108773359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_16682607855371372581_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1050681197606947_mem : ((1050681197606947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 41]
    (by decide +kernel)) inv_3124864108773359_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20210438873291_mem : ((20210438873291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103]
    (by decide +kernel)) inv_1050681197606947_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30285372937_mem : ((30285372937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_20210438873291_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30311793377_mem : ((30311793377 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2677]
    (by decide +kernel)) inv_30285372937_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45196511_mem : ((45196511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_30311793377_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4273643917_mem : ((4273643917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89, 709]
    (by decide +kernel)) inv_45196511_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1597823_mem : ((1597823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4273643917_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1834783_mem : ((1834783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 3947, 44449] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_68274047_mem : ((68274047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 67, 21937, 24923] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25767836761_mem : ((25767836761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 97, 307]
    (by decide +kernel)) inv_68274047_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19306571_mem : ((19306571 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_25767836761_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_195139093_mem : ((195139093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 71]
    (by decide +kernel)) inv_19306571_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_182570754731401_mem : ((182570754731401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 29, 227, 8971]
    (by decide +kernel)) inv_195139093_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_136518510517_mem : ((136518510517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_182570754731401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2473038257_mem : ((2473038257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_136518510517_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1849231_mem : ((1849231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2473038257_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1857001_mem : ((1857001 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 463, 54787] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_556577191_mem : ((556577191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 109, 1109]
    (by decide +kernel)) inv_267719_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_595694201_mem : ((595694201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 521]
    (by decide +kernel)) inv_556577191_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13905959_mem : ((13905959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5]
    (by decide +kernel)) inv_595694201_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1890601_mem : ((1890601 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13]
    (by decide +kernel)) inv_13905959_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2055103_mem : ((2055103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 1049]
    (by decide +kernel)) inv_127549_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3881365441_mem : ((3881365441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [3067, 21559, 78737] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_412952467_mem : ((412952467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71] (by decide +kernel))
    inv_3881365441_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2159363_mem : ((2159363 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_412952467_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_116701072363_mem : ((116701072363 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 4003, 12203]
    (by decide +kernel)) inv_1279249_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2944942252919_mem : ((2944942252919 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13499]
    (by decide +kernel)) inv_116701072363_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4413000379_mem : ((4413000379 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2944942252919_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_160569179_mem : ((160569179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 37]
    (by decide +kernel)) inv_4413000379_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2281267_mem : ((2281267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_160569179_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2343613_mem : ((2343613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 83]
    (by decide +kernel)) inv_753721_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58494809_mem : ((58494809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 29383, 31259] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2711873_mem : ((2711873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_58494809_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13094149_mem : ((13094149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 1123]
    (by decide +kernel)) inv_2711873_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1370745487_mem : ((1370745487 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [69859]
    (by decide +kernel)) inv_13094149_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_207815539_mem : ((207815539 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [811]
    (by decide +kernel)) inv_1370745487_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_412620763_mem : ((412620763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 53]
    (by decide +kernel)) inv_207815539_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_89559522103_mem : ((89559522103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 59, 491]
    (by decide +kernel)) inv_412620763_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3846866923_mem : ((3846866923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23]
    (by decide +kernel)) inv_89559522103_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1566115804140661_mem : ((1566115804140661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 13, 53, 57641]
    (by decide +kernel)) inv_3846866923_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_291895341229_mem : ((291895341229 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1566115804140661_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10040268467_mem : ((10040268467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_291895341229_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3573272369_mem : ((3573272369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 19]
    (by decide +kernel)) inv_10040268467_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2677277_mem : ((2677277 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3573272369_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2788273_mem : ((2788273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 139]
    (by decide +kernel)) inv_2677277_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3101947_mem : ((3101947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 23, 43]
    (by decide +kernel)) inv_334889_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3402127_mem : ((3402127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 43]
    (by decide +kernel)) inv_2159363_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2287517899_mem : ((2287517899 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7] (by decide +kernel)) inv_626947_mem) inv_2788273_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3427849_mem : ((3427849 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2287517899_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3471577_mem : ((3471577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 23117, 80173] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_655886207_mem : ((655886207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [43, 59, 8849, 38993] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_211803413_mem : ((211803413 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [431]
    (by decide +kernel)) inv_655886207_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_409959971_mem : ((409959971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 167]
    (by decide +kernel)) inv_211803413_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9474721_mem : ((9474721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_409959971_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3964759_mem : ((3964759 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1117]
    (by decide +kernel)) inv_9474721_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4443557_mem : ((4443557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 30697]
    (by decide +kernel)) inv_110731_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4077041_mem : ((4077041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 17, 17]
    (by decide +kernel)) inv_4443557_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4427041_mem : ((4427041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 37]
    (by decide +kernel)) inv_3471577_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2974411879_mem : ((2974411879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1559, 1861]
    (by decide +kernel)) inv_275027_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4448273_mem : ((4448273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2974411879_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_68587763_mem : ((68587763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [269, 1669]
    (by decide +kernel)) inv_203897_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_183213187_mem : ((183213187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3583]
    (by decide +kernel)) inv_68587763_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4667269_mem : ((4667269 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_183213187_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4789363_mem : ((4789363 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 109]
    (by decide +kernel)) inv_3101947_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13178467807_mem : ((13178467807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 13, 16519]
    (by decide +kernel)) inv_631927_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11423904157_mem : ((11423904157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4651]
    (by decide +kernel)) inv_13178467807_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19249994638397_mem : ((19249994638397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 109, 439]
    (by decide +kernel)) inv_11423904157_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28759952149_mem : ((28759952149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_19249994638397_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5371007_mem : ((5371007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_28759952149_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14031133_mem : ((14031133 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 239, 2083, 3271] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3111378463_mem : ((3111378463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103, 11551]
    (by decide +kernel)) inv_14031133_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_220441009_mem : ((220441009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [379]
    (by decide +kernel)) inv_3111378463_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7473743_mem : ((7473743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [181]
    (by decide +kernel)) inv_220441009_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7482313_mem : ((7482313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 5, 5]
    (by decide +kernel)) inv_1597823_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10044623_mem : ((10044623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 67]
    (by decide +kernel)) inv_4667269_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10308031_mem : ((10308031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [89, 4001, 38713] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_57924481_mem : ((57924481 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 67, 83]
    (by decide +kernel)) inv_995987_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45005108339_mem : ((45005108339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 157, 1321]
    (by decide +kernel)) inv_57924481_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_370181599_mem : ((370181599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_45005108339_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10508143_mem : ((10508143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_370181599_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10794877_mem : ((10794877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 61, 73]
    (by decide +kernel)) inv_324517_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11491033_mem : ((11491033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7951]
    (by decide +kernel)) inv_10308031_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16784557_mem : ((16784557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 19, 5417, 31249] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18916519_mem : ((18916519 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 97]
    (by decide +kernel)) inv_7473743_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_54273727_mem : ((54273727 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [151, 691, 1511, 1847] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_104033653_mem : ((104033653 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1283]
    (by decide +kernel)) inv_54273727_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_240014380339_mem : ((240014380339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [13] (by decide +kernel)) inv_475141_mem) inv_104033653_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1798309543_mem : ((1798309543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_240014380339_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15034197439621_mem : ((15034197439621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [311, 17939]
    (by decide +kernel)) inv_1798309543_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11230725179_mem : ((11230725179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15034197439621_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_51379726231_mem : ((51379726231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 71]
    (by decide +kernel)) inv_11230725179_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1093942945993_mem : ((1093942945993 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [14251]
    (by decide +kernel)) inv_51379726231_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_807548259114588367_mem : ((807548259114588367 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 89, 139, 45737]
    (by decide +kernel)) inv_1093942945993_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_165059532825770047561_mem : ((165059532825770047561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_274163_mem) inv_807548259114588367_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_246112623497669057_mem : ((246112623497669057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_165059532825770047561_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2576453187164033_mem : ((2576453187164033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_246112623497669057_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4802037500927_mem : ((4802037500927 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2576453187164033_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7195860391_mem : ((7195860391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4802037500927_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25609643_mem : ((25609643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_7195860391_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_127237111_mem : ((127237111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 2251]
    (by decide +kernel)) inv_1849231_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36676081357_mem : ((36676081357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_153887_mem) inv_127237111_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27343003_mem : ((27343003 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_36676081357_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28989721_mem : ((28989721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 839]
    (by decide +kernel)) inv_324763_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_118035345577_mem : ((118035345577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 61, 83, 151, 3793, 5449] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18616213969_mem : ((18616213969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [421]
    (by decide +kernel)) inv_118035345577_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_180425533_mem : ((180425533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_18616213969_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_530660466983_mem : ((530660466983 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 223, 607]
    (by decide +kernel)) inv_180425533_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1640090729_mem : ((1640090729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_530660466983_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32564239_mem : ((32564239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_1640090729_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33954581_mem : ((33954581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37, 89]
    (by decide +kernel)) inv_1378943_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_158546999019341_mem : ((158546999019341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13, 23, 1999,
    2729] (by decide +kernel)) inv_1857001_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_307559113902827_mem : ((307559113902827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1301]
    (by decide +kernel)) inv_158546999019341_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19719247362557_mem : ((19719247362557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_307559113902827_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14701228153_mem : ((14701228153 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_19719247362557_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_71241041_mem : ((71241041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_14701228153_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_643134517_mem : ((643134517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12109]
    (by decide +kernel)) inv_71241041_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_334417099_mem : ((334417099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [347]
    (by decide +kernel)) inv_643134517_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_171372109_mem : ((171372109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 7]
    (by decide +kernel)) inv_334417099_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38073227_mem : ((38073227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [149]
    (by decide +kernel)) inv_171372109_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3071857541_mem : ((3071857541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41, 43, 127]
    (by decide +kernel)) inv_1834783_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20066313947_mem : ((20066313947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 337]
    (by decide +kernel)) inv_3071857541_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_464683067_mem : ((464683067 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_20066313947_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_280521066929_mem : ((280521066929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 9479]
    (by decide +kernel)) inv_464683067_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_168155109259147_mem : ((168155109259147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 103, 181]
    (by decide +kernel)) inv_280521066929_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11559613842053_mem : ((11559613842053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [367]
    (by decide +kernel)) inv_168155109259147_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_459035614607_mem : ((459035614607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_11559613842053_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1099905913529_mem : ((1099905913529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1607]
    (by decide +kernel)) inv_459035614607_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_822462049_mem : ((822462049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1099905913529_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38206279_mem : ((38206279 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_822462049_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39926329_mem : ((39926329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [86843]
    (by decide +kernel)) inv_614843_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44708143_mem : ((44708143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 233]
    (by decide +kernel)) inv_25609643_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44780557_mem : ((44780557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 61]
    (by decide +kernel)) inv_33954581_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46965973_mem : ((46965973 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 15313]
    (by decide +kernel)) inv_409351_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_64141908107_mem : ((64141908107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 3527, 8693]
    (by decide +kernel)) inv_107927_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5094187507_mem : ((5094187507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_64141908107_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59160769_mem : ((59160769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_5094187507_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_60474497_mem : ((60474497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7477]
    (by decide +kernel)) inv_10794877_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_60817417_mem : ((60817417 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 797]
    (by decide +kernel)) inv_5371007_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_68339317_mem : ((68339317 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 19, 59, 73, 10163] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153838931_mem : ((153838931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 881, 4153, 5623] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_68437961_mem : ((68437961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 19]
    (by decide +kernel)) inv_153838931_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_73943887_mem : ((73943887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43943]
    (by decide +kernel)) inv_1122937_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_77430763_mem : ((77430763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 89, 1187]
    (by decide +kernel)) inv_196039_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_82534937_mem : ((82534937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [99829]
    (by decide +kernel)) inv_4427041_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24147539149_mem : ((24147539149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 3373]
    (by decide +kernel)) inv_60474497_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_90462809_mem : ((90462809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_24147539149_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_100319707_mem : ((100319707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 19, 157]
    (by decide +kernel)) inv_1320161_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_888560711_mem : ((888560711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 42139]
    (by decide +kernel)) inv_900587_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_110959351_mem : ((110959351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [167]
    (by decide +kernel)) inv_888560711_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_134350087_mem : ((134350087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 643]
    (by decide +kernel)) inv_44708143_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_150790847_mem : ((150790847 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [2003, 4721, 21283] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_646197427_mem : ((646197427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [91459]
    (by decide +kernel)) inv_18916519_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_160258253_mem : ((160258253 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [331]
    (by decide +kernel)) inv_646197427_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_214141717_mem : ((214141717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [137, 4513]
    (by decide +kernel)) inv_231131_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_217751309_mem : ((217751309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1087]
    (by decide +kernel)) inv_134350087_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3250282597_mem : ((3250282597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 31, 151, 2801, 6637] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25979537152729_mem : ((25979537152729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73, 181, 809]
    (by decide +kernel)) inv_3250282597_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_232150148344391_mem : ((232150148344391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 461]
    (by decide +kernel)) inv_25979537152729_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_526947208598401_mem : ((526947208598401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73, 83]
    (by decide +kernel)) inv_232150148344391_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_466923954987273517_mem : ((466923954987273517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [457, 2593]
    (by decide +kernel)) inv_526947208598401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1749215615586689_mem : ((1749215615586689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_466923954987273517_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_661835938218121_mem : ((661835938218121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1013]
    (by decide +kernel)) inv_1749215615586689_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_495881072591_mem : ((495881072591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_661835938218121_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4074719969_mem : ((4074719969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_495881072591_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_223631297_mem : ((223631297 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [293]
    (by decide +kernel)) inv_4074719969_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_245594507_mem : ((245594507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 41, 9067, 23831] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_293606077_mem : ((293606077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13, 19, 281]
    (by decide +kernel)) inv_646537_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1141800713_mem : ((1141800713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1693]
    (by decide +kernel)) inv_90462809_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20307375343_mem : ((20307375343 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 67, 71]
    (by decide +kernel)) inv_1141800713_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2869631619521_mem : ((2869631619521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_756667_mem) inv_20307375343_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2150073641_mem : ((2150073641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2869631619521_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_324438403_mem : ((324438403 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101]
    (by decide +kernel)) inv_2150073641_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_477796303_mem : ((477796303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 43, 829, 919, 1597] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_772000351_mem : ((772000351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 9497]
    (by decide +kernel)) inv_7482313_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_859477427_mem : ((859477427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 28579]
    (by decide +kernel)) inv_11491033_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4089869723_mem : ((4089869723 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 20549]
    (by decide +kernel)) inv_3964759_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_913970017_mem : ((913970017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 109]
    (by decide +kernel)) inv_4089869723_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2554855612159_mem : ((2554855612159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_38073227_mem) inv_44780557_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_417301590997_mem : ((417301590997 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [109]
    (by decide +kernel)) inv_2554855612159_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_187287940691_mem : ((187287940691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 43]
    (by decide +kernel)) inv_417301590997_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5017421523781_mem : ((5017421523781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 3257]
    (by decide +kernel)) inv_187287940691_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_939826709_mem : ((939826709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5017421523781_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1047540449_mem : ((1047540449 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 9619]
    (by decide +kernel)) inv_4789363_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15377487973_mem : ((15377487973 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 7, 7, 7, 14503, 23623]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43700056241_mem : ((43700056241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [15217]
    (by decide +kernel)) inv_15377487973_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4072445599_mem : ((4072445599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5]
    (by decide +kernel)) inv_43700056241_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1062641123_mem : ((1062641123 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7]
    (by decide +kernel)) inv_4072445599_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9898817367281_mem : ((9898817367281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [673, 9283]
    (by decide +kernel)) inv_1062641123_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1383718879_mem : ((1383718879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9898817367281_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1439154797_mem : ((1439154797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1123]
    (by decide +kernel)) inv_859477427_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1769161841_mem : ((1769161841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [797, 57587]
    (by decide +kernel)) inv_103099_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1918543657_mem : ((1918543657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157, 349]
    (by decide +kernel)) inv_46965973_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3488717447_mem : ((3488717447 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157, 3541]
    (by decide +kernel)) inv_16784557_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3705651479_mem : ((3705651479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 181, 68279, 80039] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_91598111897_mem : ((91598111897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 1667]
    (by decide +kernel)) inv_1383718879_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5273284123841_mem : ((5273284123841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7699]
    (by decide +kernel)) inv_91598111897_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4938765101_mem : ((4938765101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_5273284123841_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5855327197_mem : ((5855327197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 41, 47]
    (by decide +kernel)) inv_324438403_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11456125651_mem : ((11456125651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [52181]
    (by decide +kernel)) inv_293606077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5889396599_mem : ((5889396599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 11]
    (by decide +kernel)) inv_11456125651_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7577558201_mem : ((7577558201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 347]
    (by decide +kernel)) inv_477796303_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8012456887_mem : ((8012456887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 53, 71, 113, 313, 8059] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8388539587_mem : ((8388539587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2803]
    (by decide +kernel)) inv_8012456887_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_86452614697_mem : ((86452614697 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 1787]
    (by decide +kernel)) inv_913970017_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8760776327_mem : ((8760776327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [541]
    (by decide +kernel)) inv_86452614697_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18770874833_mem : ((18770874833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [89, 4483, 6007, 10453] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_149163760099_mem : ((149163760099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5303]
    (by decide +kernel)) inv_18770874833_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6169649855854151_mem : ((6169649855854151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_110959351_mem) inv_149163760099_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9245229554227_mem : ((9245229554227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_6169649855854151_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13853990341_mem : ((13853990341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9245229554227_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17803818677_mem : ((17803818677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 95219]
    (by decide +kernel)) inv_100319707_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17853605279_mem : ((17853605279 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [503, 3203]
    (by decide +kernel)) inv_59160769_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3047365098731_mem : ((3047365098731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 139, 5689]
    (by decide +kernel)) inv_939826709_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26774581189_mem : ((26774581189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_3047365098731_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28844286467_mem : ((28844286467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 211]
    (by decide +kernel)) inv_17853605279_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2038047786239_mem : ((2038047786239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 4817, 27701]
    (by decide +kernel)) inv_4077041_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28868967151_mem : ((28868967151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_2038047786239_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_91976907791_mem : ((91976907791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 157, 22283]
    (by decide +kernel)) inv_816037_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_92162970869_mem : ((92162970869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 16759]
    (by decide +kernel)) inv_5889396599_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_122720027473_mem : ((122720027473 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_599021_mem) inv_27343003_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_139129347083_mem : ((139129347083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 41]
    (by decide +kernel)) inv_26774581189_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_160339221191_mem : ((160339221191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1487]
    (by decide +kernel)) inv_28868967151_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_220939892939_mem : ((220939892939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 359, 36931]
    (by decide +kernel)) inv_4448273_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6681623050031_mem : ((6681623050031 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2861, 7193]
    (by decide +kernel)) inv_217751309_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_235291920593_mem : ((235291920593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_6681623050031_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11967492167186623_mem : ((11967492167186623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 37, 677, 34253]
    (by decide +kernel)) inv_1439154797_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_633125676093061_mem : ((633125676093061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [283]
    (by decide +kernel)) inv_11967492167186623_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_236006091983_mem : ((236006091983 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_633125676093061_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_256583278717_mem : ((256583278717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 29, 157, 4651]
    (by decide +kernel)) inv_1473097_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_257690769989_mem : ((257690769989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1879]
    (by decide +kernel)) inv_91976907791_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_379633163177_mem : ((379633163177 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 9439, 44119]
    (by decide +kernel)) inv_489113_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_481684548643_mem : ((481684548643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 673]
    (by decide +kernel)) inv_4938765101_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_600966417451_mem : ((600966417451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_10044623_mem) inv_39926329_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3259071322513_mem : ((3259071322513 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 727, 727, 23531, 25057] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_677483918987_mem : ((677483918987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139]
    (by decide +kernel)) inv_3259071322513_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_740862329869_mem : ((740862329869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 293, 499, 4877, 23909] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1349759914241_mem : ((1349759914241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 43]
    (by decide +kernel)) inv_220939892939_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6618474083071_mem : ((6618474083071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 953]
    (by decide +kernel)) inv_677483918987_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6795853937617_mem : ((6795853937617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17599]
    (by decide +kernel)) inv_257690769989_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7357222683611_mem : ((7357222683611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 43, 38993]
    (by decide +kernel)) inv_68437961_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10013515711651_mem : ((10013515711651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157, 263, 367]
    (by decide +kernel)) inv_1769161841_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10546695963533_mem : ((10546695963533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 101]
    (by decide +kernel)) inv_7357222683611_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17536649083157_mem : ((17536649083157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3547]
    (by decide +kernel)) inv_6618474083071_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18688655672749_mem : ((18688655672749 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11551, 54167]
    (by decide +kernel)) inv_160258253_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22331623638647_mem : ((22331623638647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_3402127_mem) inv_8760776327_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_188338723967077_mem : ((188338723967077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 1409]
    (by decide +kernel)) inv_10546695963533_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_117195834460589_mem : ((117195834460589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 17]
    (by decide +kernel)) inv_188338723967077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24600619634033_mem : ((24600619634033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [281]
    (by decide +kernel)) inv_117195834460589_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_120984411471854477909_mem : ((120984411471854477909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 37, 61, 10337,
    43117] (by decide +kernel)) inv_1047540449_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_625559508167283530507_mem : ((625559508167283530507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 103]
    (by decide +kernel)) inv_120984411471854477909_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_937401860390534761_mem : ((937401860390534761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_625559508167283530507_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34346478932554489_mem : ((34346478932554489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7]
    (by decide +kernel)) inv_937401860390534761_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1622819815102643_mem : ((1622819815102643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 23]
    (by decide +kernel)) inv_34346478932554489_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41340564720397_mem : ((41340564720397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_1622819815102643_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1684465450903709_mem : ((1684465450903709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 71, 227]
    (by decide +kernel)) inv_10013515711651_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58081406886901_mem : ((58081406886901 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37]
    (by decide +kernel)) inv_1684465450903709_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_65943611296841_mem : ((65943611296841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [857, 13553]
    (by decide +kernel)) inv_7577558201_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_94692050898463_mem : ((94692050898463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 13, 19, 67]
    (by decide +kernel)) inv_139129347083_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_190766799989453_mem : ((190766799989453 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 23, 2087]
    (by decide +kernel)) inv_379633163177_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_661546435836661_mem : ((661546435836661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101, 997]
    (by decide +kernel)) inv_17536649083157_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_350477803930913_mem : ((350477803930913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 109]
    (by decide +kernel)) inv_661546435836661_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_452466894675493_mem : ((452466894675493 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7, 29] (by decide +kernel)) inv_3427849_mem) inv_3488717447_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_499115663317597_mem : ((499115663317597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 337] (by decide +kernel)) inv_10508143_mem) inv_150790847_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1464812227683587_mem : ((1464812227683587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3917]
    (by decide +kernel)) inv_499115663317597_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4559063431916299_mem : ((4559063431916299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 67]
    (by decide +kernel)) inv_1464812227683587_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_810550620116593_mem : ((810550620116593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 17]
    (by decide +kernel)) inv_4559063431916299_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_892290037134577_mem : ((892290037134577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [997, 7487]
    (by decide +kernel)) inv_160339221191_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_918256408876823_mem : ((918256408876823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [75571] (by decide +kernel)) inv_498013_mem) inv_32564239_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1474502668586569_mem : ((1474502668586569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 37, 167]
    (by decide +kernel)) inv_58081406886901_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1687358426462147_mem : ((1687358426462147 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 1399]
    (by decide +kernel)) inv_94692050898463_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1982160542662231_mem : ((1982160542662231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [733] (by decide +kernel)) inv_1890601_mem) inv_1918543657_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2017910631663931_mem : ((2017910631663931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [233, 281]
    (by decide +kernel)) inv_41340564720397_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2303362287147463_mem : ((2303362287147463 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [157] (by decide +kernel)) inv_152629_mem) inv_256583278717_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3289187980318231_mem : ((3289187980318231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101, 499, 947]
    (by decide +kernel)) inv_92162970869_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2523403428127607_mem : ((2523403428127607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 79]
    (by decide +kernel)) inv_3289187980318231_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3398548707550949_mem : ((3398548707550949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 17, 13921]
    (by decide +kernel)) inv_740862329869_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_82904616085787773_mem : ((82904616085787773 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4129, 4999, 24091]
    (by decide +kernel)) inv_223631297_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4235195524633478071_mem : ((4235195524633478071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 1103]
    (by decide +kernel)) inv_82904616085787773_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6346446840110107_mem : ((6346446840110107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4235195524633478071_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_92156237561748749_mem : ((92156237561748749 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 31] (by decide +kernel)) inv_214141717_mem) inv_3705651479_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10775409505785497239_mem : ((10775409505785497239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 16427]
    (by decide +kernel)) inv_92156237561748749_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16146967291386859_mem : ((16146967291386859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_10775409505785497239_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33463633266574867182037_mem : ((33463633266574867182037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_235291920593_mem) inv_190766799989453_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3247490468047821096175817_mem : ((3247490468047821096175817 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [64891]
    (by decide +kernel)) inv_33463633266574867182037_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1290441664614429903773641_mem : ((1290441664614429903773641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 41]
    (by decide +kernel)) inv_3247490468047821096175817_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_964936439143392251077_mem : ((964936439143392251077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1290441664614429903773641_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_180384429052229359_mem : ((180384429052229359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_964936439143392251077_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_138616737260625307_mem : ((138616737260625307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 19, 31]
    (by decide +kernel)) inv_180384429052229359_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38650094236188269_mem : ((38650094236188269 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 17]
    (by decide +kernel)) inv_138616737260625307_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44430884365382149_mem : ((44430884365382149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [263, 1871, 2089]
    (by decide +kernel)) inv_28844286467_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_90198161840524873_mem : ((90198161840524873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 46747]
    (by decide +kernel)) inv_1474502668586569_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63197166733229167_mem : ((63197166733229167 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [937]
    (by decide +kernel)) inv_90198161840524873_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8014076891379396375521_mem : ((8014076891379396375521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [23, 23] (by decide +kernel)) inv_28989721_mem) inv_350477803930913_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25733448344816485547941_mem : ((25733448344816485547941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [8597]
    (by decide +kernel)) inv_8014076891379396375521_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4820201363289801239_mem : ((4820201363289801239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_25733448344816485547941_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_89451898993622250876949_mem : ((89451898993622250876949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 13, 191, 401]
    (by decide +kernel)) inv_4820201363289801239_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16705409423609733107_mem : ((16705409423609733107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_89451898993622250876949_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_137407405528195711_mem : ((137407405528195711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_16705409423609733107_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_174147971648442751_mem : ((174147971648442751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_8388539587_mem) inv_13853990341_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_226883232301491547_mem : ((226883232301491547 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6829]
    (by decide +kernel)) inv_44430884365382149_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_249858327214219679_mem : ((249858327214219679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 6037]
    (by decide +kernel)) inv_2523403428127607_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_900542352216905273_mem : ((900542352216905273 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_710849_mem) inv_3398548707550949_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44820221138523064613_mem : ((44820221138523064613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 59, 73]
    (by decide +kernel)) inv_900542352216905273_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_692200405757597404597_mem : ((692200405757597404597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 17, 97]
    (by decide +kernel)) inv_44820221138523064613_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_258540988206273931_mem : ((258540988206273931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_692200405757597404597_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_333658441480519931_mem : ((333658441480519931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 311, 4507]
    (by decide +kernel)) inv_18688655672749_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_794510961361975157_mem : ((794510961361975157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_2343613_mem) inv_452466894675493_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2364362189680409423_mem : ((2364362189680409423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107, 33151]
    (by decide +kernel)) inv_892290037134577_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22696970896619300971_mem : ((22696970896619300971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [5, 53, 157] (by decide +kernel)) inv_180391_mem)
    inv_219433_mem) inv_73943887_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28462243745106538981_mem : ((28462243745106538981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 241]
    (by decide +kernel)) inv_2364362189680409423_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47525496246067249049_mem : ((47525496246067249049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [37, 47] (by decide +kernel)) inv_77430763_mem) inv_236006091983_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_412374550010145705583_mem : ((412374550010145705583 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 19, 23, 349]
    (by decide +kernel)) inv_258540988206273931_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1057378805091816841717_mem : ((1057378805091816841717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 7, 61] (by decide +kernel)) inv_245594507_mem) inv_1349759914241_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1905736507055507171797_mem : ((1905736507055507171797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5, 5, 53, 6997] (by decide +kernel)) inv_227827_mem) inv_481684548643_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7823292682468017670831_mem : ((7823292682468017670831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 61, 97]
    (by decide +kernel)) inv_28462243745106538981_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2398467098563225756511_mem : ((2398467098563225756511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41]
    (by decide +kernel)) inv_7823292682468017670831_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21607085688290867720602327_mem : ((21607085688290867720602327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4517, 7741]
    (by decide +kernel)) inv_412374550010145705583_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23536482110980350113649631_mem : ((23536482110980350113649631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5827]
    (by decide +kernel)) inv_21607085688290867720602327_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9107493326808631493180161_mem : ((9107493326808631493180161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 37]
    (by decide +kernel)) inv_23536482110980350113649631_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_259304255558487510045589_mem : ((259304255558487510045589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_9107493326808631493180161_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_304055921900485901268763_mem : ((304055921900485901268763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 41, 827]
    (by decide +kernel)) inv_2398467098563225756511_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_831922390686965649346193_mem : ((831922390686965649346193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 367]
    (by decide +kernel)) inv_304055921900485901268763_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10440791395246803981928787_mem : ((10440791395246803981928787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 443]
    (by decide +kernel)) inv_831922390686965649346193_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_133251121699889046448935671_mem : ((133251121699889046448935671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13627]
    (by decide +kernel)) inv_10440791395246803981928787_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_399720703048205661073332299683_mem :
    ((399720703048205661073332299683 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [5, 11] (by decide +kernel)) inv_128213_mem)
    inv_6795853937617_mem) inv_22331623638647_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_528968613811405742223717731415782459_mem :
    ((528968613811405742223717731415782459 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [23, 79, 157, 10399] (by decide +kernel)) inv_461191_mem) inv_259304255558487510045589_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_791079681672092336326596806703563_mem :
    ((791079681672092336326596806703563 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_528968613811405742223717731415782459_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5530714814268987286638854527784484059_mem :
    ((5530714814268987286638854527784484059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [223, 41969]
    (by decide +kernel)) inv_791079681672092336326596806703563_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15071703587009762935108531518335707266547769828231_mem :
    ((15071703587009762935108531518335707266547769828231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [281, 727] (by decide +kernel)) inv_17803818677_mem)
    inv_5530714814268987286638854527784484059_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22584970410104539862799997280223337562259395347_mem :
    ((22584970410104539862799997280223337562259395347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15071703587009762935108531518335707266547769828231_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_800523769544246913590338811872751688403660987081_mem :
    ((800523769544246913590338811872751688403660987081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11, 1567]
    (by decide +kernel)) inv_22584970410104539862799997280223337562259395347_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14182409925874468640553963024674579435762092860167021_mem :
    ((14182409925874468640553963024674579435762092860167021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 94771]
    (by decide +kernel)) inv_800523769544246913590338811872751688403660987081_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2645985152050262756435359776534403705615902389356459_mem :
    ((2645985152050262756435359776534403705615902389356459 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 13]
    (by decide +kernel)) inv_14182409925874468640553963024674579435762092860167021_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p17852212066424113639_mem :
    (((17852212066424113639926395232697775810688513 * 10 ^ 50 +
      20674212030600366402399507166707992689352755840271 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [17, 199, 11059] (by decide +kernel))
    inv_6346446840110107_mem) inv_1905736507055507171797_mem)
    inv_2645985152050262756435359776534403705615902389356459_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p26621425508618310870_mem :
    (((266214255086183 * 10 ^ 150 +
      10870456362021371470581262549679466150195908706866 * 10 ^ 100 +
      99253815949997244862183371207266374030281582609184 * 10 ^ 50 +
      72514321274192686472322413207642442459826521630429 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_445969_mem) inv_2055103_mem) inv_24600619634033_mem) inv_2017910631663931_mem)
    inv_249858327214219679_mem) inv_333658441480519931_mem)
    inv_p17852212066424113639_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p13856258812634790408_mem :
    (((1385625881263479040890 * 10 ^ 200 +
      6326847042384139602179643873068627442482243811586 * 10 ^ 150 +
      75055537710706465180829159606561759071930233156077 * 10 ^ 100 +
      70012693599439752712018332944947183084132062480326 * 10 ^ 50 +
      41303435527547029894330061991609253547810117882669 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 79]
    (by decide +kernel)) inv_230143_mem) inv_5855327197_mem) inv_1687358426462147_mem)
    inv_133251121699889046448935671_mem)
    inv_p26621425508618310870_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p27412585884863236314_mem :
    (((274125858848632363142891505756 * 10 ^ 250 +
      96767213046196421537504260060885717908071983471061 * 10 ^ 200 +
      97833842966707328510788881169807835721688145130759 * 10 ^ 150 +
      20946956245046570314298819044344646812062925359182 * 10 ^ 100 +
      22228003896155610978219120131430197580527713402016 * 10 ^ 50 +
      24709493581908950334026089225882280017713001695833 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand []
    (by decide +kernel)) inv_2281267_mem) inv_600966417451_mem) inv_918256408876823_mem)
    inv_399720703048205661073332299683_mem)
    inv_p13856258812634790408_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p11361267776790851785_mem :
    (((1136126777679085178554401306971616094007212331232 * 10 ^ 300 +
      45004778613901001133007422616306663181922515320744 * 10 ^ 250 +
      91494676901002693585937180859347441671072366958854 * 10 ^ 200 +
      28747194464166480102379341602228641507615366501760 * 10 ^ 150 +
      28646469287201433725856925385124860949547017995833 * 10 ^ 100 +
      50167638099411240169202696549560909749066638850285 * 10 ^ 50 +
      73362025284869365877032590553973064938551192178591 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 4481,
    5113] (by decide +kernel)) inv_65943611296841_mem) inv_810550620116593_mem)
    inv_226883232301491547_mem) inv_22696970896619300971_mem)
    inv_p27412585884863236314_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p53638220987004297100_mem :
    (((53638220987004297100970688377097696019911444521 * 10 ^ 350 +
      5248033650574097013895093320576637898505252074853 * 10 ^ 300 +
      61920213401466475564564585545056565646491611477990 * 10 ^ 250 +
      301689141562900824744270792018497218318107929733 * 10 ^ 200 +
      35100697786294701712448297373007004296038045767415 * 10 ^ 150 +
      95376217016419539966498721966454785932236409013349 * 10 ^ 100 +
      97725182281223253320367284916759430658270320034414 * 10 ^ 50 +
      92067041846218115254198768409630219662048471336173 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1033]
    (by decide +kernel)) inv_60817417_mem) inv_82534937_mem) inv_38650094236188269_mem)
    inv_63197166733229167_mem)
    inv_p11361267776790851785_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p64422620970283663134_mem :
    (((64422620970283663134564954995650991 * 10 ^ 400 +
      80529395859815427831446908712082153631988686106852 * 10 ^ 350 +
      79325376421975662097964727184622539400832153026629 * 10 ^ 300 +
      751939356707130410168186444588474571225718789734 * 10 ^ 250 +
      40785765289730627887912195820742735506372856153555 * 10 ^ 200 +
      6978453442323828402082713971562112522495745097466 * 10 ^ 150 +
      39469799721430805299303593868995468864288870698068 * 10 ^ 100 +
      34512969660751029523942608458082795041710580285428 * 10 ^ 50 +
      23579234124958195524024465419459449163368285236627 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_1539661_mem) inv_1982160542662231_mem) inv_47525496246067249049_mem)
    inv_p53638220987004297100_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p16189003863697706714_mem :
    (((1618900386369770671401 * 10 ^ 450 +
      38159399895043311132935194339987245568176092056297 * 10 ^ 400 +
      69726718763839515162590074236692206314680186744988 * 10 ^ 350 +
      76524992208773506989246923877241370280203589588539 * 10 ^ 300 +
      30322200245883235922242569548401821904653714948269 * 10 ^ 250 +
      69544366781574592933497630482217628414994185600658 * 10 ^ 200 +
      3410820902541072413552785323169823347607646884583 * 10 ^ 150 +
      36136945587307627199046141233785245542349949932212 * 10 ^ 100 +
      70619198716346500865179368408740705148973653139831 * 10 ^ 50 +
      65813757721399846451551793638295909040825420872511 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31219] (by decide +kernel))
    inv_38206279_mem) inv_122720027473_mem) inv_174147971648442751_mem)
    inv_p64422620970283663134_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p16882930643122889154_mem :
    (((1688293064312288915459410 * 10 ^ 500 +
      92771497811254039048976934168707300699803460892501 * 10 ^ 450 +
      73464151533858947319264386653347952318095867210912 * 10 ^ 400 +
      85920967497889283172228526335165277662255525526106 * 10 ^ 350 +
      390481265676490770345380757538369909503032064760 * 10 ^ 300 +
      3214543108669266044700994701087955494405593675810 * 10 ^ 250 +
      21701868616325043219538196630718661610339594810264 * 10 ^ 200 +
      25363968517823462757570251871966552524985788322275 * 10 ^ 150 +
      28680666330468845490436340763213366131504772688114 * 10 ^ 100 +
      31381587969224035864925591495011831254108489696947 * 10 ^ 50 +
      34386367872741807010652605428276378484588834355347 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 47] (by decide +kernel))
    inv_16146967291386859_mem) inv_794510961361975157_mem) inv_1057378805091816841717_mem)
    inv_p16189003863697706714_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1963_cofactor_mem :
    ((((2 ^ 1963 + 1) / 3 / 51118143391292827 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [49003]
    (by decide +kernel)) inv_68339317_mem) inv_772000351_mem) inv_2303362287147463_mem)
    inv_137407405528195711_mem)
    inv_p16882930643122889154_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1963_mem : ((((2 ^ 1963 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1963 + 1) / 3 = [2731].prod * 18717738334417 *
    ((2 ^ 1963 + 1) / 3 / 51118143391292827)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2731]
    (by decide +kernel)) inv_18717738334417_mem)
    inv_two_pow_1963_cofactor_mem

theorem wild_le_one_thousand_ninehundred_sixtythree (j : ℕ) (hj : j % 6 = 1)
    (hj7 : 7 ≤ j) (hjJ : j ≤ 1963) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 1957 ∨ j = 1963) with h | rfl
  · exact wild_le_one_thousand_ninehundred_fiftyseven j hj hj7 h
  · exact inv_two_pow_1963_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^1974)`. -/
theorem mem_of_forall_lt_two_pow_1974 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 1974 ≠ 2 ^ 1974 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 1963) (by norm_num)
    wild_le_one_thousand_ninehundred_sixtythree hx ?_ ih
  intro hd
  rw [show 1963 + 11 = 1974 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^1974)`. -/
theorem exists_least_not_mem_two_pow_1974 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 1974 = 2 ^ 1974 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_1974 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^1974 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_1974 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 1974 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_1974 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 1974 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
