import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow1458

/-! # The weak 3x + 1 conjecture below `2^1464`

Continues `WeakBelowTwoPow1458` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 1453` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 1453`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_thousand_fourhundred_fiftythree`:
  `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 1453`;
* `mem_of_forall_lt_two_pow_1464`: the induction step holds outside the class `-1 (mod 2^1464)`;
* `mem_of_lt_two_pow_1464`: every positive integer below `2^1464 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_1464`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^1464)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_134777_mem : ((134777 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 71881] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_136573_mem : ((136573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [71, 10259] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_161411_mem : ((161411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [523, 823] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_217081_mem : ((217081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 19, 1741] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_263077_mem : ((263077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 683, 719] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_304163_mem : ((304163 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 8111] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_339557_mem : ((339557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 41, 631] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_349397_mem : ((349397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [911, 4091] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_553123_mem : ((553123 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 131, 3217] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_362987_mem : ((362987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_553123_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3964963_mem : ((3964963 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 19, 39749] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2602007_mem : ((2602007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_3964963_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_557573_mem : ((557573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2602007_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_704801_mem : ((704801 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_110557_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_715193_mem : ((715193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 13, 23473] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_747499_mem : ((747499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [191, 36527] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1176191_mem : ((1176191 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 379, 4729] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1401713_mem : ((1401713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 719, 4159] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1447807_mem : ((1447807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 163, 911] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1790479_mem : ((1790479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7193, 9293] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2031937_mem : ((2031937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 101, 2617] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2946439_mem : ((2946439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 53, 107, 163] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23013637_mem : ((23013637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 29, 37, 10399] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4315057_mem : ((4315057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_23013637_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3005129_mem : ((3005129 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_4315057_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3199577_mem : ((3199577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 53, 2927] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3719389_mem : ((3719389 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 11, 11, 1171] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5634617_mem : ((5634617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_3005129_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5918189_mem : ((5918189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 19, 43717] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7433689_mem : ((7433689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 61, 32497] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45753541_mem : ((45753541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 11, 11, 37, 991] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8578789_mem : ((8578789 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_45753541_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10094267_mem : ((10094267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_217081_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12154061_mem : ((12154061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_2946439_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17603489_mem : ((17603489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 277, 3259] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13202617_mem : ((13202617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_17603489_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16293307_mem : ((16293307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 953, 12577] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21117631_mem : ((21117631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_2031937_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21123293_mem : ((21123293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 17, 151, 3491] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41494469_mem : ((41494469 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [821]
    (by decide +kernel)) inv_134777_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66886627_mem : ((66886627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [653]
    (by decide +kernel)) inv_136573_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43894349_mem : ((43894349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_66886627_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45577729_mem : ((45577729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_12154061_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_52447489_mem : ((52447489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11717, 23873] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_740436937_mem : ((740436937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 17]
    (by decide +kernel)) inv_21117631_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_79332529_mem : ((79332529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_740436937_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_93743537_mem : ((93743537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 151, 467, 709] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_94727929_mem : ((94727929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 397, 96827] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_129502063_mem : ((129502063 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 389]
    (by decide +kernel)) inv_161411_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153407381_mem : ((153407381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 23]
    (by decide +kernel)) inv_362987_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_155604259_mem : ((155604259 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_41494469_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38564531989_mem : ((38564531989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 107]
    (by decide +kernel)) inv_21123293_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1807712437_mem : ((1807712437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_38564531989_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_169473041_mem : ((169473041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1807712437_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_171455429_mem : ((171455429 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 239]
    (by decide +kernel)) inv_704801_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_251756143_mem : ((251756143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19]
    (by decide +kernel)) inv_3719389_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_289030891_mem : ((289030891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 181]
    (by decide +kernel)) inv_304163_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_310143619_mem : ((310143619 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [877]
    (by decide +kernel)) inv_13202617_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_389721221_mem : ((389721221 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [241, 331, 3257] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_547978877_mem : ((547978877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 53, 277, 13729] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12240999461_mem : ((12240999461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [593, 1129, 48757] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2295187399_mem : ((2295187399 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_12240999461_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2296278067_mem : ((2296278067 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5]
    (by decide +kernel)) inv_171455429_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2543630437_mem : ((2543630437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1013]
    (by decide +kernel)) inv_93743537_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2951893033_mem : ((2951893033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [78853]
    (by decide +kernel)) inv_349397_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3773434493_mem : ((3773434493 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 281]
    (by decide +kernel)) inv_1790479_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4734653083_mem : ((4734653083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [149]
    (by decide +kernel)) inv_169473041_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8337344633_mem : ((8337344633 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 7, 1069]
    (by decide +kernel)) inv_339557_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18623311183_mem : ((18623311183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [313]
    (by decide +kernel)) inv_79332529_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_200326825169_mem : ((200326825169 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 19]
    (by decide +kernel)) inv_2295187399_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21463588411_mem : ((21463588411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_200326825169_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38587371649_mem : ((38587371649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 9209]
    (by decide +kernel)) inv_1176191_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43598146139_mem : ((43598146139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 54437]
    (by decide +kernel)) inv_747499_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_55347994369_mem : ((55347994369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_2951893033_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_158701507637_mem : ((158701507637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 97, 1291, 96557] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_187985779783_mem : ((187985779783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 251]
    (by decide +kernel)) inv_43894349_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_220723765789_mem : ((220723765789 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 7, 7, 17]
    (by decide +kernel)) inv_10094267_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_505861055593_mem : ((505861055593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_158701507637_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_601909438763_mem : ((601909438763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_55347994369_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_990136710833_mem : ((990136710833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 15443]
    (by decide +kernel)) inv_7433689_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5970160909861_mem : ((5970160909861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5059]
    (by decide +kernel)) inv_251756143_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1119405170599_mem : ((1119405170599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5970160909861_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1224535138933_mem : ((1224535138933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [773, 4621]
    (by decide +kernel)) inv_3199577_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2727649970053_mem : ((2727649970053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1367]
    (by decide +kernel)) inv_18623311183_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7619089124359_mem : ((7619089124359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 12781]
    (by decide +kernel)) inv_289030891_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11480016927497_mem : ((11480016927497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_1224535138933_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16988646636833_mem : ((16988646636833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 1759]
    (by decide +kernel)) inv_547978877_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_434084576558053_mem : ((434084576558053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 11] (by decide +kernel)) inv_557573_mem) inv_8578789_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1169623248863999_mem : ((1169623248863999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [191, 3449]
    (by decide +kernel)) inv_4734653083_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1173602988791743_mem : ((1173602988791743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 479, 11197]
    (by decide +kernel)) inv_155604259_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1206173975390999_mem : ((1206173975390999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_1169623248863999_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8166651403228861_mem : ((8166651403228861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [14951] (by decide +kernel)) inv_715193_mem) inv_16293307_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_115665208426464197_mem : ((115665208426464197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [229, 2477, 6203]
    (by decide +kernel)) inv_153407381_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_803180657456209601_mem : ((803180657456209601 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 107, 463, 6547]
    (by decide +kernel)) inv_3773434493_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2381125624344124909_mem : ((2381125624344124909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 71143]
    (by decide +kernel)) inv_7619089124359_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3049801918623646229_mem : ((3049801918623646229 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_94727929_mem) inv_21463588411_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_190188236739388050227_mem : ((190188236739388050227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [1049] (by decide +kernel)) inv_310143619_mem) inv_389721221_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_316916135295450032623_mem : ((316916135295450032623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [107] (by decide +kernel)) inv_1447807_mem) inv_2727649970053_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2995092739599077149217_mem : ((2995092739599077149217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 283]
    (by decide +kernel)) inv_115665208426464197_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39618442091551359975427_mem : ((39618442091551359975427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_263077_mem) inv_803180657456209601_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_122740421890728126353441_mem : ((122740421890728126353441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 59, 107]
    (by decide +kernel)) inv_3049801918623646229_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3651512258840854463617207_mem : ((3651512258840854463617207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 35839]
    (by decide +kernel)) inv_190188236739388050227_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_474693316225184063465575529_mem : ((474693316225184063465575529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89, 359]
    (by decide +kernel)) inv_39618442091551359975427_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4565733545228143219488086437_mem : ((4565733545228143219488086437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [37, 67, 79, 479, 839] (by decide +kernel)) inv_1401713_mem) inv_220723765789_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_856075039730276853654016207_mem : ((856075039730276853654016207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4565733545228143219488086437_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14899240355182563496781562753514469_mem :
    ((14899240355182563496781562753514469 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 43, 43853] (by decide +kernel)) inv_16988646636833_mem) inv_434084576558053_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_514023792253798440638963914996249181_mem :
    ((514023792253798440638963914996249181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_14899240355182563496781562753514469_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p59090582660473491462_mem :
    (((590905826604734914623648981775726 * 10 ^ 100 +
      44703631646328292896589485704306490231610767417957 * 10 ^ 50 +
      98561898298820868231620188470972520271188404841611 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4967,
    14221] (by decide +kernel)) inv_129502063_mem) inv_187985779783_mem) inv_505861055593_mem)
    inv_601909438763_mem) inv_1119405170599_mem) inv_1173602988791743_mem)
    inv_316916135295450032623_mem) inv_514023792253798440638963914996249181_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p33720440332531985619_mem :
    (((33720440332531985619797221 * 10 ^ 150 +
      30482671696004295459903004639387055975293129419660 * 10 ^ 100 +
      77280997434500096690705891465014337336608627864171 * 10 ^ 50 +
      77611839070733459989273319893080036524216489009873 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [5, 5, 37, 1447, 5417] (by decide +kernel))
    inv_43598146139_mem) inv_3651512258840854463617207_mem)
    inv_p59090582660473491462_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p65626379867912114710_mem :
    (((656263798679121147106987979 * 10 ^ 200 +
      1634970689014316770200046225818217945490415535177 * 10 ^ 150 +
      30003823846333533856998964925859772524114719374215 * 10 ^ 100 +
      76627766692607313697566826519137262657965402695353 * 10 ^ 50 +
      94149441279333195157952555361020349606421681722331 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 43,
    87433] (by decide +kernel)) inv_5634617_mem) inv_2543630437_mem) inv_8337344633_mem)
    inv_2381125624344124909_mem)
    inv_p33720440332531985619_mem
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p51929812476028006247_mem :
    (((51929812476028 * 10 ^ 300 +
      624751420800863053874233380240483179395746634269 * 10 ^ 250 +
      60385365374052113022146368801723068940387981718539 * 10 ^ 200 +
      92197177754226952368470243260255719558645415006145 * 10 ^ 150 +
      38131370343327048766991574546696184891692617361023 * 10 ^ 100 +
      68503889019066776879082380988571610143421711553034 * 10 ^ 50 +
      86497555403957955652563003657333315761592605832231 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17,
    1747, 78577] (by decide +kernel)) inv_2296278067_mem) inv_8166651403228861_mem)
    inv_474693316225184063465575529_mem) inv_856075039730276853654016207_mem)
    inv_p65626379867912114710_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p47033732105705947679_mem :
    (((470337321057059476790092983 * 10 ^ 350 +
      11373766135062423532911749407956167907391275681128 * 10 ^ 300 +
      85505117503510056302591929057564574075464729028165 * 10 ^ 250 +
      17448678557687841105135294004639442677826979831025 * 10 ^ 200 +
      15914193274908597358337013581707307955430572108643 * 10 ^ 150 +
      61806641290431008523921994529520861283876398875414 * 10 ^ 100 +
      1591657669622000344881050840577303520333953645062 * 10 ^ 50 +
      17754090096778250195010458508513135910162765019791 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 29,
    359, 461] (by decide +kernel)) inv_5918189_mem) inv_990136710833_mem)
    inv_1206173975390999_mem) inv_122740421890728126353441_mem)
    inv_p51929812476028006247_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1453_cofactor_mem : ((((2 ^ 1453 + 1) / 3 / 52447489 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97]
    (by decide +kernel)) inv_45577729_mem) inv_38587371649_mem) inv_11480016927497_mem)
    inv_2995092739599077149217_mem)
    inv_p47033732105705947679_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 124) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1453_mem : ((((2 ^ 1453 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1453 + 1) / 3 = 52447489 *
    ((2 ^ 1453 + 1) / 3 / 52447489)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_52447489_mem)
    inv_two_pow_1453_cofactor_mem

theorem wild_le_one_thousand_fourhundred_fiftythree (j : ℕ) (hj : j % 6 = 1)
    (hj7 : 7 ≤ j) (hjJ : j ≤ 1453) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 1447 ∨ j = 1453) with h | rfl
  · exact wild_le_one_thousand_fourhundred_fortyseven j hj hj7 h
  · exact inv_two_pow_1453_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^1464)`. -/
theorem mem_of_forall_lt_two_pow_1464 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 1464 ≠ 2 ^ 1464 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 1453) (by norm_num)
    wild_le_one_thousand_fourhundred_fiftythree hx ?_ ih
  intro hd
  rw [show 1453 + 11 = 1464 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^1464)`. -/
theorem exists_least_not_mem_two_pow_1464 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 1464 = 2 ^ 1464 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_1464 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^1464 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_1464 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 1464 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_1464 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 1464 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
