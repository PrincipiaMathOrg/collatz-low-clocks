import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow2058

/-! # The weak 3x + 1 conjecture below `2^2064`

Continues `WeakBelowTwoPow2058` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 2053` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 2053`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_two_thousand_fiftythree`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 2053`;
* `mem_of_forall_lt_two_pow_2064`: the induction step holds outside the class `-1 (mod 2^2064)`;
* `mem_of_lt_two_pow_2064`: every positive integer below `2^2064 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_2064`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^2064)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_1076003_mem : ((1076003 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [70981, 80929] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9024427_mem : ((9024427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 2647]
    (by decide +kernel)) inv_1076003_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_104491_mem : ((104491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_9024427_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107839_mem : ((107839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 31]
    (by decide +kernel)) inv_846689_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_112061_mem : ((112061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 947, 24419] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_717539_mem : ((717539 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5431, 35267] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8345423_mem : ((8345423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19, 43]
    (by decide +kernel)) inv_717539_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_118213_mem : ((118213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_8345423_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4614479_mem : ((4614479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [157, 401, 49157] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2822564093_mem : ((2822564093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59, 101, 137]
    (by decide +kernel)) inv_4614479_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1436447330051_mem : ((1436447330051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 68059]
    (by decide +kernel)) inv_2822564093_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10762592383_mem : ((10762592383 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1436447330051_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_209242823_mem : ((209242823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_10762592383_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15880967_mem : ((15880967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 29]
    (by decide +kernel)) inv_209242823_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_118751_mem : ((118751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_15880967_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_123757_mem : ((123757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 887, 6037] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18411925549_mem : ((18411925549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 53, 461, 5323, 23017] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_356891201_mem : ((356891201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_18411925549_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_267401_mem : ((267401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_356891201_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_125219_mem : ((125219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 5]
    (by decide +kernel)) inv_267401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_166409_mem : ((166409 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [22907, 38783] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_125303_mem : ((125303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 101]
    (by decide +kernel)) inv_166409_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18581777_mem : ((18581777 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [241, 10589, 38873] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_162927007_mem : ((162927007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31, 151]
    (by decide +kernel)) inv_18581777_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5587457_mem : ((5587457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_162927007_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2771401_mem : ((2771401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [331]
    (by decide +kernel)) inv_5587457_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8341063_mem : ((8341063 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 367]
    (by decide +kernel)) inv_2771401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_884311_mem : ((884311 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [283]
    (by decide +kernel)) inv_8341063_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_126551_mem : ((126551 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [191]
    (by decide +kernel)) inv_884311_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_143111_mem : ((143111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 11, 23, 4327] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_316868941_mem : ((316868941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 1747, 1979, 6451] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2362343_mem : ((2362343 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_316868941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_110650291_mem : ((110650291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [62827]
    (by decide +kernel)) inv_2362343_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_165479_mem : ((165479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_110650291_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_170197_mem : ((170197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 17, 19, 67, 137] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26163871_mem : ((26163871 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 15241]
    (by decide +kernel)) inv_164147_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196033_mem : ((196033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_26163871_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1792759_mem : ((1792759 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 59, 739, 1193] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_196111_mem : ((196111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73] (by decide +kernel))
    inv_1792759_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_199657_mem : ((199657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [9719, 13709] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5332111_mem : ((5332111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 13, 101, 211, 3677] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44816899_mem : ((44816899 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 79]
    (by decide +kernel)) inv_5332111_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_207875791_mem : ((207875791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6203]
    (by decide +kernel)) inv_44816899_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_136048579_mem : ((136048579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1747]
    (by decide +kernel)) inv_207875791_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_203869_mem : ((203869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_136048579_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16269821_mem : ((16269821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17959]
    (by decide +kernel)) inv_242551_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_206203_mem : ((206203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_16269821_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_225161_mem : ((225161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [181, 379, 8779] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9311453_mem : ((9311453 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [71, 13241, 13259] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_238949_mem : ((238949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [137]
    (by decide +kernel)) inv_9311453_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56665937_mem : ((56665937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 53, 89, 487, 2647] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4015456769_mem : ((4015456769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 967]
    (by decide +kernel)) inv_56665937_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14997971_mem : ((14997971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_4015456769_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7490270917_mem : ((7490270917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [659, 2029]
    (by decide +kernel)) inv_14997971_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2792099_mem : ((2792099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_7490270917_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_245627_mem : ((245627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59] (by decide +kernel))
    inv_2792099_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_281419_mem : ((281419 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 547, 80783] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_293413_mem : ((293413 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 271, 28901] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2128297891_mem : ((2128297891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 7, 11, 17, 311]
    (by decide +kernel)) inv_143111_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30297947_mem : ((30297947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_2128297891_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_316861_mem : ((316861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_30297947_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_334897_mem : ((334897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 11, 19, 42901] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1972813_mem : ((1972813 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 12821, 63317] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1649915706718457_mem : ((1649915706718457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [113, 53507, 92767]
    (by decide +kernel)) inv_1972813_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2460112882781_mem : ((2460112882781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1649915706718457_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1834080181_mem : ((1834080181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2460112882781_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_341839_mem : ((341839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1834080181_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_769751_mem : ((769751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 1019, 49279] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_349381_mem : ((349381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [607]
    (by decide +kernel)) inv_769751_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_490800977_mem : ((490800977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 23, 79, 349, 39929] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_367733_mem : ((367733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_490800977_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_49126811_mem : ((49126811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 23, 31, 47, 59, 83, 229] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_368083_mem : ((368083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_49126811_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_437467_mem : ((437467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 2719, 5651] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2644364389_mem : ((2644364389 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 149, 173, 691, 39827] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_495323_mem : ((495323 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2644364389_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15212933_mem : ((15212933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 6143, 89599] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_506213_mem : ((506213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_15212933_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2288681_mem : ((2288681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 157, 251, 3541] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1125624959_mem : ((1125624959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 25373]
    (by decide +kernel)) inv_2288681_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59813275021_mem : ((59813275021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [179, 397]
    (by decide +kernel)) inv_1125624959_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_74796470537_mem : ((74796470537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1669]
    (by decide +kernel)) inv_59813275021_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2955427141_mem : ((2955427141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_74796470537_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_553589_mem : ((553589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2955427141_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_590987_mem : ((590987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3301]
    (by decide +kernel)) inv_238949_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_652577_mem : ((652577 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 37, 61, 8431] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_762761_mem : ((762761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 41, 577, 1871] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_775343_mem : ((775343 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 4003, 47237] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6366317047_mem : ((6366317047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 7, 11, 571]
    (by decide +kernel)) inv_775343_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10999545787_mem : ((10999545787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1153]
    (by decide +kernel)) inv_6366317047_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63743629_mem : ((63743629 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_10999545787_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_509489647_mem : ((509489647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 151]
    (by decide +kernel)) inv_63743629_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_763471_mem : ((763471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_509489647_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_775639_mem : ((775639 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 149]
    (by decide +kernel)) inv_112061_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_29724004523_mem : ((29724004523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 17, 31, 31, 331, 983, 2143]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14687548189_mem : ((14687548189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1319]
    (by decide +kernel)) inv_29724004523_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4147489959449_mem : ((4147489959449 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 75377]
    (by decide +kernel)) inv_14687548189_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3101313529_mem : ((3101313529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4147489959449_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1533508597_mem : ((1533508597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 379]
    (by decide +kernel)) inv_3101313529_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_134039474351_mem : ((134039474351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 31, 61]
    (by decide +kernel)) inv_1533508597_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31663178369489_mem : ((31663178369489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 33353]
    (by decide +kernel)) inv_134039474351_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23723660117_mem : ((23723660117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_31663178369489_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_75543623_mem : ((75543623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_23723660117_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26353739_mem : ((26353739 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [467]
    (by decide +kernel)) inv_75543623_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45405187_mem : ((45405187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2311]
    (by decide +kernel)) inv_26353739_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_780119_mem : ((780119 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_45405187_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8047519_mem : ((8047519 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [98323]
    (by decide +kernel)) inv_218479_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_534788929_mem : ((534788929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [181, 491]
    (by decide +kernel)) inv_8047519_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_797399_mem : ((797399 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_534788929_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_815389_mem : ((815389 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 79, 239, 6781] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17676431_mem : ((17676431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 18587, 33569] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_882943_mem : ((882943 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_17676431_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_916451_mem : ((916451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 14087, 69463] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_904782503_mem : ((904782503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 79, 977]
    (by decide +kernel)) inv_506213_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_227032730341_mem : ((227032730341 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [131, 5113]
    (by decide +kernel)) inv_904782503_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42441313_mem : ((42441313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_227032730341_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_917593_mem : ((917593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_42441313_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_921494533_mem : ((921494533 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [233, 1399, 1847, 2053] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7943395313281_mem : ((7943395313281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [241, 47977]
    (by decide +kernel)) inv_921494533_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_182697597721193_mem : ((182697597721193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107, 1151]
    (by decide +kernel)) inv_7943395313281_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_681029812579_mem : ((681029812579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_182697597721193_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_171484457653_mem : ((171484457653 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 193]
    (by decide +kernel)) inv_681029812579_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1670439306929_mem : ((1670439306929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 139]
    (by decide +kernel)) inv_171484457653_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34424650202609_mem : ((34424650202609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5501]
    (by decide +kernel)) inv_1670439306929_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25792694957_mem : ((25792694957 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_34424650202609_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_888959017_mem : ((888959017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_25792694957_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47808300301_mem : ((47808300301 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89, 1613]
    (by decide +kernel)) inv_888959017_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35642371_mem : ((35642371 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_47808300301_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1052747_mem : ((1052747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_35642371_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31624429_mem : ((31624429 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 1613]
    (by decide +kernel)) inv_771937_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2858483_mem : ((2858483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11]
    (by decide +kernel)) inv_31624429_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22676041_mem : ((22676041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 317]
    (by decide +kernel)) inv_2858483_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4493383_mem : ((4493383 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 53]
    (by decide +kernel)) inv_22676041_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1147193_mem : ((1147193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 47]
    (by decide +kernel)) inv_4493383_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1154359_mem : ((1154359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1009]
    (by decide +kernel)) inv_763471_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1215239_mem : ((1215239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 14593, 22229] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1947941_mem : ((1947941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 953, 29167] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1871713_mem : ((1871713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 257]
    (by decide +kernel)) inv_1947941_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2099717_mem : ((2099717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 113]
    (by decide +kernel)) inv_1871713_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1253099_mem : ((1253099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1601]
    (by decide +kernel)) inv_2099717_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1389851_mem : ((1389851 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [43, 103, 367, 2287] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1416071_mem : ((1416071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 89, 157, 631] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1630411_mem : ((1630411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 181]
    (by decide +kernel)) inv_775639_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1703563_mem : ((1703563 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23197]
    (by decide +kernel)) inv_196033_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1764667_mem : ((1764667 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [163, 911, 31817] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84234006803_mem : ((84234006803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [10657, 61547]
    (by decide +kernel)) inv_171403_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22874745140179_mem : ((22874745140179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 263, 277]
    (by decide +kernel)) inv_84234006803_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_142171866715213_mem : ((142171866715213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 2017]
    (by decide +kernel)) inv_22874745140179_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_70356602666721037_mem : ((70356602666721037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 7, 2161]
    (by decide +kernel)) inv_142171866715213_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26357368631389_mem : ((26357368631389 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_70356602666721037_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11912888717281_mem : ((11912888717281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 97]
    (by decide +kernel)) inv_26357368631389_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_683866126663_mem : ((683866126663 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11]
    (by decide +kernel)) inv_11912888717281_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2433839237_mem : ((2433839237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_683866126663_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1818107_mem : ((1818107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2433839237_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26088977_mem : ((26088977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7699]
    (by decide +kernel)) inv_1818107_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1896077_mem : ((1896077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_26088977_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1362746051_mem : ((1362746051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [383, 28447]
    (by decide +kernel)) inv_334541_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2042077_mem : ((2042077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1362746051_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2244503_mem : ((2244503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 13, 1223, 34429] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2252917_mem : ((2252917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [27631]
    (by decide +kernel)) inv_437467_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2340659_mem : ((2340659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1249]
    (by decide +kernel)) inv_1253099_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2455771_mem : ((2455771 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 3229]
    (by decide +kernel)) inv_369851_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2464799_mem : ((2464799 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1619]
    (by decide +kernel)) inv_1630411_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48222127_mem : ((48222127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 15173]
    (by decide +kernel)) inv_293413_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2565263_mem : ((2565263 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71] (by decide +kernel))
    inv_48222127_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2603301243209_mem : ((2603301243209 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 47, 439, 39619]
    (by decide +kernel)) inv_1703563_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1950525407_mem : ((1950525407 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2603301243209_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2917037_mem : ((2917037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1950525407_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3007369_mem : ((3007369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [21569]
    (by decide +kernel)) inv_373301_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8463579212117_mem : ((8463579212117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 43, 727, 60427]
    (by decide +kernel)) inv_206203_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_291701781037_mem : ((291701781037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_8463579212117_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_109278889_mem : ((109278889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_291701781037_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3111337_mem : ((3111337 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_109278889_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3394579_mem : ((3394579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19163]
    (by decide +kernel)) inv_118213_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4033961_mem : ((4033961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 9749, 85133] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_82620787_mem : ((82620787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 401, 463, 95219] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4147547_mem : ((4147547 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_82620787_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4531081_mem : ((4531081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 79, 193, 32443] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4799623_mem : ((4799623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [18131]
    (by decide +kernel)) inv_1416071_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4815689_mem : ((4815689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 5393, 54443] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7019442797_mem : ((7019442797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 6761, 9463, 45191] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5233183_mem : ((5233183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_7019442797_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_53609443_mem : ((53609443 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 281, 523, 2269] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_29174563237_mem : ((29174563237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 263, 277]
    (by decide +kernel)) inv_53609443_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5453869_mem : ((5453869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_29174563237_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6432421_mem : ((6432421 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12401]
    (by decide +kernel)) inv_346147_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_655447253_mem : ((655447253 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 443, 19441, 58217] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_301499221_mem : ((301499221 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [617]
    (by decide +kernel)) inv_655447253_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6551057_mem : ((6551057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_301499221_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_55150646401_mem : ((55150646401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 17, 829, 2243]
    (by decide +kernel)) inv_170197_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41239267_mem : ((41239267 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_55150646401_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56704589497_mem : ((56704589497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_917593_mem) inv_41239267_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_645974843_mem : ((645974843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_56704589497_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6755713_mem : ((6755713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_645974843_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6822131_mem : ((6822131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7937]
    (by decide +kernel)) inv_1147193_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11601124609_mem : ((11601124609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 63853]
    (by decide +kernel)) inv_2565263_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8674819_mem : ((8674819 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_11601124609_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66020309_mem : ((66020309 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 67, 181]
    (by decide +kernel)) inv_316861_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21887135201_mem : ((21887135201 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 233, 347]
    (by decide +kernel)) inv_66020309_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_229127537_mem : ((229127537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_21887135201_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_57577931077_mem : ((57577931077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 193, 199]
    (by decide +kernel)) inv_229127537_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10785077_mem : ((10785077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_57577931077_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14745553489_mem : ((14745553489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 709, 1973]
    (by decide +kernel)) inv_762761_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11048117_mem : ((11048117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_14745553489_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_315593207_mem : ((315593207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61927]
    (by decide +kernel)) inv_6822131_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11113547_mem : ((11113547 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_315593207_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12190999_mem : ((12190999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 337]
    (by decide +kernel)) inv_1052747_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_129288697_mem : ((129288697 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 37, 887]
    (by decide +kernel)) inv_107839_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27365677_mem : ((27365677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 113]
    (by decide +kernel)) inv_129288697_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23087227_mem : ((23087227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [563]
    (by decide +kernel)) inv_27365677_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2684614489_mem : ((2684614489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 5987]
    (by decide +kernel)) inv_23087227_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13009439_mem : ((13009439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_2684614489_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16580251_mem : ((16580251 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 661]
    (by decide +kernel)) inv_780119_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4391583295189_mem : ((4391583295189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 743, 64433]
    (by decide +kernel)) inv_797399_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41304737805165889_mem : ((41304737805165889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73, 239, 1439]
    (by decide +kernel)) inv_4391583295189_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_893019927696181_mem : ((893019927696181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_41304737805165889_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_333548279767_mem : ((333548279767 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_893019927696181_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_217645235839_mem : ((217645235839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1747]
    (by decide +kernel)) inv_333548279767_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_133391960227_mem : ((133391960227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [409]
    (by decide +kernel)) inv_217645235839_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_188644349347_mem : ((188644349347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 151]
    (by decide +kernel)) inv_133391960227_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17243714251_mem : ((17243714251 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_188644349347_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1382425643_mem : ((1382425643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107]
    (by decide +kernel)) inv_17243714251_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12143900161_mem : ((12143900161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 811]
    (by decide +kernel)) inv_1382425643_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18107207_mem : ((18107207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_12143900161_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19151357_mem : ((19151357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [12517]
    (by decide +kernel)) inv_2042077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23148751_mem : ((23148751 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 3229]
    (by decide +kernel)) inv_281419_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24780709_mem : ((24780709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [151, 283]
    (by decide +kernel)) inv_3111337_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25255337_mem : ((25255337 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2591]
    (by decide +kernel)) inv_13009439_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_95689193_mem : ((95689193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [9767]
    (by decide +kernel)) inv_6551057_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31976059_mem : ((31976059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [223]
    (by decide +kernel)) inv_95689193_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_49510211_mem : ((49510211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 41, 1597]
    (by decide +kernel)) inv_368083_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_87246953_mem : ((87246953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 337]
    (by decide +kernel)) inv_49510211_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36247579_mem : ((36247579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1109]
    (by decide +kernel)) inv_87246953_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37632113_mem : ((37632113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 13, 1493]
    (by decide +kernel)) inv_199657_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38006179_mem : ((38006179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 401]
    (by decide +kernel)) inv_18107207_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41453983_mem : ((41453983 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 83, 239, 1009, 1109] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_45927359_mem : ((45927359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [22193]
    (by decide +kernel)) inv_11048117_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47314633_mem : ((47314633 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 2803]
    (by decide +kernel)) inv_2252917_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58624387_mem : ((58624387 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1657]
    (by decide +kernel)) inv_47314633_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_62531213_mem : ((62531213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [53, 67, 821, 28627] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_69913793_mem : ((69913793 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 59, 137, 139, 12841] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_776924879_mem : ((776924879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1423]
    (by decide +kernel)) inv_145739387_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9936959927561_mem : ((9936959927561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 163, 7237]
    (by decide +kernel)) inv_776924879_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7445274671_mem : ((7445274671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9936959927561_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9080766908657_mem : ((9080766908657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 71, 281]
    (by decide +kernel)) inv_7445274671_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8462444311_mem : ((8462444311 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_9080766908657_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_88325711_mem : ((88325711 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_8462444311_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_102783607_mem : ((102783607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 137, 211, 233, 8147] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_105994481_mem : ((105994481 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 11, 797]
    (by decide +kernel)) inv_165479_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38338184497199_mem : ((38338184497199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 83, 1993, 53593]
    (by decide +kernel)) inv_1154359_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_57335270933_mem : ((57335270933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_38338184497199_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_427449833_mem : ((427449833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_57335270933_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_353410933_mem : ((353410933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1109]
    (by decide +kernel)) inv_427449833_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_807056504921_mem : ((807056504921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [617, 9929]
    (by decide +kernel)) inv_353410933_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_604687691_mem : ((604687691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_807056504921_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_111350293_mem : ((111350293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 19]
    (by decide +kernel)) inv_604687691_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_309700099_mem : ((309700099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [75941]
    (by decide +kernel)) inv_5453869_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_147601093_mem : ((147601093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 29]
    (by decide +kernel)) inv_309700099_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_607030277387_mem : ((607030277387 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [199, 401, 2273]
    (by decide +kernel)) inv_2244503_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_146159333987_mem : ((146159333987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 23]
    (by decide +kernel)) inv_607030277387_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_219019981_mem : ((219019981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_146159333987_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1077956311_mem : ((1077956311 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [1289, 11579, 48197] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1013330084113_mem : ((1013330084113 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 23, 1091]
    (by decide +kernel)) inv_1077956311_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18980958119_mem : ((18980958119 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_1013330084113_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_269401049_mem : ((269401049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_18980958119_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39330001499_mem : ((39330001499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 47, 67]
    (by decide +kernel)) inv_269401049_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_338206643_mem : ((338206643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_39330001499_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63145970621_mem : ((63145970621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_125219_mem) inv_338206643_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_236560829_mem : ((236560829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_63145970621_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_602527338135901_mem : ((602527338135901 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 33829, 43003]
    (by decide +kernel)) inv_4531081_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10091284779738829_mem : ((10091284779738829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 4493]
    (by decide +kernel)) inv_602527338135901_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3780451341061_mem : ((3780451341061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_10091284779738829_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_706714483_mem : ((706714483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3780451341061_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_242513911_mem : ((242513911 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [229]
    (by decide +kernel)) inv_706714483_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_243821353_mem : ((243821353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 17, 29]
    (by decide +kernel)) inv_6755713_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_696482959_mem : ((696482959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 73, 3329, 51691] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_286544813_mem : ((286544813 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2203]
    (by decide +kernel)) inv_696482959_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_366923509_mem : ((366923509 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 3361]
    (by decide +kernel)) inv_1896077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_379745369_mem : ((379745369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 23, 37]
    (by decide +kernel)) inv_12190999_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_542975299_mem : ((542975299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 647]
    (by decide +kernel)) inv_6432421_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15885326089_mem : ((15885326089 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [251, 349]
    (by decide +kernel)) inv_242513911_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2017309837_mem : ((2017309837 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_15885326089_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_795033697_mem : ((795033697 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [263]
    (by decide +kernel)) inv_2017309837_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_860165963_mem : ((860165963 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29, 33503]
    (by decide +kernel)) inv_118751_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_575565612967_mem : ((575565612967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139, 11681]
    (by decide +kernel)) inv_236560829_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35686214549_mem : ((35686214549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83] (by decide +kernel))
    inv_575565612967_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1189837573_mem : ((1189837573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_35686214549_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1367774437_mem : ((1367774437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 21107]
    (by decide +kernel)) inv_8674819_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_714949405253_mem : ((714949405253 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 601, 1433]
    (by decide +kernel)) inv_111350293_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1355566458946433_mem : ((1355566458946433 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 263, 967]
    (by decide +kernel)) inv_714949405253_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1269573981281_mem : ((1269573981281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1355566458946433_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_822813307049_mem : ((822813307049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 173]
    (by decide +kernel)) inv_1269573981281_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1541233717_mem : ((1541233717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_822813307049_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1699857167_mem : ((1699857167 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [229, 14249]
    (by decide +kernel)) inv_349381_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8297283101_mem : ((8297283101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 89923]
    (by decide +kernel)) inv_38006179_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3548452123_mem : ((3548452123 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 229]
    (by decide +kernel)) inv_8297283101_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1571245560551_mem : ((1571245560551 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_590987_mem) inv_3548452123_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2354513827_mem : ((2354513827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1571245560551_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3056640481_mem : ((3056640481 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 41, 199, 3307, 4447] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4400759047_mem : ((4400759047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 199, 647, 1279, 28591] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5409214427_mem : ((5409214427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67, 97, 103]
    (by decide +kernel)) inv_10785077_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27569383580477_mem : ((27569383580477 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2707, 5669, 21821]
    (by decide +kernel)) inv_109883_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20553715393_mem : ((20553715393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_27569383580477_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_76029240431_mem : ((76029240431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4937]
    (by decide +kernel)) inv_20553715393_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5411671709_mem : ((5411671709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19]
    (by decide +kernel)) inv_76029240431_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5605825033_mem : ((5605825033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 32321]
    (by decide +kernel)) inv_23148751_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10327457419_mem : ((10327457419 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 4481]
    (by decide +kernel)) inv_88325711_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_99656082511_mem : ((99656082511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 47353]
    (by decide +kernel)) inv_105994481_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13290796219_mem : ((13290796219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_99656082511_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13333841669_mem : ((13333841669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 31, 68567]
    (by decide +kernel)) inv_334897_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17973093489017_mem : ((17973093489017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [131, 149, 17207]
    (by decide +kernel)) inv_286544813_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13466353763_mem : ((13466353763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_17973093489017_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14408465749_mem : ((14408465749 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 659, 31039, 85639] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17425494467_mem : ((17425494467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 211, 13759]
    (by decide +kernel)) inv_553589_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2406551457413_mem : ((2406551457413 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [13] (by decide +kernel)) inv_652577_mem) inv_379745369_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2542308709111_mem : ((2542308709111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 109]
    (by decide +kernel)) inv_2406551457413_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12908933306159557_mem : ((12908933306159557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37, 18371]
    (by decide +kernel)) inv_2542308709111_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2418006987917_mem : ((2418006987917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_12908933306159557_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18026891063_mem : ((18026891063 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2418006987917_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18099443357_mem : ((18099443357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1823]
    (by decide +kernel)) inv_13290796219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20097258967_mem : ((20097258967 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [49499]
    (by decide +kernel)) inv_542975299_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22122718194859_mem : ((22122718194859 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 241, 1549]
    (by decide +kernel)) inv_1367774437_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1817852839717_mem : ((1817852839717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11]
    (by decide +kernel)) inv_22122718194859_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33029169353_mem : ((33029169353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_1817852839717_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36588971591_mem : ((36588971591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1811]
    (by decide +kernel)) inv_5409214427_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_454211262551_mem : ((454211262551 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_225161_mem) inv_5411671709_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43815959081_mem : ((43815959081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 103]
    (by decide +kernel)) inv_454211262551_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_190322844671_mem : ((190322844671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7753]
    (by decide +kernel)) inv_43815959081_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37249441213_mem : ((37249441213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [131]
    (by decide +kernel)) inv_190322844671_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38286213347_mem : ((38286213347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [181, 1289]
    (by decide +kernel)) inv_219019981_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1246590989667757_mem : ((1246590989667757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 1429, 1747, 41539]
    (by decide +kernel)) inv_3394579_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4670046165089_mem : ((4670046165089 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1246590989667757_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_65629003637123_mem : ((65629003637123 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 13, 29]
    (by decide +kernel)) inv_4670046165089_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_64487346019181_mem : ((64487346019181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [659]
    (by decide +kernel)) inv_65629003637123_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48077047231_mem : ((48077047231 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_64487346019181_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_599955416603_mem : ((599955416603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [87539]
    (by decide +kernel)) inv_36588971591_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59111491471_mem : ((59111491471 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [263]
    (by decide +kernel)) inv_599955416603_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_193762640017_mem : ((193762640017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3203, 91781]
    (by decide +kernel)) inv_1764667_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_289726279897_mem : ((289726279897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 13, 43, 109, 353]
    (by decide +kernel)) inv_1389851_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_291974054657_mem : ((291974054657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 23, 241]
    (by decide +kernel)) inv_3056640481_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24723051761487032466179_mem : ((24723051761487032466179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [13, 23, 23, 13441] (by decide +kernel)) inv_4815689_mem) inv_37249441213_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37047530112118430269_mem : ((37047530112118430269 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_24723051761487032466179_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13851269982098117_mem : ((13851269982098117 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_37047530112118430269_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17149767966096757_mem : ((17149767966096757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 661]
    (by decide +kernel)) inv_13851269982098117_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_319640307519199_mem : ((319640307519199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_17149767966096757_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_478981479799_mem : ((478981479799 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_319640307519199_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_321666596369_mem : ((321666596369 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 31]
    (by decide +kernel)) inv_478981479799_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_322583210189_mem : ((322583210189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 73, 197]
    (by decide +kernel)) inv_366923509_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_439972819423_mem : ((439972819423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 97, 157]
    (by decide +kernel)) inv_795033697_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_688829001869_mem : ((688829001869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 17, 52183]
    (by decide +kernel)) inv_41453983_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_924296371897_mem : ((924296371897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [199, 233, 367]
    (by decide +kernel)) inv_36247579_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1021581523939_mem : ((1021581523939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4007, 19507]
    (by decide +kernel)) inv_69913793_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1129070282321_mem : ((1129070282321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 113]
    (by decide +kernel)) inv_924296371897_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26352477953571997_mem : ((26352477953571997 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 73, 557, 1873, 2099]
    (by decide +kernel)) inv_2340659_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15389794577572081_mem : ((15389794577572081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 71]
    (by decide +kernel)) inv_26352477953571997_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11530815118061_mem : ((11530815118061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15389794577572081_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31855927198299871_mem : ((31855927198299871 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19, 5107]
    (by decide +kernel)) inv_11530815118061_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47736154642807_mem : ((47736154642807 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_31855927198299871_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1192217579921_mem : ((1192217579921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_47736154642807_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1215429379159_mem : ((1215429379159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 67, 16529]
    (by decide +kernel)) inv_25255337_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3968702404590673_mem : ((3968702404590673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 23] (by decide +kernel)) inv_5233183_mem) inv_4400759047_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2400807760703281_mem : ((2400807760703281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [809]
    (by decide +kernel)) inv_3968702404590673_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_169087859270311_mem : ((169087859270311 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_2400807760703281_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1764833521211_mem : ((1764833521211 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_169087859270311_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2352358307483_mem : ((2352358307483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 6563]
    (by decide +kernel)) inv_48077047231_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3251030560919_mem : ((3251030560919 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 8329, 12413]
    (by decide +kernel)) inv_31976059_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3394640903099_mem : ((3394640903099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 887]
    (by decide +kernel)) inv_1021581523939_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_319380583824893_mem : ((319380583824893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11, 37, 2053, 36313]
    (by decide +kernel)) inv_4033961_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56168917219029281_mem : ((56168917219029281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 43, 211]
    (by decide +kernel)) inv_319380583824893_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42084603310961_mem : ((42084603310961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_56168917219029281_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3843462156257_mem : ((3843462156257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 7]
    (by decide +kernel)) inv_42084603310961_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8548881233797_mem : ((8548881233797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29443]
    (by decide +kernel)) inv_193762640017_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5145949197313_mem : ((5145949197313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 23]
    (by decide +kernel)) inv_8548881233797_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9625521153097_mem : ((9625521153097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 877]
    (by decide +kernel)) inv_1129070282321_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10654845384811_mem : ((10654845384811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [709, 6029]
    (by decide +kernel)) inv_13333841669_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30795452405827_mem : ((30795452405827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_367733_mem) inv_1192217579921_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46142150572121_mem : ((46142150572121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [367, 2087]
    (by decide +kernel)) inv_322583210189_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_57403637898253_mem : ((57403637898253 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23, 23, 491]
    (by decide +kernel)) inv_59111491471_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_65921208951107_mem : ((65921208951107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17923, 65353]
    (by decide +kernel)) inv_37632113_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_222464944225067_mem : ((222464944225067 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_123757_mem) inv_9625521153097_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_97967360865347_mem : ((97967360865347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2351]
    (by decide +kernel)) inv_222464944225067_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_72021565587075569_mem : ((72021565587075569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 67, 661]
    (by decide +kernel)) inv_57403637898253_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107388020259059_mem : ((107388020259059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_72021565587075569_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_149808226273261_mem : ((149808226273261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3659, 4513, 4937]
    (by decide +kernel)) inv_2464799_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_186168007641821_mem : ((186168007641821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [263, 269]
    (by decide +kernel)) inv_1764833521211_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_212532949737629_mem : ((212532949737629 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 379, 9769]
    (by decide +kernel)) inv_18026891063_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_495843172068659_mem : ((495843172068659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 457, 14411]
    (by decide +kernel)) inv_20097258967_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4788074092973654149_mem : ((4788074092973654149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 11, 29] (by decide +kernel)) inv_4147547_mem) inv_439972819423_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_896867025407153_mem : ((896867025407153 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4788074092973654149_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_991544276417689_mem : ((991544276417689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 823, 16481]
    (by decide +kernel)) inv_1189837573_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1736504098665257_mem : ((1736504098665257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_126551_mem) inv_97967360865347_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6900273493453643_mem : ((6900273493453643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 41]
    (by decide +kernel)) inv_1736504098665257_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7564590027669195187_mem : ((7564590027669195187 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 47] (by decide +kernel)) inv_404291_mem) inv_212532949737629_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11335549492011781_mem : ((11335549492011781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_7564590027669195187_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14126359415001373_mem : ((14126359415001373 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_245627_mem) inv_30795452405827_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17574338033840531_mem : ((17574338033840531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 37, 17041]
    (by decide +kernel)) inv_3251030560919_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_301026077373935143_mem : ((301026077373935143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 467, 1033, 54037]
    (by decide +kernel)) inv_1541233717_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23231033443692797_mem : ((23231033443692797 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [103]
    (by decide +kernel)) inv_301026077373935143_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34637679734976523_mem : ((34637679734976523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 199]
    (by decide +kernel)) inv_23231033443692797_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2884120978852989847_mem : ((2884120978852989847 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11] (by decide +kernel)) inv_203869_mem) inv_6900273493453643_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56072142659654339_mem : ((56072142659654339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_2884120978852989847_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4733446853220218388929_mem : ((4733446853220218388929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [31, 61] (by decide +kernel)) inv_62531213_mem) inv_107388020259059_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_117204080767129458786331_mem : ((117204080767129458786331 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [66293]
    (by decide +kernel)) inv_4733446853220218388929_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_175280280309764893499_mem : ((175280280309764893499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_117204080767129458786331_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_262134018409419083_mem : ((262134018409419083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_175280280309764893499_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_330131041722949897_mem : ((330131041722949897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3929]
    (by decide +kernel)) inv_56072142659654339_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_370532456130162103_mem : ((370532456130162103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 269, 2957, 27883]
    (by decide +kernel)) inv_860165963_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_993566780853487153_mem : ((993566780853487153 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [229, 659]
    (by decide +kernel)) inv_17574338033840531_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_82580111633391780887_mem : ((82580111633391780887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73, 151, 10133]
    (by decide +kernel)) inv_495843172068659_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1277488058941013509_mem : ((1277488058941013509 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83] (by decide +kernel))
    inv_82580111633391780887_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2296069670330100787_mem : ((2296069670330100787 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 1373]
    (by decide +kernel)) inv_14126359415001373_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1819681089254493587_mem : ((1819681089254493587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4231]
    (by decide +kernel)) inv_2296069670330100787_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2857812902471132509_mem : ((2857812902471132509 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 2011]
    (by decide +kernel)) inv_262134018409419083_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3252971782274159161_mem : ((3252971782274159161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 21799] (by decide +kernel)) inv_11113547_mem) inv_14408465749_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_437524458590480946833_mem : ((437524458590480946833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [419, 1381] (by decide +kernel)) inv_196111_mem) inv_5145949197313_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4334894623372786051_mem : ((4334894623372786051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_437524458590480946833_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28886377416776848057_mem : ((28886377416776848057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 139, 91867]
    (by decide +kernel)) inv_186168007641821_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_432204199063416269197_mem : ((432204199063416269197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 149, 1621, 81223]
    (by decide +kernel)) inv_2352358307483_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_845921934897498377491_mem : ((845921934897498377491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 587, 1229]
    (by decide +kernel)) inv_330131041722949897_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_725373872623413744107437_mem : ((725373872623413744107437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [103, 337] (by decide +kernel)) inv_33029169353_mem) inv_3394640903099_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1083725905313865155539_mem : ((1083725905313865155539 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_725373872623413744107437_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1220255962553891677691_mem : ((1220255962553891677691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [47, 67] (by decide +kernel)) inv_104491_mem)
    inv_882943_mem) inv_5605825033_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2001943573361519822189_mem : ((2001943573361519822189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 13, 13477] (by decide +kernel)) inv_4799623_mem) inv_289726279897_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_162118791311055711207247_mem : ((162118791311055711207247 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [99829]
    (by decide +kernel)) inv_1083725905313865155539_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3586550345519138470980313_mem : ((3586550345519138470980313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 11369, 78367]
    (by decide +kernel)) inv_370532456130162103_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_260141114293636414520257_mem : ((260141114293636414520257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_3586550345519138470980313_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_99322640276562039353518849_mem : ((99322640276562039353518849 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 17, 241]
    (by decide +kernel)) inv_260141114293636414520257_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1860439066119418819059419_mem : ((1860439066119418819059419 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_99322640276562039353518849_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41717285514897361792032149_mem : ((41717285514897361792032149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 2399]
    (by decide +kernel)) inv_1860439066119418819059419_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_105505900534355038928581579688791_mem :
    ((105505900534355038928581579688791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 17, 467] (by decide +kernel)) inv_341839_mem) inv_41717285514897361792032149_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_157785494318576827909144934729_mem :
    ((157785494318576827909144934729 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_105505900534355038928581579688791_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_295552249597733818511135617_mem : ((295552249597733818511135617 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_157785494318576827909144934729_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10166054447778481294749929_mem : ((10166054447778481294749929 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_295552249597733818511135617_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1697087479162422195204079_mem : ((1697087479162422195204079 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 47]
    (by decide +kernel)) inv_10166054447778481294749929_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_509885378307000107853313_mem : ((509885378307000107853313 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 31]
    (by decide +kernel)) inv_1697087479162422195204079_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1929849837208728395755631_mem : ((1929849837208728395755631 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 98221]
    (by decide +kernel)) inv_845921934897498377491_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3629399771314937864669291_mem : ((3629399771314937864669291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 3037, 9719]
    (by decide +kernel)) inv_993566780853487153_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1626054162735413854432181861320340417_mem :
    ((1626054162735413854432181861320340417 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel)) inv_17425494467_mem)
    inv_38286213347_mem) inv_3252971782274159161_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20250953266474562254024770403746277531_mem :
    ((20250953266474562254024770403746277531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [8311]
    (by decide +kernel)) inv_1626054162735413854432181861320340417_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37645210566496190195409738666184635577621971443551419541857974432237003660789_mem :
    ((37645210566496190195409738666184635577621971443551419541857974432237003660789 : ℕ) : ℚ)⁻¹ ∈
      S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [9377] (by decide +kernel))
    inv_1215239_mem) inv_688829001869_mem) inv_2001943573361519822189_mem)
    inv_20250953266474562254024770403746277531_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p55393913196305310096_mem :
    (((553939131963053100964411308368886102900747093531 * 10 ^ 100 +
      98698479911254767369577395269814293972271378502206 * 10 ^ 50 +
      39004748675641870511733768664943684213290524059239 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7,
    11, 229] (by decide +kernel)) inv_125303_mem) inv_2917037_mem) inv_3007369_mem)
    inv_24780709_mem) inv_45927359_mem) inv_10654845384811_mem) inv_1929849837208728395755631_mem)
    inv_37645210566496190195409738666184635577621971443551419541857974432237003660789_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1016) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p15192470866850990464_mem :
    (((151924708 * 10 ^ 200 +
      66850990464899275591020755439734229861509839421327 * 10 ^ 150 +
      53932453634976772439858931789321069837478392667377 * 10 ^ 100 +
      74218853360344707854566954620731689961167876470135 * 10 ^ 50 +
      59853714811422486957230133814243482883800091619641 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5]
    (by decide +kernel)) inv_19151357_mem) inv_34637679734976523_mem) inv_1819681089254493587_mem)
    inv_1220255962553891677691_mem)
    inv_p55393913196305310096_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1007) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p57143009799261576573_mem :
    (((571430097992615765 * 10 ^ 250 +
      73402419856787882207871474117805071396854460998847 * 10 ^ 200 +
      51300991571383832472049986447942931560571753086253 * 10 ^ 150 +
      17006482368367122129134286805512605622685345891148 * 10 ^ 100 +
      68018547761915005391218952632152231109954516114388 * 10 ^ 50 +
      76752573428523161179418187395851797030665398305579 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [401]
    (by decide +kernel)) inv_291974054657_mem) inv_149808226273261_mem) inv_11335549492011781_mem)
    inv_432204199063416269197_mem)
    inv_p15192470866850990464_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p10148462207575001322_mem :
    (((10148462207575001322 * 10 ^ 300 +
      47352674020107653476767651555272245423905771364501 * 10 ^ 250 +
      29489702570084122558344512741668821443365573243351 * 10 ^ 200 +
      58161910981022212610618983014913898803388620033676 * 10 ^ 150 +
      37037913719426034830356508641805169500153104560478 * 10 ^ 100 +
      58484966463890685931135603868937520132512292049480 * 10 ^ 50 +
      70842738844640974289753815071594760144316870645311 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 149]
    (by decide +kernel)) inv_495323_mem) inv_58624387_mem) inv_2857812902471132509_mem)
    inv_28886377416776848057_mem)
    inv_p57143009799261576573_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p81896705895525510449_mem :
    (((81896705895525510449195657745382992357488 * 10 ^ 400 +
      45467537938495458578222171202243657456918497483888 * 10 ^ 350 +
      12353583914816233871848772006570520815227612909138 * 10 ^ 300 +
      10220070860003547171849965284305069227139672238287 * 10 ^ 250 +
      41732760191919909721711679242254047233598217484187 * 10 ^ 200 +
      99305782596021160421846940607027412657803654560763 * 10 ^ 150 +
      99771045475129825146495290221882138864918404474280 * 10 ^ 100 +
      54107098265015414255263806019522031099147361289304 * 10 ^ 50 +
      65744269383271597563198652674400868764901609567781 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7,
    1013] (by decide +kernel)) inv_2455771_mem) inv_10327457419_mem) inv_46142150572121_mem)
    inv_4334894623372786051_mem) inv_162118791311055711207247_mem)
    inv_509885378307000107853313_mem) inv_3629399771314937864669291_mem)
    inv_p10148462207575001322_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p63141925054370186788_mem :
    (((63141925054370186788166098827154 * 10 ^ 450 +
      49980171789626081376696093191613037021962211320820 * 10 ^ 400 +
      14640913898162365205845378243728794486004190814020 * 10 ^ 350 +
      43062189450879782640501679240624286817226627276443 * 10 ^ 300 +
      7576397188232634471561735924966063486576273337235 * 10 ^ 250 +
      95410696204309222668230940986405508732204377980247 * 10 ^ 200 +
      85883099573119530711695956348505716443537308096197 * 10 ^ 150 +
      13699027313782202451470138600207504049746032895568 * 10 ^ 100 +
      92616148463038687012972480719199331295267535579294 * 10 ^ 50 +
      54355097319221008511669944869169219667546889234427 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand []
    (by decide +kernel)) inv_1699857167_mem) inv_18099443357_mem) inv_321666596369_mem)
    inv_65921208951107_mem)
    inv_p81896705895525510449_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p39993168188112638289_mem :
    (((399931681881 * 10 ^ 500 +
      12638289260128719632888745350515882165204991365113 * 10 ^ 450 +
      84372107568888002387191211211816938502628475762592 * 10 ^ 400 +
      68242844252202245921703035695660188972324395689279 * 10 ^ 350 +
      66266074596972106911639842909185091054114844999359 * 10 ^ 300 +
      9630522225780372433051419526869057345546829355232 * 10 ^ 250 +
      36536673576663281333990409830663526397506741166758 * 10 ^ 200 +
      88268201980635641758238301939250274577244375923114 * 10 ^ 150 +
      24454885423112146374674473072984586810462925828404 * 10 ^ 100 +
      41923227779494367330759010051281636304535365746571 * 10 ^ 50 +
      14224815106662430243454286837938728787365814856707 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 1069, 73529]
    (by decide +kernel)) inv_16580251_mem) inv_147601093_mem) inv_2354513827_mem)
    inv_p63141925054370186788_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p10349365406200870302_mem :
    (((103493 * 10 ^ 550 +
      65406200870302658499635507034608725399040283478490 * 10 ^ 500 +
      20969715235650717794653320403461889077426073153731 * 10 ^ 450 +
      16660763707405428738039054505766124780454172239955 * 10 ^ 400 +
      16055263647939111972075916574243704992576575989309 * 10 ^ 350 +
      58804360929940995336907222451357514345126605530283 * 10 ^ 300 +
      96756553750139237312124526345744652620564922031519 * 10 ^ 250 +
      17705082195640290822577786928322026770971507514572 * 10 ^ 200 +
      25850318268096637472124840245057351334176300354148 * 10 ^ 150 +
      46036654675527365750331235364563915498707963795982 * 10 ^ 100 +
      44050382324869240320126731124421840548781529336114 * 10 ^ 50 +
      10204456065008834046635308498951023513397161918851 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand []
    (by decide +kernel)) inv_102783607_mem) inv_243821353_mem) inv_3843462156257_mem)
    inv_1277488058941013509_mem)
    inv_p39993168188112638289_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_2053_cofactor_mem : ((((2 ^ 2053 + 1) / 3 / 13466353763 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [5, 59] (by decide +kernel)) inv_815389_mem)
    inv_916451_mem) inv_1215429379159_mem) inv_896867025407153_mem) inv_991544276417689_mem)
    inv_p10349365406200870302_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 1016) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_2053_mem : ((((2 ^ 2053 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 2053 + 1) / 3 = 13466353763 *
    ((2 ^ 2053 + 1) / 3 / 13466353763)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_13466353763_mem)
    inv_two_pow_2053_cofactor_mem

theorem wild_le_two_thousand_fiftythree (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 2053) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 2047 ∨ j = 2053) with h | rfl
  · exact wild_le_two_thousand_fortyseven j hj hj7 h
  · exact inv_two_pow_2053_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^2064)`. -/
theorem mem_of_forall_lt_two_pow_2064 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 2064 ≠ 2 ^ 2064 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 2053) (by norm_num)
    wild_le_two_thousand_fiftythree hx ?_ ih
  intro hd
  rw [show 2053 + 11 = 2064 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^2064)`. -/
theorem exists_least_not_mem_two_pow_2064 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 2064 = 2 ^ 2064 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_2064 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^2064 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_2064 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 2064 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_2064 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 2064 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
