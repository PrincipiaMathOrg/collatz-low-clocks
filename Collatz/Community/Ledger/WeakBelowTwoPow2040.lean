import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow2034

/-! # The weak 3x + 1 conjecture below `2^2040`

Continues `WeakBelowTwoPow2034` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 2029` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 2029`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_two_thousand_twentynine`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 2029`;
* `mem_of_forall_lt_two_pow_2040`: the induction step holds outside the class `-1 (mod 2^2040)`;
* `mem_of_lt_two_pow_2040`: every positive integer below `2^2040 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_2040`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^2040)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_194371_mem : ((194371 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 197, 77849] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_322820573_mem : ((322820573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 7, 19, 67]
    (by decide +kernel)) inv_194371_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2587628811623_mem : ((2587628811623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 157, 4877]
    (by decide +kernel)) inv_322820573_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1315882704317_mem : ((1315882704317 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 389]
    (by decide +kernel)) inv_2587628811623_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_981025873_mem : ((981025873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1315882704317_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2147356172623_mem : ((2147356172623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [467, 6287]
    (by decide +kernel)) inv_981025873_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4378643724121_mem : ((4378643724121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5443]
    (by decide +kernel)) inv_2147356172623_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3280702091_mem : ((3280702091 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4378643724121_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4916137_mem : ((4916137 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3280702091_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56545091_mem : ((56545091 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 12281]
    (by decide +kernel)) inv_4916137_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7361171_mem : ((7361171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 139]
    (by decide +kernel)) inv_56545091_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2306329_mem : ((2306329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [419]
    (by decide +kernel)) inv_7361171_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153487_mem : ((153487 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89] (by decide +kernel))
    inv_2306329_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_432436268597_mem : ((432436268597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 2129, 21647]
    (by decide +kernel)) inv_153487_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_148825119109_mem : ((148825119109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 263]
    (by decide +kernel)) inv_432436268597_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27876833_mem : ((27876833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_148825119109_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1977686377_mem : ((1977686377 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 9497]
    (by decide +kernel)) inv_27876833_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1481783_mem : ((1481783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1977686377_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_557214701_mem : ((557214701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [463, 4349]
    (by decide +kernel)) inv_1481783_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_63540809_mem : ((63540809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 61]
    (by decide +kernel)) inv_557214701_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_114378217_mem : ((114378217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31, 31]
    (by decide +kernel)) inv_63540809_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12169111_mem : ((12169111 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71] (by decide +kernel))
    inv_114378217_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7938349_mem : ((7938349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 7]
    (by decide +kernel)) inv_12169111_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2994671_mem : ((2994671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 101]
    (by decide +kernel)) inv_7938349_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_177257_mem : ((177257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_2994671_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_248257_mem : ((248257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1873]
    (by decide +kernel)) inv_177257_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_107747_mem : ((107747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 83]
    (by decide +kernel)) inv_248257_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_770174485747_mem : ((770174485747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 149, 3793, 5737, 28879] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1154107621_mem : ((1154107621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_770174485747_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_216179_mem : ((216179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1154107621_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_173773_mem : ((173773 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 43]
    (by decide +kernel)) inv_216179_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_672029_mem : ((672029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 167]
    (by decide +kernel)) inv_173773_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_113921_mem : ((113921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 181]
    (by decide +kernel)) inv_672029_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_123289_mem : ((123289 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 73]
    (by decide +kernel)) inv_453073_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_126019_mem : ((126019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 83, 53327] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_426007_mem : ((426007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 23, 227, 3203] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39642996409_mem : ((39642996409 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [719, 86629]
    (by decide +kernel)) inv_426007_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_147774589_mem : ((147774589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_39642996409_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_706975439_mem : ((706975439 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 457]
    (by decide +kernel)) inv_147774589_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_116288101649_mem : ((116288101649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23, 23, 83]
    (by decide +kernel)) inv_706975439_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3310899997_mem : ((3310899997 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_116288101649_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_179850337_mem : ((179850337 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29]
    (by decide +kernel)) inv_3310899997_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_134753_mem : ((134753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_179850337_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_210643_mem : ((210643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 227, 88729] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_249000701_mem : ((249000701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1061, 1487]
    (by decide +kernel)) inv_210643_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_372013_mem : ((372013 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_249000701_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18608323_mem : ((18608323 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 14083]
    (by decide +kernel)) inv_372013_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_139423_mem : ((139423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_18608323_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_186777257_mem : ((186777257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 76463]
    (by decide +kernel)) inv_126019_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_139943_mem : ((139943 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_186777257_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_129783991_mem : ((129783991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 21341]
    (by decide +kernel)) inv_139943_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17345610949_mem : ((17345610949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [89189]
    (by decide +kernel)) inv_129783991_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3249053_mem : ((3249053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_17345610949_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_33443783_mem : ((33443783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [179, 307]
    (by decide +kernel)) inv_3249053_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_801810303961_mem : ((801810303961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [673, 23773]
    (by decide +kernel)) inv_33443783_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_600756971_mem : ((600756971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_801810303961_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2194954416757_mem : ((2194954416757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [113, 21577]
    (by decide +kernel)) inv_600756971_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_409099357_mem : ((409099357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2194954416757_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_153259_mem : ((153259 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_409099357_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_407532329_mem : ((407532329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 761, 11257, 13367] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13140487_mem : ((13140487 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173]
    (by decide +kernel)) inv_407532329_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_440092021_mem : ((440092021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [167, 269]
    (by decide +kernel)) inv_13140487_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_164377_mem : ((164377 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_440092021_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_164581_mem : ((164581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 59, 98269] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_177953_mem : ((177953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [149, 1229, 1297] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_563474701_mem : ((563474701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 349, 1571, 64871] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_210671_mem : ((210671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_563474701_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_96915128029_mem : ((96915128029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 11, 43, 37273]
    (by decide +kernel)) inv_210671_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2759321827_mem : ((2759321827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_96915128029_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6419962511_mem : ((6419962511 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 127]
    (by decide +kernel)) inv_2759321827_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_67007561_mem : ((67007561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_6419962511_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1447853861_mem : ((1447853861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 13, 89]
    (by decide +kernel)) inv_67007561_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66173141_mem : ((66173141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_1447853861_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9983385109_mem : ((9983385109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 1213]
    (by decide +kernel)) inv_66173141_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1864427_mem : ((1864427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9983385109_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_566417_mem : ((566417 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 163]
    (by decide +kernel)) inv_1864427_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30229183_mem : ((30229183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 419]
    (by decide +kernel)) inv_566417_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12936047_mem : ((12936047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 41]
    (by decide +kernel)) inv_30229183_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48060829_mem : ((48060829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 7, 29]
    (by decide +kernel)) inv_12936047_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9280939_mem : ((9280939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1033]
    (by decide +kernel)) inv_48060829_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_180437_mem : ((180437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_9280939_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_182089_mem : ((182089 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 4001, 34883] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_185557_mem : ((185557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 19, 31, 181, 233] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1847023_mem : ((1847023 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 11, 11, 179, 5189] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12863393_mem : ((12863393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [9323]
    (by decide +kernel)) inv_1847023_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5069539_mem : ((5069539 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [263]
    (by decide +kernel)) inv_12863393_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_188029_mem : ((188029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [199]
    (by decide +kernel)) inv_5069539_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25631339_mem : ((25631339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 13441, 44101] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_192043_mem : ((192043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_25631339_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_210101_mem : ((210101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [131, 233, 9187] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_216899_mem : ((216899 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5581]
    (by decide +kernel)) inv_207481_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_229727_mem : ((229727 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [6197, 49477] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_229961_mem : ((229961 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 149]
    (by decide +kernel)) inv_206399_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_271499_mem : ((271499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [53, 83, 41269] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11573329_mem : ((11573329 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [101, 4363, 17579] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_458207_mem : ((458207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53] (by decide +kernel))
    inv_11573329_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_374461_mem : ((374461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [547]
    (by decide +kernel)) inv_458207_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_295951_mem : ((295951 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 23]
    (by decide +kernel)) inv_374461_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_302317_mem : ((302317 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5623, 28703] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_324641_mem : ((324641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 7, 19, 46633] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_429953_mem : ((429953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 593, 7481] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_740034011_mem : ((740034011 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 17, 17, 41, 47]
    (by decide +kernel)) inv_429953_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2920398953_mem : ((2920398953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 229]
    (by decide +kernel)) inv_740034011_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10886179_mem : ((10886179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2920398953_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_793333_mem : ((793333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 23]
    (by decide +kernel)) inv_10886179_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_363199_mem : ((363199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 79]
    (by decide +kernel)) inv_793333_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5093173_mem : ((5093173 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 15131]
    (by decide +kernel)) inv_138923_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_99659293_mem : ((99659293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 1871]
    (by decide +kernel)) inv_5093173_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_373349_mem : ((373349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_99659293_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_254627039_mem : ((254627039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 17, 83, 4651, 10357] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_381559_mem : ((381559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_254627039_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_431659_mem : ((431659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1061]
    (by decide +kernel)) inv_271499_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9094291_mem : ((9094291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 21773, 24359] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_783599_mem : ((783599 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 23]
    (by decide +kernel)) inv_9094291_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_610376941_mem : ((610376941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 227, 353]
    (by decide +kernel)) inv_783599_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84352391_mem : ((84352391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37]
    (by decide +kernel)) inv_610376941_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2063651_mem : ((2063651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [131]
    (by decide +kernel)) inv_84352391_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_824741_mem : ((824741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 107]
    (by decide +kernel)) inv_2063651_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_437861_mem : ((437861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 71]
    (by decide +kernel)) inv_824741_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_469303_mem : ((469303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 223, 389, 1447] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37106224229_mem : ((37106224229 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 17, 2111, 7963, 31667] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27718793_mem : ((27718793 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_37106224229_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4008287_mem : ((4008287 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [193]
    (by decide +kernel)) inv_27718793_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_548837_mem : ((548837 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 43]
    (by decide +kernel)) inv_4008287_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1656412759_mem : ((1656412759 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 197, 7789, 31321] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15735507521_mem : ((15735507521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 409]
    (by decide +kernel)) inv_1656412759_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14737301_mem : ((14737301 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_15735507521_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_550447_mem : ((550447 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_14737301_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21126943_mem : ((21126943 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 13, 2003, 12413] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_599719_mem : ((599719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_21126943_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34804799_mem : ((34804799 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 31, 683]
    (by decide +kernel)) inv_381559_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_599783_mem : ((599783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_34804799_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_602603_mem : ((602603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [157, 401, 25601] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_696721_mem : ((696721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 173, 197, 1613] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1485629851_mem : ((1485629851 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 97, 42433, 69163] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3938180629_mem : ((3938180629 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 61]
    (by decide +kernel)) inv_1485629851_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_735467_mem : ((735467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3938180629_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_815291_mem : ((815291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 4931, 44267] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_834703_mem : ((834703 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 67, 67, 13127] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3274391_mem : ((3274391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 89, 859, 11467] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8703959917_mem : ((8703959917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 7, 127, 457]
    (by decide +kernel)) inv_3274391_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2584466125991_mem : ((2584466125991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 2053]
    (by decide +kernel)) inv_8703959917_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_754232934121_mem : ((754232934121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 41]
    (by decide +kernel)) inv_2584466125991_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_565109591_mem : ((565109591 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_754232934121_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_845129_mem : ((845129 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_565109591_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2384813_mem : ((2384813 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2897]
    (by decide +kernel)) inv_550447_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_872863_mem : ((872863 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [977]
    (by decide +kernel)) inv_2384813_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1930359097_mem : ((1930359097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 31, 241, 241]
    (by decide +kernel)) inv_185557_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1446323_mem : ((1446323 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1930359097_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_961747_mem : ((961747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 71]
    (by decide +kernel)) inv_1446323_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_964883_mem : ((964883 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7, 7, 449, 8387] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_371085667_mem : ((371085667 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 47, 193, 229, 283, 337] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_970219_mem : ((970219 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_371085667_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_990589_mem : ((990589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [18583, 35573] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1037567_mem : ((1037567 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [37, 4957, 7573] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1061561_mem : ((1061561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 883, 3739] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10534739_mem : ((10534739 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 16193]
    (by decide +kernel)) inv_696721_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1243393_mem : ((1243393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_10534739_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4327135357_mem : ((4327135357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 419, 433]
    (by decide +kernel)) inv_548837_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_404455573_mem : ((404455573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 5]
    (by decide +kernel)) inv_4327135357_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1847967463609_mem : ((1847967463609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 72101]
    (by decide +kernel)) inv_404455573_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4490947849_mem : ((4490947849 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_1847967463609_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10881397_mem : ((10881397 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_4490947849_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2996467403_mem : ((2996467403 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43, 859]
    (by decide +kernel)) inv_10881397_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26379989_mem : ((26379989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_2996467403_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_52117523_mem : ((52117523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 53]
    (by decide +kernel)) inv_26379989_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1363993_mem : ((1363993 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_52117523_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23312857_mem : ((23312857 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 1489]
    (by decide +kernel)) inv_123289_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6101321_mem : ((6101321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7]
    (by decide +kernel)) inv_23312857_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6148559_mem : ((6148559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 269]
    (by decide +kernel)) inv_6101321_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3880720159_mem : ((3880720159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_169319_mem) inv_6148559_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1702418821_mem : ((1702418821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1171]
    (by decide +kernel)) inv_3880720159_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12825255109_mem : ((12825255109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43, 47]
    (by decide +kernel)) inv_1702418821_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2402333_mem : ((2402333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_12825255109_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1921747_mem : ((1921747 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 37]
    (by decide +kernel)) inv_2402333_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_184409959_mem : ((184409959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [64037]
    (by decide +kernel)) inv_1921747_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1381693_mem : ((1381693 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_184409959_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1390541_mem : ((1390541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6271]
    (by decide +kernel)) inv_295951_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25024679_mem : ((25024679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83, 673]
    (by decide +kernel)) inv_599719_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1669763_mem : ((1669763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [179]
    (by decide +kernel)) inv_25024679_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3562441609_mem : ((3562441609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [53, 71, 859]
    (by decide +kernel)) inv_735467_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_331528834291_mem : ((331528834291 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 8161]
    (by decide +kernel)) inv_3562441609_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30242484197_mem : ((30242484197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [487]
    (by decide +kernel)) inv_331528834291_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_160862574856861_mem : ((160862574856861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 359, 1223]
    (by decide +kernel)) inv_30242484197_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_119927366941_mem : ((119927366941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_160862574856861_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_179174353_mem : ((179174353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_119927366941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23109217_mem : ((23109217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173]
    (by decide +kernel)) inv_179174353_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4358821_mem : ((4358821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 23]
    (by decide +kernel)) inv_23109217_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1693051_mem : ((1693051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [521]
    (by decide +kernel)) inv_4358821_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3174739_mem : ((3174739 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1709]
    (by decide +kernel)) inv_1243393_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7907569_mem : ((7907569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3331]
    (by decide +kernel)) inv_3174739_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_38938489_mem : ((38938489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1321]
    (by decide +kernel)) inv_7907569_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2489126377_mem : ((2489126377 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 1471]
    (by decide +kernel)) inv_38938489_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1861261_mem : ((1861261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2489126377_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_324263969_mem : ((324263969 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [421, 6421, 80449] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14746597_mem : ((14746597 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_324263969_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_83673311_mem : ((83673311 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7573]
    (by decide +kernel)) inv_14746597_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11569109989_mem : ((11569109989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [92269]
    (by decide +kernel)) inv_83673311_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4312541_mem : ((4312541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_11569109989_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1906393_mem : ((1906393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 59]
    (by decide +kernel)) inv_4312541_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24418679_mem : ((24418679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 48973]
    (by decide +kernel)) inv_133097_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_456909144221_mem : ((456909144221 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 569, 1877]
    (by decide +kernel)) inv_24418679_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_125174542159_mem : ((125174542159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [977]
    (by decide +kernel)) inv_456909144221_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_187574239_mem : ((187574239 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_125174542159_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2567106181_mem : ((2567106181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [9133]
    (by decide +kernel)) inv_187574239_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1917659_mem : ((1917659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2567106181_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2567804959_mem : ((2567804959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 269, 457]
    (by decide +kernel)) inv_1363993_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18277333_mem : ((18277333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_2567804959_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1979741_mem : ((1979741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29]
    (by decide +kernel)) inv_18277333_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1991137_mem : ((1991137 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [15101, 87991] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_634674197_mem : ((634674197 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [353, 6607]
    (by decide +kernel)) inv_363199_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2021003_mem : ((2021003 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_634674197_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_478559507_mem : ((478559507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 19, 4099]
    (by decide +kernel)) inv_216899_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2051479_mem : ((2051479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_478559507_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2094041_mem : ((2094041 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 9067, 47659] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2411009_mem : ((2411009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [27427]
    (by decide +kernel)) inv_469303_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_64925207_mem : ((64925207 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 13, 47, 53, 503, 1523] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2432263_mem : ((2432263 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_64925207_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2445647_mem : ((2445647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 131, 877, 3677] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3604583557_mem : ((3604583557 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [113, 10691]
    (by decide +kernel)) inv_1991137_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2692667_mem : ((2692667 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3604583557_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3019153_mem : ((3019153 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 11, 59]
    (by decide +kernel)) inv_567263_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_74643623_mem : ((74643623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 673, 1307, 2417] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5617033_mem : ((5617033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 313]
    (by decide +kernel)) inv_324641_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6014745179_mem : ((6014745179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 61, 193]
    (by decide +kernel)) inv_5617033_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_707249620641271261_mem : ((707249620641271261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [2113] (by decide +kernel)) inv_74643623_mem) inv_6014745179_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_264425331745241_mem : ((264425331745241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_707249620641271261_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_198120877931_mem : ((198120877931 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_264425331745241_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1033931023_mem : ((1033931023 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_198120877931_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4121592331_mem : ((4121592331 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5347]
    (by decide +kernel)) inv_1033931023_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_197249691721_mem : ((197249691721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [109, 293]
    (by decide +kernel)) inv_4121592331_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6214545247487_mem : ((6214545247487 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [21067]
    (by decide +kernel)) inv_197249691721_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_162158859589_mem : ((162158859589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_6214545247487_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_60446891_mem : ((60446891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_162158859589_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3351451_mem : ((3351451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37] (by decide +kernel))
    inv_60446891_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3886843_mem : ((3886843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3191]
    (by decide +kernel)) inv_815291_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4768693_mem : ((4768693 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 379]
    (by decide +kernel)) inv_2411009_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4780079_mem : ((4780079 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59119]
    (by decide +kernel)) inv_431659_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4855651_mem : ((4855651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 71]
    (by decide +kernel)) inv_2692667_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5474611_mem : ((5474611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [15887]
    (by decide +kernel)) inv_229961_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5488243_mem : ((5488243 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 61]
    (by decide +kernel)) inv_5474611_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32155549_mem : ((32155549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 409]
    (by decide +kernel)) inv_602603_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2318613851_mem : ((2318613851 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 9643]
    (by decide +kernel)) inv_32155549_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7871358161_mem : ((7871358161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 197]
    (by decide +kernel)) inv_2318613851_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5897621_mem : ((5897621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_7871358161_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6116731_mem : ((6116731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 191, 227, 17203] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7479299_mem : ((7479299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [10463]
    (by decide +kernel)) inv_1917659_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7617959_mem : ((7617959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [113, 127, 1061, 2671] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8929873_mem : ((8929873 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 83, 929, 36551] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4138722829_mem : ((4138722829 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 13, 1361, 2953, 32693] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6096450361_mem : ((6096450361 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [983]
    (by decide +kernel)) inv_4138722829_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6093405181_mem : ((6093405181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 29]
    (by decide +kernel)) inv_6096450361_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9103693_mem : ((9103693 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_6093405181_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1544823503_mem : ((1544823503 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 163, 683]
    (by decide +kernel)) inv_1861261_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_255611359_mem : ((255611359 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [443]
    (by decide +kernel)) inv_1544823503_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20882507909_mem : ((20882507909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 17, 293]
    (by decide +kernel)) inv_255611359_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15599483_mem : ((15599483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_20882507909_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24334112347_mem : ((24334112347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 193, 863]
    (by decide +kernel)) inv_15599483_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_126992137_mem : ((126992137 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_24334112347_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_81513489017_mem : ((81513489017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 157, 421]
    (by decide +kernel)) inv_126992137_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_303852469_mem : ((303852469 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_81513489017_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9287737_mem : ((9287737 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41] (by decide +kernel))
    inv_303852469_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16688803_mem : ((16688803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5087]
    (by decide +kernel)) inv_437861_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10828549_mem : ((10828549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [433]
    (by decide +kernel)) inv_16688803_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_116383531421_mem : ((116383531421 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 11, 353, 4877]
    (by decide +kernel)) inv_164377_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_741203809_mem : ((741203809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_116383531421_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12193283_mem : ((12193283 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_741203809_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13404877_mem : ((13404877 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 4447]
    (by decide +kernel)) inv_139423_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15528983_mem : ((15528983 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 2621]
    (by decide +kernel)) inv_1669763_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16534087_mem : ((16534087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 2459, 69239] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16747883_mem : ((16747883 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 101, 997, 3187] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_751371743_mem : ((751371743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107, 52667]
    (by decide +kernel)) inv_177953_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21771427_mem : ((21771427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31]
    (by decide +kernel)) inv_751371743_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15473098477_mem : ((15473098477 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 107, 113, 2917, 45131] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23117179_mem : ((23117179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15473098477_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15837794639_mem : ((15837794639 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_9103693_mem) inv_9287737_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23732959_mem : ((23732959 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_15837794639_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25395763_mem : ((25395763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 41]
    (by decide +kernel)) inv_16534087_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32110669_mem : ((32110669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [85247]
    (by decide +kernel)) inv_2021003_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37397159_mem : ((37397159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [51599]
    (by decide +kernel)) inv_970219_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42042521_mem : ((42042521 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 31, 37, 97, 97, 149] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43970777_mem : ((43970777 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [56731]
    (by decide +kernel)) inv_1037567_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_58867823681_mem : ((58867823681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1013, 3697]
    (by decide +kernel)) inv_42042521_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44106761_mem : ((44106761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_58867823681_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4549657813_mem : ((4549657813 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [67, 197, 233, 691, 1433] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_57777029_mem : ((57777029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_4549657813_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_352765991_mem : ((352765991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 281]
    (by decide +kernel)) inv_57777029_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6194291149_mem : ((6194291149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 7247]
    (by decide +kernel)) inv_352765991_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_46180103_mem : ((46180103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_6194291149_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_345159863_mem : ((345159863 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 1009]
    (by decide +kernel)) inv_23117179_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_356911081_mem : ((356911081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 73]
    (by decide +kernel)) inv_345159863_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_432883679_mem : ((432883679 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [811]
    (by decide +kernel)) inv_356911081_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9304109053973_mem : ((9304109053973 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2857, 40163]
    (by decide +kernel)) inv_432883679_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34855553399_mem : ((34855553399 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_9304109053973_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_52231099_mem : ((52231099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_34855553399_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_60359861_mem : ((60359861 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [18133]
    (by decide +kernel)) inv_8929873_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41417028319_mem : ((41417028319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 19, 823]
    (by decide +kernel)) inv_37397159_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_62063479_mem : ((62063479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_41417028319_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13921501327_mem : ((13921501327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 3823, 7039, 99131] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_104306953_mem : ((104306953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_13921501327_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_147631777_mem : ((147631777 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 331, 397]
    (by decide +kernel)) inv_599783_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_108405587_mem : ((108405587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [491]
    (by decide +kernel)) inv_147631777_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_124000753_mem : ((124000753 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 109, 191]
    (by decide +kernel)) inv_107747_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_139283909_mem : ((139283909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31, 1439]
    (by decide +kernel)) inv_2094041_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_146017021_mem : ((146017021 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 103, 2803, 19913] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_236970001_mem : ((236970001 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [64661]
    (by decide +kernel)) inv_2445647_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_259893061_mem : ((259893061 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 683]
    (by decide +kernel)) inv_13404877_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_687809677_mem : ((687809677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 367, 1637]
    (by decide +kernel)) inv_153259_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_361254683_mem : ((361254683 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [701]
    (by decide +kernel)) inv_687809677_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_555757259_mem : ((555757259 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47, 37633]
    (by decide +kernel)) inv_210101_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_585476081_mem : ((585476081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1657]
    (by decide +kernel)) inv_236970001_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9250991812608757_mem : ((9250991812608757 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 19, 389, 4073, 42221]
    (by decide +kernel)) inv_1390541_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3455300726821_mem : ((3455300726821 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9250991812608757_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_645931093_mem : ((645931093 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3455300726821_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12864760639_mem : ((12864760639 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79, 173, 13799]
    (by decide +kernel)) inv_182089_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_681954407_mem : ((681954407 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [283]
    (by decide +kernel)) inv_12864760639_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_745704119_mem : ((745704119 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 167]
    (by decide +kernel)) inv_259893061_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_946286053_mem : ((946286053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 13, 53, 3541, 37087] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1032750029_mem : ((1032750029 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 2543]
    (by decide +kernel)) inv_108405587_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10548442631333_mem : ((10548442631333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 251, 8887, 12289, 27031] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39438344833_mem : ((39438344833 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_10548442631333_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1607220683_mem : ((1607220683 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [109]
    (by decide +kernel)) inv_39438344833_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13805567803_mem : ((13805567803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 307, 19853]
    (by decide +kernel)) inv_302317_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3578965879_mem : ((3578965879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [173]
    (by decide +kernel)) inv_13805567803_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2528694923_mem : ((2528694923 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 41]
    (by decide +kernel)) inv_3578965879_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4585326366427_mem : ((4585326366427 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_2432263_mem) inv_2528694923_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_147729046271_mem : ((147729046271 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_4585326366427_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1339080420919_mem : ((1339080420919 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 263]
    (by decide +kernel)) inv_147729046271_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2002612793_mem : ((2002612793 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1339080420919_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2009247781_mem : ((2009247781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 7873]
    (by decide +kernel)) inv_15528983_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2362425017_mem : ((2362425017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 457, 2341]
    (by decide +kernel)) inv_113921_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40734607981_mem : ((40734607981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [92237]
    (by decide +kernel)) inv_2362425017_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_246307544999_mem : ((246307544999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 1699]
    (by decide +kernel)) inv_40734607981_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13538223207701_mem : ((13538223207701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [191, 193]
    (by decide +kernel)) inv_246307544999_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1897110814370791_mem : ((1897110814370791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101, 1861]
    (by decide +kernel)) inv_13538223207701_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15557817314671_mem : ((15557817314671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_1897110814370791_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1981640067553_mem : ((1981640067553 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_15557817314671_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1462474125779_mem : ((1462474125779 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 197]
    (by decide +kernel)) inv_1981640067553_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2191519669_mem : ((2191519669 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1462474125779_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26853592253_mem : ((26853592253 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13, 1019]
    (by decide +kernel)) inv_1032750029_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2748213749_mem : ((2748213749 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [137]
    (by decide +kernel)) inv_26853592253_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4772046042497_mem : ((4772046042497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [17, 31] (by decide +kernel)) inv_274007_mem) inv_44106761_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4469323841_mem : ((4469323841 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_4772046042497_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_20477354719_mem : ((20477354719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [389, 18427]
    (by decide +kernel)) inv_1906393_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5125718713_mem : ((5125718713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 103]
    (by decide +kernel)) inv_20477354719_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5940961393_mem : ((5940961393 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 19, 47]
    (by decide +kernel)) inv_52231099_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6620587691_mem : ((6620587691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 2467]
    (by decide +kernel)) inv_62063479_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6658047301_mem : ((6658047301 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1723, 13883]
    (by decide +kernel)) inv_373349_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7252340681_mem : ((7252340681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 131, 16981]
    (by decide +kernel)) inv_872863_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9255967199_mem : ((9255967199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 479, 2087]
    (by decide +kernel)) inv_990589_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8266885217_mem : ((8266885217 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [599]
    (by decide +kernel)) inv_9255967199_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8886076279_mem : ((8886076279 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 43, 131, 2221, 14657] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10497400999_mem : ((10497400999 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 257]
    (by decide +kernel)) inv_2191519669_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11769203189_mem : ((11769203189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [359, 9181]
    (by decide +kernel)) inv_4780079_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_321710444112643141_mem : ((321710444112643141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [613, 10099, 60397, 65761, 69991]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5833607878662709_mem : ((5833607878662709 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_321710444112643141_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2178887404879_mem : ((2178887404879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_5833607878662709_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_363328931671_mem : ((363328931671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [223]
    (by decide +kernel)) inv_2178887404879_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14288470039_mem : ((14288470039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [211]
    (by decide +kernel)) inv_363328931671_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_181476718811_mem : ((181476718811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157, 16787]
    (by decide +kernel)) inv_46180103_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16282595213_mem : ((16282595213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [479]
    (by decide +kernel)) inv_181476718811_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23893637723_mem : ((23893637723 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139, 223, 503]
    (by decide +kernel)) inv_2051479_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25687696051_mem : ((25687696051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 71]
    (by decide +kernel)) inv_10497400999_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5177764448333_mem : ((5177764448333 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 359, 1409, 18691, 62207] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48867408228101_mem : ((48867408228101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97, 521]
    (by decide +kernel)) inv_5177764448333_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36504538019_mem : ((36504538019 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_48867408228101_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36781693621_mem : ((36781693621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [239, 331, 7541]
    (by decide +kernel)) inv_164581_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_451010465099_mem : ((451010465099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 4903, 5323]
    (by decide +kernel)) inv_4855651_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43650928823_mem : ((43650928823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [691]
    (by decide +kernel)) inv_451010465099_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43922553067_mem : ((43922553067 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 23, 227]
    (by decide +kernel)) inv_1607220683_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_80918242901_mem : ((80918242901 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [401, 24659]
    (by decide +kernel)) inv_5488243_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_493870379803_mem : ((493870379803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [139, 14683]
    (by decide +kernel)) inv_645931093_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7682352978457_mem : ((7682352978457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41647]
    (by decide +kernel)) inv_493870379803_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_97852148327_mem : ((97852148327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_7682352978457_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7674484573559_mem : ((7674484573559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 347, 18433]
    (by decide +kernel)) inv_146017021_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_934467867647_mem : ((934467867647 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [163]
    (by decide +kernel)) inv_7674484573559_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_108199093241_mem : ((108199093241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31]
    (by decide +kernel)) inv_934467867647_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_130498542071_mem : ((130498542071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17389]
    (by decide +kernel)) inv_2009247781_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_216607159553_mem : ((216607159553 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [199, 1523, 4967]
    (by decide +kernel)) inv_192043_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_283473114157_mem : ((283473114157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_229727_mem) inv_6620587691_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32825153250767_mem : ((32825153250767 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 53, 431, 1973]
    (by decide +kernel)) inv_139283909_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1535620054537_mem : ((1535620054537 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [251]
    (by decide +kernel)) inv_32825153250767_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_49871217230699_mem : ((49871217230699 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 8669]
    (by decide +kernel)) inv_1535620054537_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_372915383081_mem : ((372915383081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_49871217230699_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2744187751850609_mem : ((2744187751850609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 97, 521, 1303]
    (by decide +kernel)) inv_585476081_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5124852624223_mem : ((5124852624223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2744187751850609_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_956119688243_mem : ((956119688243 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [499]
    (by decide +kernel)) inv_5124852624223_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_396079491989_mem : ((396079491989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [277]
    (by decide +kernel)) inv_956119688243_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_471308325391_mem : ((471308325391 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [211, 673]
    (by decide +kernel)) inv_8886076279_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_515490605879_mem : ((515490605879 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [58193]
    (by decide +kernel)) inv_5940961393_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_605678938741_mem : ((605678938741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 563]
    (by decide +kernel)) inv_11769203189_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40055172934306741_mem : ((40055172934306741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 1103] (by decide +kernel)) inv_6116731_mem) inv_361254683_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14960846464507_mem : ((14960846464507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_40055172934306741_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_623679354733_mem : ((623679354733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [223]
    (by decide +kernel)) inv_14960846464507_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25081419424976071_mem : ((25081419424976071 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2309, 2467, 97847]
    (by decide +kernel)) inv_60359861_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_638937258078811_mem : ((638937258078811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_25081419424976071_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1672193721293_mem : ((1672193721293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_638937258078811_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1803574684627_mem : ((1803574684627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4679]
    (by decide +kernel)) inv_515490605879_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1934232072869_mem : ((1934232072869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [131] (by decide +kernel)) inv_3351451_mem) inv_5897621_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2157531989927_mem : ((2157531989927 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [43, 109, 113, 577, 1187, 3989]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2891240176603_mem : ((2891240176603 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 2957]
    (by decide +kernel)) inv_130498542071_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3379347587257_mem : ((3379347587257 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 8329]
    (by decide +kernel)) inv_216607159553_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4279270176481_mem : ((4279270176481 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 37, 94331]
    (by decide +kernel)) inv_16747883_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4934701829699_mem : ((4934701829699 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 57191]
    (by decide +kernel)) inv_8266885217_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6474515920349_mem : ((6474515920349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 15973]
    (by decide +kernel)) inv_108199093241_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7010457074809_mem : ((7010457074809 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 7, 41] (by decide +kernel)) inv_605147_mem) inv_10828549_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8129835175937_mem : ((8129835175937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_43970777_mem) inv_124000753_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10725415482179_mem : ((10725415482179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_1979741_mem) inv_7252340681_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_322556619645433907_mem : ((322556619645433907 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [19] (by decide +kernel)) inv_1061561_mem) inv_10725415482179_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2416757889451303_mem : ((2416757889451303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_322556619645433907_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_192788092076011_mem : ((192788092076011 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [107]
    (by decide +kernel)) inv_2416757889451303_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19259645381351_mem : ((19259645381351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [67] (by decide +kernel))
    inv_192788092076011_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28625358314921_mem : ((28625358314921 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 19, 23]
    (by decide +kernel)) inv_3379347587257_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40180721696263_mem : ((40180721696263 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 97, 113]
    (by decide +kernel)) inv_97852148327_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_208563750356473_mem : ((208563750356473 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 29, 3023, 12503]
    (by decide +kernel)) inv_25395763_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3008878858102571_mem : ((3008878858102571 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 661, 7793]
    (by decide +kernel)) inv_623679354733_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_275037378138247_mem : ((275037378138247 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_3008878858102571_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5779966064226864199_mem : ((5779966064226864199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [33053, 40483]
    (by decide +kernel)) inv_2891240176603_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_618047218732134781_mem : ((618047218732134781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 13]
    (by decide +kernel)) inv_5779966064226864199_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_15697414419989479_mem : ((15697414419989479 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17] (by decide +kernel))
    inv_618047218732134781_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13677698635707781_mem : ((13677698635707781 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 11, 17]
    (by decide +kernel)) inv_15697414419989479_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_318607852784286042883033_mem : ((318607852784286042883033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 71, 1237, 6449]
    (by decide +kernel)) inv_13677698635707781_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3094050363194012866643_mem : ((3094050363194012866643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_318607852784286042883033_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6933877805962678237_mem : ((6933877805962678237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3094050363194012866643_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2597606570665339_mem : ((2597606570665339 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_6933877805962678237_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_287073153726127_mem : ((287073153726127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 59]
    (by decide +kernel)) inv_2597606570665339_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_292491026983651_mem : ((292491026983651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7, 13] (by decide +kernel)) inv_180437_mem) inv_23893637723_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_424035346618901_mem : ((424035346618901 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 3823, 8293]
    (by decide +kernel)) inv_5125718713_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_624041110778347_mem : ((624041110778347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [2003] (by decide +kernel)) inv_834703_mem) inv_2002612793_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3320619405947276099_mem : ((3320619405947276099 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 29, 6263]
    (by decide +kernel)) inv_287073153726127_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4975953155765149_mem : ((4975953155765149 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_3320619405947276099_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_831568267418176891_mem : ((831568267418176891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [229, 487]
    (by decide +kernel)) inv_4975953155765149_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6218107682588561_mem : ((6218107682588561 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_831568267418176891_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_784603423418077_mem : ((784603423418077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [677]
    (by decide +kernel)) inv_6218107682588561_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1371866603421889_mem : ((1371866603421889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 127]
    (by decide +kernel)) inv_424035346618901_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9005486428660036981_mem : ((9005486428660036981 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [2843] (by decide +kernel)) inv_7479299_mem) inv_283473114157_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1678457957627989_mem : ((1678457957627989 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_9005486428660036981_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4135491570175183_mem : ((4135491570175183 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 7] (by decide +kernel)) inv_23732959_mem) inv_6658047301_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_70024293392301449_mem : ((70024293392301449 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 1193]
    (by decide +kernel)) inv_4135491570175183_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2610249505180223_mem : ((2610249505180223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5]
    (by decide +kernel)) inv_70024293392301449_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8210098540436357_mem : ((8210098540436357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 283, 1381]
    (by decide +kernel)) inv_396079491989_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8857284942594943_mem : ((8857284942594943 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 113, 229, 1427]
    (by decide +kernel)) inv_25687696051_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2940799702908765431_mem : ((2940799702908765431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 1093] (by decide +kernel)) inv_964883_mem) inv_372915383081_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22033963808007733_mem : ((22033963808007733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_2940799702908765431_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31622829482056517_mem : ((31622829482056517 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [89] (by decide +kernel)) inv_21771427_mem) inv_43650928823_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_36310179456482227_mem : ((36310179456482227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 613]
    (by decide +kernel)) inv_31622829482056517_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_39632416111691891_mem : ((39632416111691891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 43, 83]
    (by decide +kernel)) inv_624041110778347_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_96634879710844543_mem : ((96634879710844543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_188029_mem) inv_1371866603421889_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_361365427873900553_mem : ((361365427873900553 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 1063, 22051]
    (by decide +kernel)) inv_6474515920349_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_764996918747216609_mem : ((764996918747216609 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 46933]
    (by decide +kernel)) inv_1678457957627989_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1292157350230088933_mem : ((1292157350230088933 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 41, 2309]
    (by decide +kernel)) inv_2610249505180223_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5804346048036215539_mem : ((5804346048036215539 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 2767, 16831]
    (by decide +kernel)) inv_1934232072869_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3005097242152616087_mem : ((3005097242152616087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [691]
    (by decide +kernel)) inv_5804346048036215539_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9519119166416839871_mem : ((9519119166416839871 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 8647]
    (by decide +kernel)) inv_96634879710844543_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25825196457316267722377_mem : ((25825196457316267722377 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3461, 30829]
    (by decide +kernel)) inv_1292157350230088933_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19349547795192008783_mem : ((19349547795192008783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_25825196457316267722377_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3541851120618147533501_mem : ((3541851120618147533501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 31153, 35339]
    (by decide +kernel)) inv_784603423418077_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_54326631910655852550247_mem : ((54326631910655852550247 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel)) inv_134753_mem)
    inv_104306953_mem) inv_471308325391_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3395449134841499061528509971_mem : ((3395449134841499061528509971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [23, 1117, 58193] (by decide +kernel)) inv_745704119_mem) inv_8129835175937_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5272658759855118208066932314911_mem :
    ((5272658759855118208066932314911 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel)) inv_16282595213_mem)
    inv_43922553067_mem) inv_4934701829699_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_381129531466067479132336906523760079390200365076155303969445313963055992734259_mem :
    ((381129531466067479132336906523760079390200365076155303969445313963055992734259 : ℕ) : ℚ)⁻¹ ∈
      S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 223, 239, 313, 19213, 89189]
    (by decide +kernel)) inv_14288470039_mem) inv_605678938741_mem) inv_1672193721293_mem)
    inv_5272658759855118208066932314911_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p46830405607676165088_mem :
    (((468304056076761 * 10 ^ 100 +
      65088793671104200268171065841862119452160608918604 * 10 ^ 50 +
      24398561145822371136268750704262127403003729107429 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2213] (by decide +kernel))
    inv_7617959_mem) inv_1803574684627_mem) inv_361365427873900553_mem)
    inv_381129531466067479132336906523760079390200365076155303969445313963055992734259_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p13072877795552516980_mem :
    (((13072877 * 10 ^ 150 +
      79555251698060486344984955721747713756304794766835 * 10 ^ 100 +
      44206590025842187788083006496492388848340019908585 * 10 ^ 50 +
      17982599920220269966184639742912945239394842275351 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 97]
    (by decide +kernel)) inv_555757259_mem) inv_36781693621_mem) inv_80918242901_mem)
    inv_7010457074809_mem)
    inv_p46830405607676165088_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p19793571675708347646_mem :
    (((1979357167570 * 10 ^ 200 +
      83476462469206632477813357014658671614484188663431 * 10 ^ 150 +
      21412128958167629729240038061062043533155699275809 * 10 ^ 100 +
      77487341798693892337255477259572033813977994739881 * 10 ^ 50 +
      29798500525681487330870006946342111384746272786649 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 47,
    643, 877, 3803] (by decide +kernel)) inv_1693051_mem) inv_32110669_mem) inv_2748213749_mem)
    inv_54326631910655852550247_mem)
    inv_p13072877795552516980_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p15338892764388341656_mem :
    (((1533889276438834165675954244669 * 10 ^ 250 +
      18747476217084760350641866210377966624343606227441 * 10 ^ 200 +
      77597598492118448814000250838420533729657622805391 * 10 ^ 150 +
      2497876360705387976149191704287150872836601245107 * 10 ^ 100 +
      75556735633256383303664858410760446773075624412579 * 10 ^ 50 +
      56388584956523446299706713307802710336776767115963 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel)) inv_845129_mem)
    inv_275037378138247_mem) inv_292491026983651_mem) inv_8210098540436357_mem)
    inv_3541851120618147533501_mem)
    inv_p19793571675708347646_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1009) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p15601214732983383017_mem :
    (((1560121473298338301753 * 10 ^ 300 +
      60694651227657310701357148636786835475151005091423 * 10 ^ 250 +
      26498520178519747462777210339544676420625541923615 * 10 ^ 200 +
      64687788005382078687741186952848551419020581297538 * 10 ^ 150 +
      32835287213132336216738933831032024763477333751640 * 10 ^ 100 +
      93802693973496485249609376039218263605951736172421 * 10 ^ 50 +
      19783097968864146144122895263576489180407647651951 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [827] (by decide +kernel))
    inv_4768693_mem) inv_36310179456482227_mem) inv_3005097242152616087_mem)
    inv_p15338892764388341656_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p80511956012967787066_mem :
    (((8051195601296778706 * 10 ^ 350 +
      64001623542142653691732573291554828571318264487472 * 10 ^ 300 +
      2479375977285427812693098156342022360240820917965 * 10 ^ 250 +
      45926912069561791649746103476227639012038823813872 * 10 ^ 200 +
      70210643658965122449490000538350693513812384673960 * 10 ^ 150 +
      68281420750651871740717313666109417906444812836206 * 10 ^ 100 +
      49933061615322965344909085081297049909161183120550 * 10 ^ 50 +
      90758905479049233885679025121777911093174564372989 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 13]
    (by decide +kernel)) inv_1381693_mem) inv_4279270176481_mem) inv_208563750356473_mem)
    inv_8857284942594943_mem)
    inv_p15601214732983383017_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1006) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p14303398419711004497_mem :
    (((14303398419 * 10 ^ 400 +
      71100449778230851543275166077429408540377865061776 * 10 ^ 350 +
      14560277071248304303623184140366675303375057362282 * 10 ^ 300 +
      17955613245007327443826232409252963898054771221565 * 10 ^ 250 +
      55360988238075950517571565213486383862982214215037 * 10 ^ 200 +
      39705341366077782239226729217815931182078387195196 * 10 ^ 150 +
      51288594411857083837211550202788305584983112067619 * 10 ^ 100 +
      10988753018623291679950440077875232065587837103310 * 10 ^ 50 +
      90729237259778346954670223705720251605717348098397 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4469323841_mem) inv_39632416111691891_mem) inv_9519119166416839871_mem)
    inv_p80511956012967787066_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p16862761889027995396_mem :
    (((16862761889027995396964375596637617387966984794 * 10 ^ 400 +
      22367036525058555559829263358358645596583558310811 * 10 ^ 350 +
      87888744314765313891954031079222539709293614416083 * 10 ^ 300 +
      99158086728149774994871727530714432559215750597115 * 10 ^ 250 +
      60107592816507276966811996853172240333449463850970 * 10 ^ 200 +
      84469382257451022006238168602412809595078422420293 * 10 ^ 150 +
      13710332544429502044763724097711455902143465268109 * 10 ^ 100 +
      58177798424259415174188897225202065725957007407175 * 10 ^ 50 +
      56788064504905080603465382424748069786105286340513 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [43, 227, 769] (by decide +kernel))
    inv_19259645381351_mem) inv_19349547795192008783_mem)
    inv_p14303398419711004497_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p28736358940935603005_mem :
    (((287363589409356030057833111168210 * 10 ^ 450 +
      53974807602416766614673678071118593461752251679682 * 10 ^ 400 +
      33195886914045219323284575970000230212714905955142 * 10 ^ 350 +
      35666094251217195231293832852199277899265463449318 * 10 ^ 300 +
      89284488758995608968777234613173693454017314362189 * 10 ^ 250 +
      92026810744012494399833528679637782930483893855664 * 10 ^ 200 +
      78769349328706086371633064475989674210767221847278 * 10 ^ 150 +
      45862947670595110123250742586875231901108863877611 * 10 ^ 100 +
      19731646620885442229723366511839508152641870235345 * 10 ^ 50 +
      86101456752600143396066764025531894693233519727377 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 14173]
    (by decide +kernel)) inv_3886843_mem) inv_2157531989927_mem) inv_22033963808007733_mem)
    inv_p16862761889027995396_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 1013) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p62045709663789221879_mem :
    (((6204570966 * 10 ^ 500 +
      37892218799450248232475135901213170813686682601658 * 10 ^ 450 +
      71713558835159563939827054719933583009839153268058 * 10 ^ 400 +
      35073983386715685939244693949448193660811723547691 * 10 ^ 350 +
      72491263248642369769598571653094687740884005021800 * 10 ^ 300 +
      85878329476148493006138887555919683908742012364057 * 10 ^ 250 +
      40470757267605916076494353712897480083016942707440 * 10 ^ 200 +
      41189672343845260075230246485422459286446976459456 * 10 ^ 150 +
      24057617887287221922653634911382091052006366944762 * 10 ^ 100 +
      36336662519386709928353928278410715687037935110134 * 10 ^ 50 +
      52639414279579772403234706989765392762935741244423 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_12193283_mem) inv_681954407_mem) inv_40180721696263_mem)
    inv_p28736358940935603005_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1001) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p62432279758490519042_mem :
    (((6243227975849051904295737398851607836286 * 10 ^ 500 +
      14817146607320972829384905923940617898394664313599 * 10 ^ 450 +
      76922549587378885857873047876724076307764208951683 * 10 ^ 400 +
      44815284294376014558643233344956912838715110376944 * 10 ^ 350 +
      39527488949094140178429461300637460987889808430017 * 10 ^ 300 +
      99387230399477275897674531874512257469547298652978 * 10 ^ 250 +
      78090611037469857077610786268498726734704699345730 * 10 ^ 200 +
      9458243817224511637603005761632374333286277227651 * 10 ^ 150 +
      93125898370492153570228992355414539788524983102628 * 10 ^ 100 +
      42679583096868161064865775197259440630185410926680 * 10 ^ 50 +
      52746943214018035077331507949349103227459029991743 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [29, 73, 16651] (by decide +kernel)) inv_946286053_mem)
    inv_764996918747216609_mem)
    inv_p62045709663789221879_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1003) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_2029_cofactor_mem :
    ((((2 ^ 2029 + 1) / 3 / 9859234385763783550845491937502017541561 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [17, 19, 10181, 24659] (by decide +kernel))
    inv_36504538019_mem) inv_28625358314921_mem)
    inv_p62432279758490519042_mem
  exact inv_mem_of_iterate_eq_mul (k := 11) (y := 1004) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_2029_mem : ((((2 ^ 2029 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 2029 + 1) / 3 = 961747 * 3019153 * 3395449134841499061528509971 *
    ((2 ^ 2029 + 1) / 3 / 9859234385763783550845491937502017541561)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_961747_mem)
    inv_3019153_mem) inv_3395449134841499061528509971_mem)
    inv_two_pow_2029_cofactor_mem

theorem wild_le_two_thousand_twentynine (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 2029) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 2023 ∨ j = 2029) with h | rfl
  · exact wild_le_two_thousand_twentythree j hj hj7 h
  · exact inv_two_pow_2029_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^2040)`. -/
theorem mem_of_forall_lt_two_pow_2040 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 2040 ≠ 2 ^ 2040 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 2029) (by norm_num)
    wild_le_two_thousand_twentynine hx ?_ ih
  intro hd
  rw [show 2029 + 11 = 2040 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^2040)`. -/
theorem exists_least_not_mem_two_pow_2040 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 2040 = 2 ^ 2040 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_2040 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^2040 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_2040 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 2040 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_2040 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 2040 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
