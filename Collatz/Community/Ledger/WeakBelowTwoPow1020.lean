import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow1002

/-! # The weak 3x + 1 conjecture below `2^1020`

Continues `WeakBelowTwoPow1002` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 997, 1003, 1009` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 1009`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_thousand_nine`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 1009`;
* `mem_of_forall_lt_two_pow_1020`: the induction step holds outside the class `-1 (mod 2^1020)`;
* `mem_of_lt_two_pow_1020`: every positive integer below `2^1020 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_1020`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^1020)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_108587_mem : ((108587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 6581] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4567621_mem : ((4567621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [29, 83, 40483] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_122347_mem : ((122347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_4567621_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_122887_mem : ((122887 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 89, 263] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_123661_mem : ((123661 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 19, 18691] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_124991_mem : ((124991 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [661, 2017] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_131759_mem : ((131759 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [139, 10111] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_142193_mem : ((142193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 34471] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_155017_mem : ((155017 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 29527] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_161543_mem : ((161543 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [67, 45007] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_239977_mem : ((239977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 151, 163] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1009189_mem : ((1009189 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [157]
    (by decide +kernel)) inv_239977_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_189223_mem : ((189223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1009189_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_197621_mem : ((197621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 29, 59] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_203351_mem : ((203351 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 13, 59, 101] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_206483_mem : ((206483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [43, 22409] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_218657_mem : ((218657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 277, 421] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_246523_mem : ((246523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 8017] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_258413_mem : ((258413 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 98443] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_283079_mem : ((283079 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43] (by decide +kernel))
    inv_122887_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_294947_mem : ((294947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 23, 19541] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_303299_mem : ((303299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_283079_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_369079_mem : ((369079 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 13, 97, 223] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_386437_mem : ((386437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 73607] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_413081_mem : ((413081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 39341] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_418357_mem : ((418357 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 79687] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_422567_mem : ((422567 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 6871] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_469457_mem : ((469457 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 65033] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_514889_mem : ((514889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 49037] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_518953_mem : ((518953 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [179, 27059] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_546353_mem : ((546353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 47, 24799] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11787157_mem : ((11787157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [3329, 4721] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_552523_mem : ((552523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_11787157_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_589531_mem : ((589531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 151, 2803] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_601319_mem : ((601319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [311, 1289] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_601607_mem : ((601607 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [2539, 4423] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_614153_mem : ((614153 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 23, 113, 401] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_619687_mem : ((619687 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [311, 10627] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_635507_mem : ((635507 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [199, 2129] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_659941_mem : ((659941 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 173, 313] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_793621_mem : ((793621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 23, 3539] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_836567_mem : ((836567 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [41, 95219] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8963701_mem : ((8963701 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 37]
    (by decide +kernel)) inv_258413_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_840347_mem : ((840347 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_8963701_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_888623_mem : ((888623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 23, 59, 127] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_895529_mem : ((895529 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [647, 3691] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_897671_mem : ((897671 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [31, 37, 2087] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_962587_mem : ((962587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 17, 4441] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_965131_mem : ((965131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 193, 4243] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_989783_mem : ((989783 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 317, 6661] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1220993_mem : ((1220993 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 13, 1789] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1144681_mem : ((1144681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_1220993_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1350127_mem : ((1350127 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 229, 1123] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1396939_mem : ((1396939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 43, 12601] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1535987_mem : ((1535987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 43, 19051] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1547519_mem : ((1547519 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_589531_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17439349_mem : ((17439349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 1013, 73453] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1634939_mem : ((1634939 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_17439349_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1640059_mem : ((1640059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 149, 5407] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1870327_mem : ((1870327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_1144681_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1983587_mem : ((1983587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 103, 10271] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2205911_mem : ((2205911 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_840347_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2481629_mem : ((2481629 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_601607_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2701007_mem : ((2701007 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [619, 2909] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2921053_mem : ((2921053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 11, 50581] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2942383_mem : ((2942383 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19] (by decide +kernel))
    inv_206483_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3260119_mem : ((3260119 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 103, 12277] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32895977_mem : ((32895977 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 83]
    (by decide +kernel)) inv_168143_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3524569_mem : ((3524569 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_32895977_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16485107_mem : ((16485107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_2481629_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3532523_mem : ((3532523 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_16485107_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19324549_mem : ((19324549 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 29, 13669] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3623353_mem : ((3623353 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_19324549_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3702893_mem : ((3702893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_897671_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4057589_mem : ((4057589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_386437_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4665049_mem : ((4665049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 157, 22639] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5198441_mem : ((5198441 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [47] (by decide +kernel))
    inv_294947_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7001681_mem : ((7001681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [3469, 9419] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5251261_mem : ((5251261 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_7001681_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5489971_mem : ((5489971 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7]
    (by decide +kernel)) inv_836567_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5570827_mem : ((5570827 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_2701007_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5736707_mem : ((5736707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_546353_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66170677_mem : ((66170677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 139]
    (by decide +kernel)) inv_888623_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6203501_mem : ((6203501 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_66170677_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6404719_mem : ((6404719 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43]
    (by decide +kernel)) inv_635507_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6862199_mem : ((6862199 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_6404719_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6902011_mem : ((6902011 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [97, 94873] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6929381_mem : ((6929381 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_659941_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7205587_mem : ((7205587 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_5489971_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9097169_mem : ((9097169 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [347, 69911] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9723419_mem : ((9723419 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [67, 719, 2153] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_9747077_mem : ((9747077 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_5198441_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_10417949_mem : ((10417949 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_9723419_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13690823_mem : ((13690823 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [19, 563, 3413] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18990143_mem : ((18990143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 41]
    (by decide +kernel)) inv_197621_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59775593_mem : ((59775593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [47, 53, 89, 719] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_112079237_mem : ((112079237 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_59775593_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_21014857_mem : ((21014857 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_112079237_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22484107_mem : ((22484107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 47, 91121] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24561707_mem : ((24561707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 31]
    (by decide +kernel)) inv_422567_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_230146681_mem : ((230146681 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [59, 83, 163, 6151] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24658573_mem : ((24658573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_230146681_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27557081_mem : ((27557081 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2377]
    (by decide +kernel)) inv_123661_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_134788327_mem : ((134788327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 4231, 59467] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28883213_mem : ((28883213 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_134788327_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30891083_mem : ((30891083 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [4561, 18061] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_32611003_mem : ((32611003 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2803]
    (by decide +kernel)) inv_108587_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_34689181_mem : ((34689181 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [107, 139, 49757] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_225808741_mem : ((225808741 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [223]
    (by decide +kernel)) inv_1350127_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_42339139_mem : ((42339139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_225808741_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_236059429_mem : ((236059429 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17]
    (by decide +kernel)) inv_3702893_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_44261143_mem : ((44261143 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_236059429_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_916000717_mem : ((916000717 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 43]
    (by decide +kernel)) inv_4057589_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_49071467_mem : ((49071467 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_916000717_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_54609917_mem : ((54609917 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 47]
    (by decide +kernel)) inv_619687_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_55110641_mem : ((55110641 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [83, 757, 2339] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_59586073_mem : ((59586073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [89, 103, 34667] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_66516293_mem : ((66516293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 19, 66683] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_72252541_mem : ((72252541 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 7, 11, 11, 19, 4789] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84451831_mem : ((84451831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13]
    (by decide +kernel)) inv_6929381_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84567761_mem : ((84567761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [349]
    (by decide +kernel)) inv_161543_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_91969573_mem : ((91969573 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 137, 81371] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_95341087_mem : ((95341087 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 13]
    (by decide +kernel)) inv_1396939_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_98931713_mem : ((98931713 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29] (by decide +kernel))
    inv_9097169_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_193808893_mem : ((193808893 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [359, 601, 19163] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_517793581_mem : ((517793581 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [73, 2543, 3719] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_194172593_mem : ((194172593 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_517793581_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_205771103_mem : ((205771103 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 967, 41269] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_222226009_mem : ((222226009 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2833]
    (by decide +kernel)) inv_418357_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_425396957_mem : ((425396957 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 109]
    (by decide +kernel)) inv_189223_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_227891227_mem : ((227891227 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_425396957_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_416150897_mem : ((416150897 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 29]
    (by decide +kernel)) inv_3524569_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_515196349_mem : ((515196349 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 31]
    (by decide +kernel)) inv_4665049_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_579169067_mem : ((579169067 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 7, 31]
    (by decide +kernel)) inv_203351_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_684275401_mem : ((684275401 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37] (by decide +kernel))
    inv_24658573_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8319836849_mem : ((8319836849 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37, 4217]
    (by decide +kernel)) inv_142193_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_891411091_mem : ((891411091 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_8319836849_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_989452153_mem : ((989452153 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 109, 139, 49757] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1169977057_mem : ((1169977057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_891411091_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1217922053_mem : ((1217922053 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 53]
    (by decide +kernel)) inv_5570827_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1344295499_mem : ((1344295499 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 7253, 70607] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1656364097_mem : ((1656364097 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_1344295499_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1242273073_mem : ((1242273073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_1656364097_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1399971073_mem : ((1399971073 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 2141]
    (by decide +kernel)) inv_469457_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1543647037_mem : ((1543647037 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [29, 109]
    (by decide +kernel)) inv_10417949_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1868496761_mem : ((1868496761 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [59] (by decide +kernel))
    inv_84451831_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1970214403_mem : ((1970214403 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [101]
    (by decide +kernel)) inv_416150897_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2328910141_mem : ((2328910141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [857]
    (by decide +kernel)) inv_3623353_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30561827141_mem : ((30561827141 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 19, 3673]
    (by decide +kernel)) inv_1634939_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5730342589_mem : ((5730342589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_30561827141_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6030193033_mem : ((6030193033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 22699]
    (by decide +kernel)) inv_1983587_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12143880293_mem : ((12143880293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [593]
    (by decide +kernel)) inv_54609917_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6505650157_mem : ((6505650157 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_12143880293_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7135842793_mem : ((7135842793 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7]
    (by decide +kernel)) inv_194172593_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7664502121_mem : ((7664502121 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 1303]
    (by decide +kernel)) inv_369079_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7879305047_mem : ((7879305047 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 19, 41, 151, 1429] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8169837791_mem : ((8169837791 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [887]
    (by decide +kernel)) inv_24561707_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8372819057_mem : ((8372819057 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 7, 13]
    (by decide +kernel)) inv_49071467_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11949547483_mem : ((11949547483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [839]
    (by decide +kernel)) inv_18990143_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12254756687_mem : ((12254756687 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_8169837791_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12803086589_mem : ((12803086589 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_11949547483_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_22538605913_mem : ((22538605913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 29, 29, 233, 22307] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_23472496909_mem : ((23472496909 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 1009]
    (by decide +kernel)) inv_6203501_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_27573455281_mem : ((27573455281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [617]
    (by decide +kernel)) inv_59586073_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37404237319_mem : ((37404237319 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 251]
    (by decide +kernel)) inv_72252541_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_41366351497_mem : ((41366351497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_7879305047_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_104034306707_mem : ((104034306707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 7753]
    (by decide +kernel)) inv_2921053_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_127309869451_mem : ((127309869451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 97]
    (by decide +kernel)) inv_1399971073_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_140888763469_mem : ((140888763469 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 31, 431, 3701, 6257] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_246310934621_mem : ((246310934621 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [251, 42257, 61927] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_247634814743_mem : ((247634814743 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 23, 2801]
    (by decide +kernel)) inv_1640059_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_284923092973_mem : ((284923092973 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31] (by decide +kernel))
    inv_12254756687_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2264807744461_mem : ((2264807744461 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [73] (by decide +kernel))
    inv_41366351497_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_849302904173_mem : ((849302904173 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_2264807744461_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1028471941691_mem : ((1028471941691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [277, 383, 457, 98993] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1502102033293_mem : ((1502102033293 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 229, 613]
    (by decide +kernel)) inv_32611003_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1601887707869_mem : ((1601887707869 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23] (by decide +kernel))
    inv_247634814743_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1658018688059_mem : ((1658018688059 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [383, 3541]
    (by decide +kernel)) inv_3260119_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6428270750281_mem : ((6428270750281 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 17, 173, 7687]
    (by decide +kernel)) inv_303299_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11095155882673_mem : ((11095155882673 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [2521]
    (by decide +kernel)) inv_23472496909_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_18484946594857_mem : ((18484946594857 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 61]
    (by decide +kernel)) inv_1028471941691_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11264264331241_mem : ((11264264331241 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_18484946594857_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11659075143413_mem : ((11659075143413 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [4357]
    (by decide +kernel)) inv_7135842793_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_12053007656777_mem : ((12053007656777 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_6428270750281_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13096032858109_mem : ((13096032858109 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [41, 2081]
    (by decide +kernel)) inv_5730342589_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17670077710559_mem : ((17670077710559 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 269, 2833]
    (by decide +kernel)) inv_22484107_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_19243160984011_mem : ((19243160984011 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [37] (by decide +kernel))
    inv_11095155882673_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24152991125327_mem : ((24152991125327 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [113, 137, 1061]
    (by decide +kernel)) inv_6862199_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_28846598242901_mem : ((28846598242901 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [3413]
    (by decide +kernel)) inv_22538605913_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_236915547492947_mem : ((236915547492947 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5, 7] (by decide +kernel)) inv_124991_mem) inv_28883213_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_285039322075663_mem : ((285039322075663 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [79] (by decide +kernel))
    inv_19243160984011_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_329606419160101_mem : ((329606419160101 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 39937]
    (by decide +kernel)) inv_579169067_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1016167019281891_mem : ((1016167019281891 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 23, 71, 27299]
    (by decide +kernel)) inv_1870327_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5711942290073161_mem : ((5711942290073161 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 17, 61, 71]
    (by decide +kernel)) inv_127309869451_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8183454739702637_mem : ((8183454739702637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 13, 19]
    (by decide +kernel)) inv_17670077710559_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8650600421251303_mem : ((8650600421251303 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [71, 24971]
    (by decide +kernel)) inv_6505650157_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26009948088880423_mem : ((26009948088880423 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [131] (by decide +kernel)) inv_1547519_mem) inv_684275401_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26934265002320623_mem : ((26934265002320623 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [881, 34841]
    (by decide +kernel)) inv_1169977057_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_204751438562568497_mem : ((204751438562568497 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5] (by decide +kernel)) inv_155017_mem) inv_140888763469_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_95977236826203983_mem : ((95977236826203983 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_204751438562568497_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6808712611685612363_mem : ((6808712611685612363 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 11, 829, 2543, 45751]
    (by decide +kernel)) inv_13690823_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_13587143666774806223_mem : ((13587143666774806223 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_122347_mem) inv_236915547492947_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_24384216731157449431_mem : ((24384216731157449431 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 271]
    (by decide +kernel)) inv_95977236826203983_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_37510328194367173177_mem : ((37510328194367173177 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel)) inv_246523_mem) inv_2205911_mem)
    inv_91969573_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_40570044325904079919_mem : ((40570044325904079919 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 7, 13, 571, 2477,
    4759] (by decide +kernel)) inv_3532523_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_388339069962579950411_mem : ((388339069962579950411 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 65927]
    (by decide +kernel)) inv_5711942290073161_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_903225268706890977437_mem : ((903225268706890977437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 11, 13, 163] (by decide +kernel)) inv_552523_mem) inv_37404237319_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1592115462556373199299_mem : ((1592115462556373199299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [7, 151, 15473] (by decide +kernel)) inv_131759_mem) inv_1970214403_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2749865243503221677437_mem : ((2749865243503221677437 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [331] (by decide +kernel)) inv_1535987_mem) inv_28846598242901_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3708656524329845471987_mem : ((3708656524329845471987 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5] (by decide +kernel)) inv_2328910141_mem) inv_849302904173_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5447935885677451507813_mem : ((5447935885677451507813 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [421] (by decide +kernel)) inv_601319_mem)
    inv_6902011_mem) inv_66516293_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7001923628131710023957_mem : ((7001923628131710023957 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 7] (by decide +kernel)) inv_44261143_mem) inv_12053007656777_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_78273081882612359751361_mem : ((78273081882612359751361 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [17] (by decide +kernel)) inv_5251261_mem) inv_8183454739702637_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_105359997310926784544159_mem : ((105359997310926784544159 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 23, 6781, 9629]
    (by decide +kernel)) inv_13096032858109_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_998972131044890851502831_mem : ((998972131044890851502831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_27573455281_mem) inv_24152991125327_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_214065456652476611036321_mem : ((214065456652476611036321 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [] (by decide +kernel))
    inv_998972131044890851502831_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_358365764682319309429193_mem : ((358365764682319309429193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 5, 179] (by decide +kernel)) inv_515196349_mem) inv_1658018688059_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_442057943448701906985613_mem : ((442057943448701906985613 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 14639] (by decide +kernel)) inv_9747077_mem) inv_1502102033293_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_493317911907808318334677_mem : ((493317911907808318334677 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 31, 3433]
    (by decide +kernel)) inv_40570044325904079919_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_513772235691022890851839_mem : ((513772235691022890851839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [11, 17, 181, 313] (by decide +kernel)) inv_30891083_mem) inv_8372819057_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_880861821933998472452063_mem : ((880861821933998472452063 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [5, 14831] (by decide +kernel)) inv_1217922053_mem) inv_104034306707_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1790496748064757729312383_mem : ((1790496748064757729312383 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61] (by decide +kernel))
    inv_78273081882612359751361_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2194432643484731135258803_mem : ((2194432643484731135258803 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7351]
    (by decide +kernel)) inv_1592115462556373199299_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_171446381687273617513429637_mem : ((171446381687273617513429637 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [17, 43, 3413, 5881] (by decide +kernel)) inv_55110641_mem) inv_989452153_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1110048784910146529078746450039_mem :
    ((1110048784910146529078746450039 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [6977, 12511] (by decide +kernel)) inv_205771103_mem) inv_329606419160101_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_100712605100953917114235305680499043_mem :
    ((100712605100953917114235305680499043 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [227, 563, 42929] (by decide +kernel)) inv_7205587_mem) inv_13587143666774806223_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_16526560824797409221256835279773591084889_mem :
    ((16526560824797409221256835279773591084889 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 43759]
    (by decide +kernel)) inv_100712605100953917114235305680499043_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_374182006643725503374543500204643582234583011689_mem :
    ((374182006643725503374543500204643582234583011689 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [13, 71, 2957, 7789] (by decide +kernel)) inv_84567761_mem)
    inv_1110048784910146529078746450039_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_111359511860475029142603220190966041641222001619863451_mem :
    ((111359511860475029142603220190966041641222001619863451 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand
    [] (by decide +kernel)) inv_793621_mem)
    inv_374182006643725503374543500204643582234583011689_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_30152959693661757338777059174172191652838700425533099891121399877577299_mem :
    ((30152959693661757338777059174172191652838700425533099891121399877577299 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [1871] (by decide +kernel)) inv_413081_mem)
    inv_1868496761_mem) inv_111359511860475029142603220190966041641222001619863451_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p77094032800823551551_mem :
    ((77094032800823551551988061726078561874888735913623576310495591482981842223982823389
      : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [31,
    2237] (by decide +kernel)) inv_95341087_mem) inv_98931713_mem) inv_1016167019281891_mem)
    inv_493317911907808318334677_mem) inv_2194432643484731135258803_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p38117971758081035171_mem :
    (((38117971758081035171777 * 10 ^ 100 +
      97580460819782016042145899823032002710509314345121 * 10 ^ 50 +
      42007803116923196870432207065626562644202011815753 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [61, 1367] (by decide +kernel)) inv_965131_mem)
    inv_2942383_mem) inv_5736707_mem) inv_1543647037_mem) inv_37510328194367173177_mem)
    inv_30152959693661757338777059174172191652838700425533099891121399877577299_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p11066813748437961565_mem :
    (((11066813748437961565574281956962035 * 10 ^ 100 +
      30889574565250848516159124512287513003652168413625 * 10 ^ 50 +
      6836550654324628485313436989089145316079515354887 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [269, 499] (by decide +kernel))
    inv_222226009_mem) inv_8650600421251303_mem) inv_3708656524329845471987_mem)
    inv_p77094032800823551551_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p11781224614489108612_mem :
    (((1178122461448910861201994778340742759939 * 10 ^ 100 +
      80819309461495412985245177960916441145694031399363 * 10 ^ 50 +
      20062351762243409346974564674267617396988081214111 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_518953_mem) inv_6030193033_mem) inv_285039322075663_mem) inv_105359997310926784544159_mem)
    inv_214065456652476611036321_mem) inv_358365764682319309429193_mem)
    inv_16526560824797409221256835279773591084889_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p18603227453865595827_mem :
    (((18603227453865595827376 * 10 ^ 150 +
      7439218915679296642860168728670822287019537903162 * 10 ^ 100 +
      50161850300240163479111498656601987236303683866105 * 10 ^ 50 +
      16970365297768864235477318072448430735968283044229 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_11264264331241_mem) inv_11659075143413_mem) inv_880861821933998472452063_mem)
    inv_p38117971758081035171_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p19222916036434757275_mem :
    (((1922291 * 10 ^ 200 +
      60364347572751311810912685052348320657849881027208 * 10 ^ 150 +
      39446604989280129746827117400018635252259659361435 * 10 ^ 100 +
      21964416389756433121100503823167914830075396124818 * 10 ^ 50 +
      86347554294650077131482974746992692040260197012991 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7]
    (by decide +kernel)) inv_895529_mem) inv_6808712611685612363_mem)
    inv_7001923628131710023957_mem) inv_171446381687273617513429637_mem)
    inv_p11066813748437961565_mem
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p58410979746281559685_mem :
    (((5841097974628155968531738 * 10 ^ 200 +
      98459470746583632997597512513095948345998211633252 * 10 ^ 150 +
      33566910792175042156594516074471275028035546130706 * 10 ^ 100 +
      44117524145263031248964056151143952187412411723968 * 10 ^ 50 +
      62147617442640571511077999564516895189457644818643 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_218657_mem) inv_34689181_mem) inv_193808893_mem) inv_26934265002320623_mem)
    inv_442057943448701906985613_mem) inv_1790496748064757729312383_mem)
    inv_p11781224614489108612_mem
  exact inv_mem_of_iterate_eq_mul (k := 7) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_p43121705292481497935_mem :
    (((431217052924814979357900257 * 10 ^ 200 +
      21429864530060644327822140174658706000431336744142 * 10 ^ 150 +
      81558940489618410871576947097377750573638895121923 * 10 ^ 100 +
      86739175424187487306926829228326756930948522345528 * 10 ^ 50 +
      4001691116559649432986036166289662695294357949543 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 7, 7,
    269, 7577] (by decide +kernel)) inv_42339139_mem) inv_7664502121_mem) inv_12803086589_mem)
    inv_5447935885677451507813_mem)
    inv_p18603227453865595827_mem
  exact inv_mem_of_iterate_eq_mul (k := 12) (y := 5) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1003_cofactor_mem :
    ((((2 ^ 1003 + 1) / 3 / 176427757296205830280509468481 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 11,
    60127] (by decide +kernel)) inv_284923092973_mem) inv_1601887707869_mem)
    inv_26009948088880423_mem) inv_388339069962579950411_mem)
    inv_p19222916036434757275_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 19) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_997_cofactor_mem : ((((2 ^ 997 + 1) / 3 / 16924263967393 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [17, 29]
    (by decide +kernel)) inv_227891227_mem) inv_246310934621_mem) inv_24384216731157449431_mem)
    inv_2749865243503221677437_mem)
    inv_p58410979746281559685_mem
  exact inv_mem_of_iterate_eq_mul (k := 8) (y := 13) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_1009_cofactor_mem : ((((2 ^ 1009 + 1) / 3 / 962587 : ℕ) : ℚ))⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [61, 34963] (by decide +kernel)) inv_514889_mem)
    inv_989783_mem) inv_1242273073_mem) inv_903225268706890977437_mem)
    inv_513772235691022890851839_mem)
    inv_p43121705292481497935_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_997_mem : ((((2 ^ 997 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 997 + 1) / 3 = 614153 * 27557081 *
    ((2 ^ 997 + 1) / 3 / 16924263967393)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_614153_mem) inv_27557081_mem)
    inv_two_pow_997_cofactor_mem

theorem inv_two_pow_1003_mem : ((((2 ^ 1003 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1003 + 1) / 3 = [2833, 37171, 43691].prod * 21014857 * 1824726041 *
    ((2 ^ 1003 + 1) / 3 / 176427757296205830280509468481)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_prod_mem_of_lt_hundred_thousand [2833, 37171, 43691] (by decide +kernel))
    inv_21014857_mem) inv_1824726041_mem)
    inv_two_pow_1003_cofactor_mem

theorem inv_two_pow_1009_mem : ((((2 ^ 1009 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 1009 + 1) / 3 = 962587 *
    ((2 ^ 1009 + 1) / 3 / 962587)
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_962587_mem)
    inv_two_pow_1009_cofactor_mem

theorem wild_le_one_thousand_nine (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 1009) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 991 ∨ j = 997 ∨ j = 1003 ∨ j = 1009) with h | rfl | rfl | rfl
  · exact wild_le_nine_hundred_ninetyone j hj hj7 h
  · exact inv_two_pow_997_mem
  · exact inv_two_pow_1003_mem
  · exact inv_two_pow_1009_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^1020)`. -/
theorem mem_of_forall_lt_two_pow_1020 {x : ℕ} (hx : 1 < x) (h : x % 2 ^ 1020 ≠ 2 ^ 1020 - 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 1009) (by norm_num) wild_le_one_thousand_nine hx ?_
    ih
  intro hd
  rw [show 1009 + 11 = 1020 from rfl] at hd
  exact h (mod_eq_pred_of_dvd_succ (by positivity) hd)

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^1020)`. -/
theorem exists_least_not_mem_two_pow_1020 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 2 ^ 1020 = 2 ^ 1020 - 1 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_1020 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^1020 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_1020 {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 1020 - 1) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_1020 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  generalize (2 : ℕ) ^ 1020 = P at hm hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hm
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
