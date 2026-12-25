import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow186

/-! # The weak 3x + 1 conjecture below `2^204`

Continues `WeakBelowTwoPow186` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`, `T =
shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 181, 187, 193` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 193`. Prime factors below `100000` are wild by
`WildBelowHundredThousand`; each other prime factor `q` comes with `s`, `k`, `y` such that `T^k s =
q y`, where `y < 2^60` and `s` is a product of numbers below `100000` prime to `3` and of larger
primes handled the same way (`inv_mem_of_iterate_eq_mul`). The orbits were found by a backward
search.

* `wild_le_one_hundred_ninetythree`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 193`;
* `mem_of_forall_lt_two_pow_204`: the induction step holds outside the class `-1 (mod 2^204)`;
* `mem_of_lt_two_pow_204`: every positive integer below `2^204 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_204`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^204)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_169843_mem : ((169843 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [739, 4903] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_218249_mem : ((218249 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [83, 1753] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_247343_mem : ((247343 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [23, 33457] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_306913_mem : ((306913 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_218249_mem
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_5458667_mem : ((5458667 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [83] (by decide +kernel))
    inv_306913_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_31675363_mem : ((31675363 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [683]
    (by decide +kernel)) inv_247343_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_35679139_mem : ((35679139 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 5, 5, 17, 509, 821] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 5) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_146360509_mem : ((146360509 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11, 13]
    (by decide +kernel)) inv_5458667_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_102909733_mem : ((102909733 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5] (by decide +kernel))
    inv_146360509_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1871670769_mem : ((1871670769 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [97] (by decide +kernel))
    inv_102909733_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_4043558134489_mem : ((4043558134489 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [7, 23, 31, 37, 97, 509, 5519]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1056018530659_mem : ((1056018530659 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13] (by decide +kernel))
    inv_4043558134489_mem
  exact inv_mem_of_iterate_eq_mul (k := 6) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1149183410831_mem : ((1149183410831 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [19, 109, 34849]
    (by decide +kernel)) inv_169843_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2370190784839_mem : ((2370190784839 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [11] (by decide +kernel))
    inv_1149183410831_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_14407312812307_mem : ((14407312812307 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [193, 1571, 14821, 17099] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_47817839091403_mem : ((47817839091403 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7, 23]
    (by decide +kernel)) inv_1056018530659_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7455099975844049_mem : ((7455099975844049 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1663]
    (by decide +kernel)) inv_47817839091403_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_84069388418650051_mem : ((84069388418650051 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [61, 71, 271, 877, 1553, 70121]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_374662373769805401883_mem : ((374662373769805401883 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [23, 37, 71, 4651]
    (by decide +kernel)) inv_2370190784839_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_934087682234820998579_mem : ((934087682234820998579 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [61, 263, 14369]
    (by decide +kernel)) inv_14407312812307_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_3903272647280292262531_mem : ((3903272647280292262531 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [317, 1367]
    (by decide +kernel)) inv_84069388418650051_mem
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1280761337388845898643_mem : ((1280761337388845898643 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [7] (by decide +kernel))
    inv_3903272647280292262531_mem
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 4) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_17810163630112624579342811733978085990447907_mem :
    ((17810163630112624579342811733978085990447907 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [13, 61, 71, 97, 571,
    14327, 83231, 85223] (by decide +kernel)) inv_374662373769805401883_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 10) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2191165825376888084750157716424579062015865776131_mem :
    ((2191165825376888084750157716424579062015865776131 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [5, 5, 37, 173, 677,
    3559, 10601, 64301, 65843, 82171, 94693] (by decide +kernel)) inv_934087682234820998579_mem
  exact inv_mem_of_iterate_eq_mul (k := 28) (y := 1403) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_181_mem : ((((2 ^ 181 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 181 + 1) / 3 = [1811].prod * 31675363 *
    17810163630112624579342811733978085990447907 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [1811]
    (by decide +kernel)) inv_31675363_mem) inv_17810163630112624579342811733978085990447907_mem

theorem inv_two_pow_187_mem : ((((2 ^ 187 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 187 + 1) / 3 = [683, 43691].prod *
    2191165825376888084750157716424579062015865776131 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [683, 43691]
    (by decide +kernel)) inv_2191165825376888084750157716424579062015865776131_mem

theorem inv_two_pow_193_mem : ((((2 ^ 193 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 193 + 1) / 3 = [6563].prod * 35679139 * 1871670769 * 7455099975844049 *
    1280761337388845898643 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem
    (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [6563] (by decide +kernel))
    inv_35679139_mem) inv_1871670769_mem) inv_7455099975844049_mem) inv_1280761337388845898643_mem

theorem wild_le_one_hundred_ninetythree (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 193) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 175 ∨ j = 181 ∨ j = 187 ∨ j = 193) with h | rfl | rfl | rfl
  · exact wild_le_one_hundred_seventyfive j hj hj7 h
  · exact inv_two_pow_181_mem
  · exact inv_two_pow_187_mem
  · exact inv_two_pow_193_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^204)`. -/
theorem mem_of_forall_lt_two_pow_204 {x : ℕ} (hx : 1 < x)
    (h : x % 25711008708143844408671393477458601640355247900524685364822016 ≠
      25711008708143844408671393477458601640355247900524685364822015)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 193) (by norm_num) wild_le_one_hundred_ninetythree hx ?_
    ih
  intro hd
  have e : (2 : ℕ) ^ (193 + 11) =
      25711008708143844408671393477458601640355247900524685364822016 := by norm_num
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^204)`. -/
theorem exists_least_not_mem_two_pow_204 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧
      n % 25711008708143844408671393477458601640355247900524685364822016 =
        25711008708143844408671393477458601640355247900524685364822015 ∧
      (n : ℚ) ∉ S ∧ ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_204 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^204 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_204 {n : ℕ} (hn : 0 < n)
    (hlt : n <
      25711008708143844408671393477458601640355247900524685364822015) :
    (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_204 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
