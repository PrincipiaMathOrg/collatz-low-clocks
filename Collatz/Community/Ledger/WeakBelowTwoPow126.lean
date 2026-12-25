import Mathlib
import Collatz.Community.Ledger.WildBelowTenThousand

/-! # The weak 3x + 1 conjecture below `2^126`

`S` is the 3x + 1 semigroup of `ThreeXPlusOneSemigroup`; `m` is *wild* if `1 / m ∈ S`.
`mem_of_forall_lt_of_wild` (`WildMultipliers`) proves the induction step of the weak 3x + 1
conjecture at `x` with `2^(J + 11) ∤ x + 1` once the multipliers `(2^j + 1) / 3`,
`j ≡ 1 (mod 6)`, `7 ≤ j ≤ J`, are wild; there this was done up to `J = 49`. Here it is done up to
`J = 115`, using that every `m < 10000` with `3 ∤ m` is wild (`WildBelowTenThousand`).

Each `(2^j + 1) / 3` is factored. Factors below `10000` are wild by `inv_mem_of_lt_ten_thousand`.
For each larger prime factor `q` there is `s` whose prime factors are all below `10000` and prime
to `3`, and `k`, `y` with `T^k s = q y` (`T = shortcutStep`); then `q` is wild by
`inv_mem_of_iterate_eq_mul` (for example `T^40 s = 48912491` with
`s = 5 · 7 · 607 · 739 · 991 · 2503 · 5683`, which handles `j = 55`, as
`(2^55 + 1) / 3 = 11² · 683 · 2971 · 48912491`). These orbits were found by a backward search.

* `wild_le_one_hundred_fifteen`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 115`;
* `mem_of_forall_lt_two_pow_126`: the induction step holds outside the class `-1 (mod 2^126)`;
* `mem_of_lt_two_pow_126`: every positive integer below `2^126 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_126`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^126)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

/-- A product of positive factors below `10000`, prime to `3`, is wild. -/
theorem inv_prod_mem_of_lt (l : List ℕ)
    (h : l.all (fun f => decide (0 < f) && decide (f < 10000) && f % 3 != 0) = true) :
    (((l.prod : ℕ) : ℚ))⁻¹ ∈ S := by
  refine inv_prod_mem l fun f hf => ?_
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  have := h f hf
  exact inv_mem_of_lt_ten_thousand (by omega) (by omega) (by omega)

theorem inv_mul_mem_of_inv_mem {a b : ℕ} (ha : ((a : ℚ))⁻¹ ∈ S) (hb : ((b : ℚ))⁻¹ ∈ S) :
    (((a * b : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [Nat.cast_mul, mul_inv]
  exact mul_mem ha hb

theorem inv_31817_mem : ((31817 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [47, 557, 709, 1123, 9209] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 42) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_43691_mem : ((43691 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [229, 317, 347, 1117, 1171] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 39) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_224771_mem : ((224771 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 47, 61, 191, 853, 5741] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 29) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1210483_mem : ((1210483 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [17, 47, 113, 673, 5147, 9851] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 36) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2796203_mem : ((2796203 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [601, 907, 1879, 6373, 7753] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 42) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_7327657_mem : ((7327657 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 59, 313, 859, 1907, 6089] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 38) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_48912491_mem : ((48912491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 7, 607, 739, 991, 2503, 5683] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 40) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_104124649_mem : ((104124649 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 31, 197, 1049, 1213, 2617, 3089] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 41) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1884103651_mem : ((1884103651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 5, 11, 67, 2357, 2707, 7607, 9533] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 40) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_25829691707_mem : ((25829691707 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [29, 127, 223, 1409, 5167, 6703] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 38) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_415141630193_mem : ((415141630193 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [7, 7, 23, 29, 227, 887, 1381, 4909, 8317] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 44) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_6713103182899_mem : ((6713103182899 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [11, 13, 41, 103, 157, 599, 6203, 6571] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 39) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_345767385170491_mem : ((345767385170491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [7, 13, 79, 269, 523, 661, 1123, 1489, 1579, 2659]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 40) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_768614336404564651_mem : ((768614336404564651 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [7, 13, 23, 41, 61, 383, 2671, 4243, 4423, 9377]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 44) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1100876018364883721_mem : ((1100876018364883721 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [11, 17, 17, 421, 421, 1373, 2693, 3463, 6577] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 36) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_1795918038741070627_mem : ((1795918038741070627 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 5, 7, 13, 13, 19, 19, 53, 331, 887, 1609, 2011]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 32) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_8142767081771726171_mem : ((8142767081771726171 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 11, 11, 23, 157, 487, 919, 1481, 1613, 3343]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 21) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_26831423036065352611_mem : ((26831423036065352611 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [5, 7, 19, 19, 43, 59, 71, 89, 379, 787, 1493, 2437, 8081]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 44) (y := 2) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_201487636602438195784363_mem : ((201487636602438195784363 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [101, 463, 1091, 1279, 1549, 2131, 4421, 5843, 6563]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 21) (y := 7) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_2077756847362348863128179_mem : ((2077756847362348863128179 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt [11, 127, 199, 367, 389, 401, 479, 1531, 2707, 3919, 5449, 5849]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 41) (y := 17) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_55_mem : ((((2 ^ 55 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 55 + 1) / 3 = [11, 11, 683, 2971].prod * 48912491 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt [11, 11, 683, 2971] (by decide +kernel))
    inv_48912491_mem

theorem inv_two_pow_61_mem : ((((2 ^ 61 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 61 + 1) / 3 = 768614336404564651 by decide +kernel]
  exact inv_768614336404564651_mem

theorem inv_two_pow_67_mem : ((((2 ^ 67 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 67 + 1) / 3 = 7327657 * 6713103182899 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_7327657_mem) inv_6713103182899_mem

theorem inv_two_pow_73_mem : ((((2 ^ 73 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 73 + 1) / 3 = [1753].prod * 1795918038741070627 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt [1753] (by decide +kernel))
    inv_1795918038741070627_mem

theorem inv_two_pow_79_mem : ((((2 ^ 79 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 79 + 1) / 3 = 201487636602438195784363 by decide +kernel]
  exact inv_201487636602438195784363_mem

theorem inv_two_pow_85_mem : ((((2 ^ 85 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 85 + 1) / 3 = [11].prod * 43691 * 26831423036065352611 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt [11]
    (by decide +kernel)) inv_43691_mem) inv_26831423036065352611_mem

theorem inv_two_pow_91_mem : ((((2 ^ 91 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 91 + 1) / 3 = [43, 2731].prod * 224771 * 1210483 * 25829691707 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt
    [43, 2731] (by decide +kernel)) inv_224771_mem) inv_1210483_mem) inv_25829691707_mem

theorem inv_two_pow_97_mem : ((((2 ^ 97 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 97 + 1) / 3 = [971, 1553].prod * 31817 * 1100876018364883721 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt [971, 1553]
    (by decide +kernel)) inv_31817_mem) inv_1100876018364883721_mem

theorem inv_two_pow_103_mem : ((((2 ^ 103 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 103 + 1) / 3 = 415141630193 * 8142767081771726171 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_415141630193_mem) inv_8142767081771726171_mem

theorem inv_two_pow_109_mem : ((((2 ^ 109 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 109 + 1) / 3 = 104124649 * 2077756847362348863128179 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_104124649_mem) inv_2077756847362348863128179_mem

theorem inv_two_pow_115_mem : ((((2 ^ 115 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 115 + 1) / 3 = [11, 691].prod * 2796203 * 1884103651 * 345767385170491
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt
    [11, 691] (by decide +kernel)) inv_2796203_mem) inv_1884103651_mem) inv_345767385170491_mem

theorem wild_le_one_hundred_fifteen (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 115) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 49 ∨ j = 55 ∨ j = 61 ∨ j = 67 ∨ j = 73 ∨ j = 79 ∨ j = 85 ∨ j = 91 ∨ j =
    97 ∨ j = 103 ∨ j = 109 ∨ j = 115) with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact wild_le_fortynine j hj hj7 h
  · exact inv_two_pow_55_mem
  · exact inv_two_pow_61_mem
  · exact inv_two_pow_67_mem
  · exact inv_two_pow_73_mem
  · exact inv_two_pow_79_mem
  · exact inv_two_pow_85_mem
  · exact inv_two_pow_91_mem
  · exact inv_two_pow_97_mem
  · exact inv_two_pow_103_mem
  · exact inv_two_pow_109_mem
  · exact inv_two_pow_115_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^126)`. -/
theorem mem_of_forall_lt_two_pow_126 {x : ℕ} (hx : 1 < x)
    (h : x % 85070591730234615865843651857942052864 ≠ 85070591730234615865843651857942052863)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 115) (by norm_num) wild_le_one_hundred_fifteen hx ?_ ih
  intro hd
  have e : (2 : ℕ) ^ (115 + 11) = 85070591730234615865843651857942052864 := by norm_num
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^126)`. -/
theorem exists_least_not_mem_two_pow_126 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧
      n % 85070591730234615865843651857942052864 = 85070591730234615865843651857942052863 ∧
      (n : ℚ) ∉ S ∧ ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_126 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^126 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_126 {n : ℕ} (hn : 0 < n)
    (hlt : n < 85070591730234615865843651857942052863) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_126 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
