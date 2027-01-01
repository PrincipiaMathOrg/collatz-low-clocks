import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow132

/-! # The weak 3x + 1 conjecture below `2^150`

Continues `WeakBelowTwoPow132` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`,
`T = shortcutStep`): the multipliers `(2^j + 1) / 3` for `j = 127, 133, 139` are wild, so
`mem_of_forall_lt_of_wild` applies with `J = 139`. Their prime factors below `100000` are wild by
`WildBelowHundredThousand`, `174763` by `inv_174763_mem`, and each other prime factor `q` comes
with `s`, `k`, `y` such that `T^k s = q y`, where `s` is a product of wild numbers. The prime
`(2^127 + 1) / 3` uses an `s` with one prime factor `124536723340151` above `100000`, itself
handled by such an orbit. The orbits were found by a backward search.

* `wild_le_one_hundred_thirtynine`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 139`;
* `mem_of_forall_lt_two_pow_150`: the induction step holds outside the class `-1 (mod 2^150)`;
* `mem_of_lt_two_pow_150`: every positive integer below `2^150 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_150`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^150)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_4506937_mem : ((4506937 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [17, 17, 31, 2683] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 4) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_124536723340151_mem : ((124536723340151 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 13, 193, 223, 6607, 28393]
    (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 10) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_106788290443848295284382097033_mem :
    ((106788290443848295284382097033 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [89, 97, 613, 3701, 8861, 10477, 15299, 21059,
    29147, 46703] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 34) (y := 77) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_51542639524661795300074174250365699_mem :
    ((51542639524661795300074174250365699 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [11, 223, 461, 751, 1021, 1613, 1987, 2003, 4831,
    7159, 8677, 57073, 59771] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 36) (y := 95) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_56713727820156410577229101238628035243_mem :
    ((56713727820156410577229101238628035243 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43, 59, 131, 941, 1657,
    3313, 4349, 7103, 20183, 70393] (by decide +kernel)) inv_124536723340151_mem
  exact inv_mem_of_iterate_eq_mul (k := 30) (y := 337) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_127_mem : ((((2 ^ 127 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 127 + 1) / 3 = 56713727820156410577229101238628035243 by decide +kernel]
  exact inv_56713727820156410577229101238628035243_mem

theorem inv_two_pow_133_mem : ((((2 ^ 133 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 133 + 1) / 3 = [43, 4523].prod * 174763 * 106788290443848295284382097033
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [43,
    4523] (by decide +kernel)) inv_174763_mem) inv_106788290443848295284382097033_mem

theorem inv_two_pow_139_mem : ((((2 ^ 139 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 139 + 1) / 3 = 4506937 * 51542639524661795300074174250365699 by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_4506937_mem) inv_51542639524661795300074174250365699_mem

theorem wild_le_one_hundred_thirtynine (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 139) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 121 ∨ j = 127 ∨ j = 133 ∨ j = 139) with h | rfl | rfl | rfl
  · exact wild_le_one_hundred_twentyone j hj hj7 h
  · exact inv_two_pow_127_mem
  · exact inv_two_pow_133_mem
  · exact inv_two_pow_139_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^150)`. -/
theorem mem_of_forall_lt_two_pow_150 {x : ℕ} (hx : 1 < x)
    (h : x % 1427247692705959881058285969449495136382746624 ≠
      1427247692705959881058285969449495136382746623)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 139) (by norm_num) wild_le_one_hundred_thirtynine hx ?_ ih
  intro hd
  have e : (2 : ℕ) ^ (139 + 11) = 1427247692705959881058285969449495136382746624 := by norm_num
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^150)`. -/
theorem exists_least_not_mem_two_pow_150 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧
      n % 1427247692705959881058285969449495136382746624 =
        1427247692705959881058285969449495136382746623 ∧
      (n : ℚ) ∉ S ∧ ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_150 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^150 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_150 {n : ℕ} (hn : 0 < n)
    (hlt : n < 1427247692705959881058285969449495136382746623) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_150 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
