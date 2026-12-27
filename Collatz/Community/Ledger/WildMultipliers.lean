import Mathlib
import Collatz.Community.Ledger.SemigroupDescent

/-! # Wild multipliers `(2^j + 1) / 3` and the class `-1 (mod 2^60)`

`T = shortcutStep`, `S` the 3x + 1 semigroup of `ThreeXPlusOneSemigroup`; a positive integer
`m` is wild if `1 / m ∈ S`. Wild integers are forward invariant under `T`, so `m` is wild as soon
as `T^k s = m y` for a wild `s` and some `y ∈ S` (`inv_mem_of_iterate_eq_mul`); every positive
`y ≤ 2^33` lies in `S`.

* `inv_2731_mem`: `2731 = (2^13 + 1) / 3` is wild: `s = 13^2 · 23^2 · 29`, `T s = 2731 · 1424`;
* `inv_174763_mem`: `174763 = (2^19 + 1) / 3` is wild: `s = 11^2 · 13^7 · 43`,
  `T^3 s = 174763 · 6304949`;
* `mem_of_forall_lt_of_wild`: if `(2^j + 1) / 3` is wild for all `j ≡ 1 (mod 6)` with
  `7 ≤ j ≤ J` (`J ≡ 1 (mod 6)`), the induction step of the weak 3x + 1 conjecture holds at
  every `x > 1` with `2^(J + 11) ∤ x + 1` (Applegate–Lagarias, Lemmas 2.1 and 2.3);
* `inv_11184811_mem`, `inv_715827883_mem`: `(2^25 + 1) / 3` and `(2^31 + 1) / 3` are wild
  (`T^63` and `T^107` of products of `7, 11, 13, 23`, resp. `5, 7, 11, 29, 43`);
* `mem_of_forall_lt_two_pow_42`, `exists_least_not_mem_two_pow_42`: with the wild multipliers
  `(2^j + 1) / 3`, `j = 7, 13, 19, 25, 31`, the induction step holds outside the class
  `-1 (mod 2^42)`, so a least positive integer outside `S`, if any, is `≡ -1 (mod 2^42)`;
* `inv_45812984491_mem`: `(2^37 + 1) / 3` is wild (`s = 5 · 2731 · 11184811^2`,
  `T^2 s = 45812984491 · 83896325`);
* `mem_of_forall_lt_two_pow_48`, `exists_least_not_mem_two_pow_48`, `mem_of_lt_two_pow_48`:
  the same outside `-1 (mod 2^48)`; hence every positive integer below `2^48 - 1` lies in `S`;
* `inv_2932031007403_mem`, `inv_187649984473771_mem`: `(2^43 + 1) / 3` and `(2^49 + 1) / 3`
  are wild, through the wild primes `71, 103, 179, 463, 1109`, resp. `151, 401, 3539, 12487,
  51239`;
* `mem_of_forall_lt_two_pow_60`, `mem_of_lt_two_pow_60`: the induction step holds outside
  `-1 (mod 2^60)`, and every positive integer below `2^60 - 1` lies in `S`. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

theorem inv_mem_of_iterate_eq_mul {s k q y : ℕ} (hs : ((s : ℚ))⁻¹ ∈ S)
    (hk : shortcutStep^[k] s = q * y) (hy : (y : ℚ) ∈ S) : ((q : ℚ))⁻¹ ∈ S := by
  have h1 := inv_mem_iterate k s hs
  rw [hk] at h1
  have hyq : (y : ℚ) ≠ 0 := (pos_of_mem hy).ne'
  have e : ((q : ℚ))⁻¹ = (((q * y : ℕ) : ℚ))⁻¹ * (y : ℚ) := by
    rw [Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hyq, mul_one]
  rw [e]
  exact mul_mem h1 hy

theorem inv_2731_mem : ((2731 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs : ((2592629 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((2592629 : ℕ) : ℚ)⁻¹ =
        ((13 : ℕ) : ℚ)⁻¹ ^ 2 * ((23 : ℕ) : ℚ)⁻¹ ^ 2 * ((29 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (pow_mem inv_thirteen_mem 2) (pow_mem inv_twentythree_mem 2))
      inv_twentynine_mem
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1424) hs (by decide +kernel)
    (mem_of_le_two_pow_33 (by norm_num) (by norm_num))

theorem inv_174763_mem : ((174763 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs : ((326480533951 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((326480533951 : ℕ) : ℚ)⁻¹ =
        ((11 : ℕ) : ℚ)⁻¹ ^ 2 * ((13 : ℕ) : ℚ)⁻¹ ^ 7 * ((43 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (pow_mem inv_eleven_mem 2) (pow_mem inv_thirteen_mem 7))
      inv_fortythree_mem
  exact inv_mem_of_iterate_eq_mul (k := 3) (y := 6304949) hs (by decide +kernel)
    (mem_of_le_two_pow_33 (by norm_num) (by norm_num))

theorem inv_11184811_mem : ((11184811 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs : ((1873634460205210703 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((1873634460205210703 : ℕ) : ℚ)⁻¹ =
        ((7 : ℕ) : ℚ)⁻¹ ^ 6 * ((11 : ℕ) : ℚ)⁻¹ ^ 4 * ((13 : ℕ) : ℚ)⁻¹ ^ 2 *
          ((23 : ℕ) : ℚ)⁻¹ ^ 5 := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (mul_mem (pow_mem inv_seven_mem 6) (pow_mem inv_eleven_mem 4))
      (pow_mem inv_thirteen_mem 2)) (pow_mem inv_twentythree_mem 5)
  exact inv_mem_of_iterate_eq_mul (k := 63) (y := 138497) hs (by decide +kernel)
    (mem_of_le_two_pow_33 (by norm_num) (by norm_num))

theorem inv_715827883_mem : ((715827883 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs : ((16383671870041933468809875 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((16383671870041933468809875 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ ^ 3 * ((7 : ℕ) : ℚ)⁻¹ ^ 4 * ((11 : ℕ) : ℚ)⁻¹ ^ 5 *
          ((29 : ℕ) : ℚ)⁻¹ * ((43 : ℕ) : ℚ)⁻¹ ^ 8 := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem inv_five_mem 3) (pow_mem inv_seven_mem 4))
      (pow_mem inv_eleven_mem 5)) inv_twentynine_mem) (pow_mem inv_fortythree_mem 8)
  have hy : ((1993182762971 : ℕ) : ℚ) ∈ S := by
    have e : ((1993182762971 : ℕ) : ℚ) = ((1927 : ℕ) : ℚ) * ((1034344973 : ℕ) : ℚ) := by
      norm_num
    rw [e]
    exact mul_mem (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
  exact inv_mem_of_iterate_eq_mul (k := 107) (y := 1993182762971) hs (by decide +kernel) hy

/-- Applegate–Lagarias, Lemmas 2.1 and 2.3 combined: with the wild multipliers
`(2^j + 1) / 3`, `j ≡ 1 (mod 6)`, `7 ≤ j ≤ J`, the induction step of the weak 3x + 1 conjecture
holds at every `x > 1` with `2^(J + 11) ∤ x + 1`. -/
theorem mem_of_forall_lt_of_wild {x J : ℕ} (hJ : J % 6 = 1)
    (hw : ∀ j : ℕ, j % 6 = 1 → 7 ≤ j → j ≤ J → (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S)
    (hx : 1 < x) (h : ¬2 ^ (J + 11) ∣ x + 1)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  by_cases hc : x % 4096 = 4095
  · obtain ⟨k, u, hu, hk⟩ := exists_two_pow_mul_odd (x + 1) (by omega)
    have h12 : 12 ≤ k := by
      have hd : 2 ^ 12 ∣ 2 ^ k * u := by
        rw [← hk, show (2 : ℕ) ^ 12 = 4096 by norm_num]
        omega
      exact le_of_two_pow_dvd hu hd
    have hkJ : k ≤ J + 10 := by
      by_contra hk'
      push Not at hk'
      apply h
      rw [hk]
      exact (pow_dvd_pow 2 (by omega : J + 11 ≤ k)).trans (dvd_mul_right _ _)
    exact mem_of_wild_two_pow (j := 6 * ((k - 6) / 6) + 1) (e := k - (6 * ((k - 6) / 6) + 1))
      (by omega) (by omega) (by omega) hu
      (by rw [hk, show 6 * ((k - 6) / 6) + 1 + (k - (6 * ((k - 6) / 6) + 1)) = k by omega])
      (hw _ (by omega) (by omega) (by omega)) ih
  · exact mem_of_forall_lt hx hc ih

theorem wild_le_thirtyone (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 31) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j = 7 ∨ j = 13 ∨ j = 19 ∨ j = 25 ∨ j = 31) with
    rfl | rfl | rfl | rfl | rfl
  · rw [show (2 ^ 7 + 1) / 3 = 43 by norm_num]
    exact inv_fortythree_mem
  · rw [show (2 ^ 13 + 1) / 3 = 2731 by norm_num]
    exact inv_2731_mem
  · rw [show (2 ^ 19 + 1) / 3 = 174763 by norm_num]
    exact inv_174763_mem
  · rw [show (2 ^ 25 + 1) / 3 = 11184811 by norm_num]
    exact inv_11184811_mem
  · rw [show (2 ^ 31 + 1) / 3 = 715827883 by norm_num]
    exact inv_715827883_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^42)`. -/
theorem mem_of_forall_lt_two_pow_42 {x : ℕ} (hx : 1 < x) (h : x % 4398046511104 ≠ 4398046511103)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 31) (by norm_num) wild_le_thirtyone hx ?_ ih
  intro hd
  have e : (2 : ℕ) ^ (31 + 11) = 4398046511104 := by norm_num
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if one exists, is `≡ -1 (mod 2^42)`. -/
theorem exists_least_not_mem_two_pow_42 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 4398046511104 = 4398046511103 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_42 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)


theorem inv_45812984491_mem : ((45812984491 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs : ((1708240460478620255 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((1708240460478620255 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ * ((2731 : ℕ) : ℚ)⁻¹ * ((11184811 : ℕ) : ℚ)⁻¹ ^ 2 := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem inv_five_mem inv_2731_mem) (pow_mem inv_11184811_mem 2)
  exact inv_mem_of_iterate_eq_mul (k := 2) (y := 83896325) hs (by decide +kernel)
    (mem_of_le_two_pow_33 (by norm_num) (by norm_num))

theorem wild_le_thirtyseven (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 37) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 31 ∨ j = 37) with h | rfl
  · exact wild_le_thirtyone j hj hj7 h
  · rw [show (2 ^ 37 + 1) / 3 = 45812984491 by norm_num]
    exact inv_45812984491_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^48)`. -/
theorem mem_of_forall_lt_two_pow_48 {x : ℕ} (hx : 1 < x)
    (h : x % 281474976710656 ≠ 281474976710655)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 37) (by norm_num) wild_le_thirtyseven hx ?_ ih
  intro hd
  have e : (2 : ℕ) ^ (37 + 11) = 281474976710656 := by norm_num
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if one exists, is `≡ -1 (mod 2^48)`. -/
theorem exists_least_not_mem_two_pow_48 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧ n % 281474976710656 = 281474976710655 ∧ (n : ℚ) ∉ S ∧
      ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_48 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^48 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_48 {n : ℕ} (hn : 0 < n) (hlt : n < 281474976710655) :
    (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_48 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  omega

/-! ### `j = 43, 49`: certificates through further wild primes

Each auxiliary prime `p` below is `T^k s'` for a product `s'` of elements of `H`. -/

theorem inv_2932031007403_mem : ((2932031007403 : ℕ) : ℚ)⁻¹ ∈ S := by
  have h71 : ((71 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 125) (k := 4) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((125 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ ^ 3 := by
      norm_num
    rw [e]
    exact pow_mem inv_five_mem 3
  have h103 : ((103 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 125) (k := 13) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((125 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ ^ 3 := by
      norm_num
    rw [e]
    exact pow_mem inv_five_mem 3
  have h179 : ((179 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 84035) (k := 39) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((84035 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ * ((7 : ℕ) : ℚ)⁻¹ ^ 5 := by
      norm_num
    rw [e]
    exact mul_mem inv_five_mem (pow_mem inv_seven_mem 5)
  have h463 : ((463 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 31213) (k := 14) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((31213 : ℕ) : ℚ)⁻¹ =
        ((7 : ℕ) : ℚ)⁻¹ ^ 4 * ((13 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (pow_mem inv_seven_mem 4) inv_thirteen_mem
  have h1109 : ((1109 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 875) (k := 6) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((875 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ ^ 3 * ((7 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (pow_mem inv_five_mem 3) inv_seven_mem
  have hs : ((420088854130625 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((420088854130625 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ ^ 4 * ((71 : ℕ) : ℚ)⁻¹ * ((103 : ℕ) : ℚ)⁻¹ * ((179 : ℕ) : ℚ)⁻¹ *
          ((463 : ℕ) : ℚ)⁻¹ * ((1109 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (pow_mem inv_five_mem 4) h71) h103) h179)
        h463) h1109
  exact inv_mem_of_iterate_eq_mul (k := 9) (y := 68) hs (by decide +kernel)
    (mem_of_le_two_pow_33 (by norm_num) (by norm_num))

theorem inv_187649984473771_mem : ((187649984473771 : ℕ) : ℚ)⁻¹ ∈ S := by
  have h151 : ((151 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 847) (k := 12) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((847 : ℕ) : ℚ)⁻¹ =
        ((7 : ℕ) : ℚ)⁻¹ * ((11 : ℕ) : ℚ)⁻¹ ^ 2 := by
      norm_num
    rw [e]
    exact mul_mem inv_seven_mem (pow_mem inv_eleven_mem 2)
  have h401 : ((401 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 89999) (k := 30) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((89999 : ℕ) : ℚ)⁻¹ =
        ((7 : ℕ) : ℚ)⁻¹ * ((13 : ℕ) : ℚ)⁻¹ * ((23 : ℕ) : ℚ)⁻¹ * ((43 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (mul_mem inv_seven_mem inv_thirteen_mem) inv_twentythree_mem)
        inv_fortythree_mem
  have h3539 : ((3539 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 2795) (k := 6) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((2795 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ * ((13 : ℕ) : ℚ)⁻¹ * ((43 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem inv_five_mem inv_thirteen_mem) inv_fortythree_mem
  have h12487 : ((12487 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 175175) (k := 26) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((175175 : ℕ) : ℚ)⁻¹ =
        ((5 : ℕ) : ℚ)⁻¹ ^ 2 * ((7 : ℕ) : ℚ)⁻¹ ^ 2 * ((11 : ℕ) : ℚ)⁻¹ * ((13 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (mul_mem (pow_mem inv_five_mem 2) (pow_mem inv_seven_mem 2))
        inv_eleven_mem) inv_thirteen_mem
  have h51239 : ((51239 : ℕ) : ℚ)⁻¹ ∈ S := by
    refine inv_mem_of_iterate_eq_mul (s := 91091) (k := 4) (y := 1) ?_ (by decide +kernel)
      (mem_of_le_two_pow_33 (by norm_num) (by norm_num))
    have e : ((91091 : ℕ) : ℚ)⁻¹ =
        ((7 : ℕ) : ℚ)⁻¹ ^ 2 * ((11 : ℕ) : ℚ)⁻¹ * ((13 : ℕ) : ℚ)⁻¹ ^ 2 := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (pow_mem inv_seven_mem 2) inv_eleven_mem) (pow_mem inv_thirteen_mem 2)
  have hs : ((6718258644128799173 : ℕ) : ℚ)⁻¹ ∈ S := by
    have e : ((6718258644128799173 : ℕ) : ℚ)⁻¹ =
        ((7 : ℕ) : ℚ)⁻¹ ^ 2 * ((151 : ℕ) : ℚ)⁻¹ * ((401 : ℕ) : ℚ)⁻¹ * ((3539 : ℕ) : ℚ)⁻¹ *
          ((12487 : ℕ) : ℚ)⁻¹ * ((51239 : ℕ) : ℚ)⁻¹ := by
      norm_num
    rw [e]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (pow_mem inv_seven_mem 2) h151) h401) h3539)
        h12487) h51239
  exact inv_mem_of_iterate_eq_mul (k := 14) (y := 59) hs (by decide +kernel)
    (mem_of_le_two_pow_33 (by norm_num) (by norm_num))

theorem wild_le_fortynine (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 49) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 37 ∨ j = 43 ∨ j = 49) with h | rfl | rfl
  · exact wild_le_thirtyseven j hj hj7 h
  · rw [show (2 ^ 43 + 1) / 3 = 2932031007403 by norm_num]
    exact inv_2932031007403_mem
  · rw [show (2 ^ 49 + 1) / 3 = 187649984473771 by norm_num]
    exact inv_187649984473771_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^60)`. -/
theorem mem_of_forall_lt_two_pow_60 {x : ℕ} (hx : 1 < x)
    (h : x % 1152921504606846976 ≠ 1152921504606846975)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 49) (by norm_num) wild_le_fortynine hx ?_ ih
  intro hd
  have e : (2 : ℕ) ^ (49 + 11) = 1152921504606846976 := by norm_num
  rw [e] at hd
  omega

/-- Every positive integer below `2^60 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_60 {n : ℕ} (hn : 0 < n) (hlt : n < 1152921504606846975) :
    (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, h1, _, hm, hall⟩ := exists_least_not_mem ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  have hm60 : m % 1152921504606846976 = 1152921504606846975 := by
    by_contra hc
    exact hm (mem_of_forall_lt_two_pow_60 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc hall)
  omega
end CollatzConjecture.ThreeXPlusOneSemigroup
