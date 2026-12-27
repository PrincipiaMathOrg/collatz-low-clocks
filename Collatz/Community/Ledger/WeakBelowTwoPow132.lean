import Mathlib
import Collatz.Community.Ledger.WeakBelowTwoPow126
import Collatz.Community.Ledger.WildBelowHundredThousand

/-! # The weak 3x + 1 conjecture below `2^132`

Continues `WeakBelowTwoPow126` (`S` the 3x + 1 semigroup, `m` wild if `1 / m ∈ S`): the multiplier
`(2^121 + 1) / 3 = 683 · 117371 · 11054184582797800455736061107` is wild, so
`mem_of_forall_lt_of_wild` applies with `J = 121`. The factor base is now every `m < 100000`
with `3 ∤ m` (`WildBelowHundredThousand`): `117371 = T (13² · 463)` and
`T^33 s = 293 · 11054184582797800455736061107` for an `s` whose prime factors are below `100000`
(`T = shortcutStep`; the orbit was found by a backward search).

* `wild_le_one_hundred_twentyone`: `(2^j + 1) / 3` is wild for `j ≡ 1 (mod 6)`, `7 ≤ j ≤ 121`;
* `mem_of_forall_lt_two_pow_132`: the induction step holds outside the class `-1 (mod 2^132)`;
* `mem_of_lt_two_pow_132`: every positive integer below `2^132 - 1` lies in `S`;
* `exists_least_not_mem_two_pow_132`: a least positive integer outside `S`, if any, is
  `≡ -1 (mod 2^132)`.

Membership in `S` allows products that are not trajectories, so nothing here bears on the open
steps of the 3x + 1 conjecture. -/

namespace CollatzConjecture.ThreeXPlusOneSemigroup

open CollatzConjecture

/-- A product of positive factors below `100000`, prime to `3`, is wild. -/
theorem inv_prod_mem_of_lt_hundred_thousand (l : List ℕ)
    (h : l.all (fun f => decide (0 < f) && decide (f < 100000) && f % 3 != 0) = true) :
    (((l.prod : ℕ) : ℚ))⁻¹ ∈ S := by
  refine inv_prod_mem l fun f hf => ?_
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  have := h f hf
  exact inv_mem_of_lt_hundred_thousand (by omega) (by omega) (by omega)

theorem inv_117371_mem : ((117371 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [13, 13, 463] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 1) (y := 1) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_11054184582797800455736061107_mem :
    ((11054184582797800455736061107 : ℕ) : ℚ)⁻¹ ∈ S := by
  have hs := inv_prod_mem_of_lt_hundred_thousand [5, 11, 17, 61, 461, 1009, 1979, 5237, 10771,
    23321, 72613, 93949] (by decide +kernel)
  exact inv_mem_of_iterate_eq_mul (k := 33) (y := 293) hs (by decide +kernel)
    (mem_of_lt_two_pow_60 (by norm_num) (by norm_num))

theorem inv_two_pow_121_mem : ((((2 ^ 121 + 1) / 3 : ℕ) : ℚ))⁻¹ ∈ S := by
  rw [show (2 ^ 121 + 1) / 3 = [683].prod * 117371 * 11054184582797800455736061107
    by decide +kernel]
  exact inv_mul_mem_of_inv_mem (inv_mul_mem_of_inv_mem (inv_prod_mem_of_lt_hundred_thousand [683]
    (by decide +kernel)) inv_117371_mem) inv_11054184582797800455736061107_mem

theorem wild_le_one_hundred_twentyone (j : ℕ) (hj : j % 6 = 1) (hj7 : 7 ≤ j) (hjJ : j ≤ 121) :
    (((2 ^ j + 1) / 3 : ℕ) : ℚ)⁻¹ ∈ S := by
  rcases (by omega : j ≤ 115 ∨ j = 121) with h | rfl
  · exact wild_le_one_hundred_fifteen j hj hj7 h
  · exact inv_two_pow_121_mem

/-- The induction step of the weak 3x + 1 conjecture holds outside the class
`-1 (mod 2^132)`. -/
theorem mem_of_forall_lt_two_pow_132 {x : ℕ} (hx : 1 < x)
    (h : x % 5444517870735015415413993718908291383296 ≠ 5444517870735015415413993718908291383295)
    (ih : ∀ m : ℕ, 0 < m → m < x → (m : ℚ) ∈ S) : (x : ℚ) ∈ S := by
  refine mem_of_forall_lt_of_wild (J := 121) (by norm_num) wild_le_one_hundred_twentyone hx ?_ ih
  intro hd
  have e : (2 : ℕ) ^ (121 + 11) = 5444517870735015415413993718908291383296 := by norm_num
  rw [e] at hd
  omega

/-- A least positive integer outside `S`, if there is one, is `≡ -1 (mod 2^132)`. -/
theorem exists_least_not_mem_two_pow_132 (h : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∉ S) :
    ∃ n : ℕ, 2 ^ 33 < n ∧
      n % 5444517870735015415413993718908291383296 = 5444517870735015415413993718908291383295 ∧
      (n : ℚ) ∉ S ∧ ∀ m : ℕ, 0 < m → m < n → (m : ℚ) ∈ S := by
  obtain ⟨n, h1, _, h3, h4⟩ := exists_least_not_mem h
  refine ⟨n, h1, ?_, h3, h4⟩
  by_contra hc
  exact h3 (mem_of_forall_lt_two_pow_132 (lt_of_le_of_lt (by norm_num : 1 ≤ 2 ^ 33) h1) hc h4)

/-- Every positive integer below `2^132 - 1` lies in `S`. -/
theorem mem_of_lt_two_pow_132 {n : ℕ} (hn : 0 < n)
    (hlt : n < 5444517870735015415413993718908291383295) : (n : ℚ) ∈ S := by
  by_contra hS
  obtain ⟨m, _, hm, _, hall⟩ := exists_least_not_mem_two_pow_132 ⟨n, hn, hS⟩
  have hnm : m ≤ n := by
    by_contra hmn
    push Not at hmn
    exact hS (hall n hn hmn)
  omega

end CollatzConjecture.ThreeXPlusOneSemigroup
