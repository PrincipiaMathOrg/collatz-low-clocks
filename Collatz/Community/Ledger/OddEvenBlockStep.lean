import Mathlib
import Collatz.Community.Ledger.ThreeDivBackward

/-! # One odd run followed by one even run

An even run: `T^e (2^e v) = v`.  Composed with `OddRunValuation`: if `y + 1 = 2^m u` with `u`
odd and `3^m u - 1 = 2^e v`, then `T^(m+e) y = v` and the orbit uses exactly `m` odd steps
followed by `e` halvings.  This is one block of the closed-word decomposition of
lean-28a7b5c13476 (n-c320e555a9): `L = m` ones, then the drop `3^m u - 1 = 2^e v`. -/

namespace CollatzConjecture
namespace OddEvenBlockStep


open OddRunValuation ThreeDivBackward

/-- An even run: `T^e (2^e v) = v`. -/
theorem iterate_pow_mul (v : ℕ) : ∀ e, shortcutStep^[e] (2 ^ e * v) = v
  | 0 => by simp
  | e + 1 => by
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ e) 2, mul_assoc, shortcut_even']
    exact iterate_pow_mul v e

/-- **Block step.** `y = 2^m u - 1` (`u` odd) and `3^m u - 1 = 2^e v` give `T^(m+e) y = v`. -/
theorem block (m u e v : ℕ) (hu : Odd u) (hv : 3 ^ m * u - 1 = 2 ^ e * v) :
    shortcutStep^[e + m] (2 ^ m * u - 1) = v := by
  have h := iterate_add_one m u hu m le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at h
  have hpos : 1 ≤ 3 ^ m * u :=
    Nat.one_le_iff_ne_zero.mpr (by rcases hu with ⟨k, rfl⟩; positivity)
  have hm : shortcutStep^[m] (2 ^ m * u - 1) = 2 ^ e * v := by omega
  rw [Function.iterate_add_apply, hm, iterate_pow_mul]

/-- The block's affine form over `ℚ`: `v = (3^m (y+1) / 2^m - 1) / 2^e`. -/
theorem block_affine (m u e v : ℕ) (hu : Odd u) (hv : 3 ^ m * u - 1 = 2 ^ e * v) :
    (2 : ℚ) ^ (m + e) * v = 3 ^ m * ((2 ^ m * u - 1 : ℕ) + 1) - 2 ^ m := by
  have hpos : 1 ≤ 3 ^ m * u :=
    Nat.one_le_iff_ne_zero.mpr (by rcases hu with ⟨k, rfl⟩; positivity)
  have hpos' : 1 ≤ 2 ^ m * u :=
    Nat.one_le_iff_ne_zero.mpr (by rcases hu with ⟨k, rfl⟩; positivity)
  have h1 : ((3 ^ m * u - 1 : ℕ) : ℚ) = 3 ^ m * u - 1 := by push_cast [Nat.cast_sub hpos]; ring
  have h2 : ((2 ^ m * u - 1 : ℕ) : ℚ) = 2 ^ m * u - 1 := by push_cast [Nat.cast_sub hpos']; ring
  have hv' : ((3 ^ m * u - 1 : ℕ) : ℚ) = 2 ^ e * v := by rw [hv]; push_cast; ring
  rw [h1] at hv'
  rw [h2, pow_add]
  linear_combination (2 : ℚ) ^ m * hv'.symm

end OddEvenBlockStep
end CollatzConjecture
