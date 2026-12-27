import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# Sharp affine carry bound for shortcut iterates

`carry_bound`: with `J = oddCount ℓ z` (odd inputs among the first `ℓ` steps of
`T = shortcutStep`) and `E = ℓ - J` (even inputs),
`2^ℓ (T^ℓ z + 1) ≤ 3^J (z + 2^E)`.
Equivalently the carry `c = 2^ℓ T^ℓ z - 3^J z` satisfies `c ≤ 3^J 2^E - 2^ℓ`, with equality
when all odd steps come last. Consequences: `T^ℓ z + 1 ≤ (3/2)^J (z/2^E + 1)`, and
`T^ℓ z < z` as soon as `3^J (z + 2^E) ≤ 2^ℓ z`.
-/

namespace CollatzConjecture.CarryBound


open CollatzConjecture.SignedPrefixGate

theorem carry_bound : ∀ ℓ z : ℕ,
    2 ^ ℓ * (shortcutStep^[ℓ] z + 1) ≤ 3 ^ oddCount ℓ z * (z + 2 ^ (ℓ - oddCount ℓ z))
  | 0, z => by simp [oddCount]
  | ℓ + 1, z => by
    have ih := carry_bound ℓ (shortcutStep z)
    have hle := oddCount_le ℓ (shortcutStep z)
    rw [Function.iterate_succ_apply, oddCount]
    generalize oddCount ℓ (shortcutStep z) = J at ih hle ⊢
    generalize shortcutStep^[ℓ] (shortcutStep z) = X at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [if_pos (Nat.even_iff.mpr hz), zero_add,
        show ℓ + 1 - J = (ℓ - J) + 1 by omega, pow_succ 2 (ℓ - J)]
      rw [TenHalvingMerger.step_of_even hz] at ih
      have h2 : z = 2 * (z / 2) := by omega
      generalize 3 ^ J = P at ih ⊢
      generalize 2 ^ (ℓ - J) = Q at ih ⊢
      calc 2 ^ (ℓ + 1) * (X + 1) = 2 * (2 ^ ℓ * (X + 1)) := by ring
        _ ≤ 2 * (P * (z / 2 + Q)) := Nat.mul_le_mul_left _ ih
        _ = P * (2 * (z / 2) + Q * 2) := by ring
        _ = P * (z + Q * 2) := by rw [← h2]
    · rw [if_neg (by rw [Nat.even_iff]; omega), show ℓ + 1 - (1 + J) = ℓ - J by omega,
        add_comm 1 J, pow_succ 3 J]
      rw [TenHalvingMerger.step_of_odd hz] at ih
      have h2 : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
      have hQ : 1 ≤ 2 ^ (ℓ - J) := Nat.one_le_two_pow
      generalize 3 ^ J = P at ih ⊢
      generalize 2 ^ (ℓ - J) = Q at ih hQ ⊢
      generalize (3 * z + 1) / 2 = Y at ih h2
      calc 2 ^ (ℓ + 1) * (X + 1) = 2 * (2 ^ ℓ * (X + 1)) := by ring
        _ ≤ 2 * (P * (Y + Q)) := Nat.mul_le_mul_left _ ih
        _ = P * (2 * Y + 2 * Q) := by ring
        _ ≤ P * (3 * z + 3 * Q) := Nat.mul_le_mul_left _ (by omega)
        _ = P * 3 * (z + Q) := by ring

/-- Drop criterion from the carry bound. -/
theorem drop_of {ℓ z : ℕ}
    (h : 3 ^ oddCount ℓ z * (z + 2 ^ (ℓ - oddCount ℓ z)) ≤ 2 ^ ℓ * z) :
    shortcutStep^[ℓ] z < z := by
  have := carry_bound ℓ z
  have hp : 0 < 2 ^ ℓ := by positivity
  by_contra hc
  push_neg at hc
  have : 2 ^ ℓ * (z + 1) ≤ 2 ^ ℓ * (shortcutStep^[ℓ] z + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

end CollatzConjecture.CarryBound
