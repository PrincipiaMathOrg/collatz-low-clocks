import Mathlib
import Collatz.Community.Ledger.FiberCount

/-!
# Lower carry bound and the arithmetic form of the fibre count

`lower`: `3^J z ≤ 2^ℓ T^ℓ z` with `J = oddCount ℓ z` (the carry is nonnegative).
Together with `CarryBound.carry_bound` this pins `2^ℓ T^ℓ z` to `[3^J z, 3^J (z + 2^(ℓ-J)) - 2^ℓ]`.

`fiber_card_le`: `#{z < 2^ℓ N : T^ℓ z = y} ≤ #{s < 2^ℓ : 3^(oddCount ℓ s) s ≤ 2^ℓ y}`,
which feeds the multiplicity count of the record-charging step (n-a9bd8a5d1a §2, n-ed65624402).
-/

namespace CollatzConjecture.CarryLower


open Finset CollatzConjecture.SignedPrefixGate

theorem lower : ∀ ℓ z : ℕ, 3 ^ oddCount ℓ z * z ≤ 2 ^ ℓ * shortcutStep^[ℓ] z
  | 0, z => by simp [oddCount]
  | ℓ + 1, z => by
    have ih := lower ℓ (shortcutStep z)
    rw [Function.iterate_succ_apply, oddCount]
    generalize oddCount ℓ (shortcutStep z) = J at ih ⊢
    generalize shortcutStep^[ℓ] (shortcutStep z) = X at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [if_pos (Nat.even_iff.mpr hz), zero_add]
      rw [TenHalvingMerger.step_of_even hz] at ih
      have h2 : z = 2 * (z / 2) := by omega
      generalize 3 ^ J = P at ih ⊢
      calc P * z = P * (2 * (z / 2)) := by rw [← h2]
        _ = 2 * (P * (z / 2)) := by ring
        _ ≤ 2 * (2 ^ ℓ * X) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (ℓ + 1) * X := by ring
    · rw [if_neg (by rw [Nat.even_iff]; omega), add_comm 1 J, pow_succ 3 J]
      rw [TenHalvingMerger.step_of_odd hz] at ih
      have h2 : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
      generalize 3 ^ J = P at ih ⊢
      generalize (3 * z + 1) / 2 = Y at ih h2
      have h3 : 3 * z ≤ 2 * Y := by omega
      calc P * 3 * z = P * (3 * z) := by ring
        _ ≤ P * (2 * Y) := Nat.mul_le_mul_left P h3
        _ = 2 * (P * Y) := by ring
        _ ≤ 2 * (2 ^ ℓ * X) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (ℓ + 1) * X := by ring

theorem fiber_card_le (ℓ N y : ℕ) :
    ((range (2 ^ ℓ * N)).filter (fun z => shortcutStep^[ℓ] z = y)).card ≤
      ((range (2 ^ ℓ)).filter (fun s => 3 ^ oddCount ℓ s * s ≤ 2 ^ ℓ * y)).card := by
  refine le_trans (FiberCount.fiber_card ℓ N y) (card_le_card fun s hs => ?_)
  simp only [mem_filter, mem_range] at hs ⊢
  exact ⟨hs.1, le_trans (lower ℓ s) (Nat.mul_le_mul_left _ hs.2)⟩

end CollatzConjecture.CarryLower
