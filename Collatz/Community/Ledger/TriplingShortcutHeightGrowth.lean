import Collatz.Community.Ledger.TriplingForwardBandResidual

namespace CollatzConjecture.TriplingShortcutHeightGrowth

open Function
open private iterate_bound from Collatz.Community.Ledger.TriplingForwardBandResidual

/-- An upper bound at a fixed time also bounds every shorter prefix at that time's scale. -/
theorem padded_growth {i n x : ℕ} (hi : i ≤ n) :
    2 ^ n * (shortcutStep^[i] x + 1) ≤ 3 ^ n * (x + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  calc
    _ = 2 ^ d * (2 ^ i * (shortcutStep^[i] x + 1)) := by rw [pow_add]; ring
    _ ≤ 2 ^ d * (3 ^ i * (x + 1)) := Nat.mul_le_mul_left _ (iterate_bound i x)
    _ ≤ 3 ^ d * (3 ^ i * (x + 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
    _ = _ := by rw [pow_add]; ring

theorem prefix_le_height {i n x scale : ℕ} (clk : i ≤ n) (start : x + 1 ≤ scale) :
    shortcutStep^[i] x + 1 ≤ (3 ^ n * scale) / 2 ^ n := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ = 2 ^ n * (shortcutStep^[i] x + 1) := by ring
    _ ≤ 3 ^ n * (x + 1) := padded_growth clk
    _ ≤ _ := Nat.mul_le_mul_left _ start

#print axioms padded_growth
#print axioms prefix_le_height

end CollatzConjecture.TriplingShortcutHeightGrowth
