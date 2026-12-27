import Mathlib
import Collatz.Community.Ledger.B17SlopeTests

/-!
# B17 slope tests: root-threshold equality exclusion

Staged slice of part `lean-cc7e8bd0014a`, on the landed
`B17SlopeTests` core.  The slope `393218 * 3^k / 2^(j+19)` never
equals `4`: clearing denominators and cancelling a factor of two
would make the odd number `196609 * 3^k` a power of two.
-/

namespace B17SlopeTests

theorem slope_ne_four (k j : ℕ) : slope k j ≠ 4 := by
  intro h
  have h2 : (393218 * 3 ^ k : ℚ) = 4 * 2 ^ (j + 19) := by
    have hh := h
    unfold slope at hh
    rw [div_eq_iff (ne_of_gt (pow_pos (by norm_num : (0 : ℚ) < 2) (j + 19)))] at hh
    exact hh
  have hcast : ((393218 * 3 ^ k : ℕ) : ℚ) = ((4 * 2 ^ (j + 19) : ℕ) : ℚ) := by
    push_cast
    exact h2
  have hnat : 393218 * 3 ^ k = 4 * 2 ^ (j + 19) := Nat.cast_inj.mp hcast
  have hhalf : 196609 * 3 ^ k = 2 * 2 ^ (j + 19) := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    calc 2 * (196609 * 3 ^ k) = 393218 * 3 ^ k := by
          rw [← Nat.mul_assoc]
      _ = 4 * 2 ^ (j + 19) := hnat
      _ = 2 * (2 * 2 ^ (j + 19)) := by
          rw [← Nat.mul_assoc]
  obtain ⟨t, ht⟩ : Odd (3 ^ k) := Odd.pow ⟨1, rfl⟩
  have hodd : Odd (196609 * 3 ^ k) := by
    rw [ht]
    exact ⟨196609 * t + 98304, by ring⟩
  rw [hhalf] at hodd
  exact Nat.not_odd_iff_even.mpr ⟨2 ^ (j + 19), by rw [two_mul]⟩ hodd

end B17SlopeTests

#print axioms B17SlopeTests.slope_ne_four
