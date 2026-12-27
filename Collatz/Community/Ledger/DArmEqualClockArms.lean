import Mathlib

namespace CollatzConjecture.DArmEqualClockArms

/-- Exact arm arithmetic for the D-arm equal-clock part. The arms are
`(1 + 27Y, 1 + Y)` and `(2 + 27Y, 2 + Y)` with `Y` odd. Meeting
coverage, clocks and the tail limit are not supplied in the
part/thread, so they are explicit inputs. Proved exactly: arm
differences, cross-arm offsets, residues mod 27, and parities. -/
theorem arm_diff (Y : ℤ) : (1 + 27 * Y) - (1 + Y) = 26 * Y := by ring

theorem arm_diff' (Y : ℤ) : (2 + 27 * Y) - (2 + Y) = 26 * Y := by ring

theorem cross_offset (Y : ℤ) : (2 + 27 * Y) - (1 + 27 * Y) = 1 := by ring

theorem cross_offset' (Y : ℤ) : (2 + Y) - (1 + Y) = 1 := by ring

theorem arm_mod_27 (Y : ℕ) : (1 + 27 * Y) % 27 = 1 := by omega

theorem arm_mod_27' (Y : ℕ) : (2 + 27 * Y) % 27 = 2 := by omega

/-- For odd `Y`, the first arm entries are even. -/
theorem first_arm_even {Y : ℕ} (hY : Odd Y) :
    Even (1 + 27 * Y) ∧ Even (1 + Y) := by
  obtain ⟨k, hk⟩ := hY
  constructor
  · use 27 * k + 14; omega
  · use k + 1; omega

/-- For odd `Y`, the second arm entries are odd. -/
theorem second_arm_odd {Y : ℕ} (hY : Odd Y) :
    Odd (2 + 27 * Y) ∧ Odd (2 + Y) := by
  obtain ⟨k, hk⟩ := hY
  constructor
  · use 27 * k + 14; omega
  · use k + 1; omega

end CollatzConjecture.DArmEqualClockArms
