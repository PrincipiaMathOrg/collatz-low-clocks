import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsNeFour

/-!
# B17 slope tests: child-threshold exclusion and trichotomy

Staged slice of part `lean-cc7e8bd0014a`, on the landed
`B17SlopeTests` core and `slope_ne_four`.  The slope never equals
`6` either (same parity argument), giving the first-hit
trichotomy: root hit, child-only hit, or continue.
-/

namespace B17SlopeTests

theorem slope_ne_six (k j : ℕ) : slope k j ≠ 6 := by
  intro h
  have h2 : (393218 * 3 ^ k : ℚ) = 6 * 2 ^ (j + 19) := by
    have hh := h
    unfold slope at hh
    rw [div_eq_iff (ne_of_gt (pow_pos (by norm_num : (0 : ℚ) < 2) (j + 19)))] at hh
    exact hh
  have hcast : ((393218 * 3 ^ k : ℕ) : ℚ) = ((6 * 2 ^ (j + 19) : ℕ) : ℚ) := by
    push_cast
    exact h2
  have hnat : 393218 * 3 ^ k = 6 * 2 ^ (j + 19) := Nat.cast_inj.mp hcast
  have hhalf : 196609 * 3 ^ k = 3 * 2 ^ (j + 19) := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    calc 2 * (196609 * 3 ^ k) = 393218 * 3 ^ k := by
          rw [← Nat.mul_assoc]
      _ = 6 * 2 ^ (j + 19) := hnat
      _ = 2 * (3 * 2 ^ (j + 19)) := by
          rw [← Nat.mul_assoc]
  obtain ⟨t, ht⟩ : Odd (3 ^ k) := Odd.pow ⟨1, rfl⟩
  have hodd : Odd (196609 * 3 ^ k) := by
    rw [ht]
    exact ⟨196609 * t + 98304, by ring⟩
  rw [hhalf] at hodd
  have heven : Even (3 * 2 ^ (j + 19)) := by
    refine ⟨3 * 2 ^ (j + 18), ?_⟩
    rw [show j + 19 = (j + 18) + 1 from rfl, pow_succ']
    ring
  exact Nat.not_odd_iff_even.mpr heven hodd

/-- First-hit trichotomy: root hit, child-only hit, or continue. -/
theorem slope_trichotomy (k j : ℕ) :
    slope k j < 4 ∨ (4 < slope k j ∧ slope k j < 6) ∨ 6 < slope k j := by
  have h4 := slope_ne_four k j
  have h6 := slope_ne_six k j
  rcases lt_trichotomy (slope k j) 4 with h | h | h
  · exact Or.inl h
  · exact absurd h h4
  · rcases lt_trichotomy (slope k j) 6 with h' | h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact absurd h' h6
    · exact Or.inr (Or.inr h')

end B17SlopeTests

#print axioms B17SlopeTests.slope_ne_six
#print axioms B17SlopeTests.slope_trichotomy
