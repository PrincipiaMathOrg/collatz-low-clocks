import Mathlib

/-! Twist vanishing and recursion, abstract core (note n-cac0a6a520).
Vanishing: summing a 3-orbit with phase multiplier `ω`, `ω^3 = 1`,
`ω ≠ 1`, gives factor `1 + ω + ω^2 = 0`.  Recursion phase identity:
`u * 2^j / 3^(s+1) = ((u/3) * 2^j) / 3^s` in `ℚ`.  Alpha weights
`α_i = (1/4)(3/4)^(i-1)` sum to `1`. -/
namespace CollatzConjecture.TwistVanishing

/-- Orbit-sum vanishing factor. -/
theorem orbit_sum_vanishing {ω : ℂ} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (z : ℂ) : z + ω * z + ω ^ 2 * z = 0 := by
  have h : (1 + ω + ω ^ 2) * (ω - 1) = 0 := by
    have : (1 + ω + ω ^ 2) * (ω - 1) = ω ^ 3 - 1 := by ring
    rw [this, hω3]
    norm_num
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exfalso
      exact hω1 (sub_eq_zero.mp h2)
  calc z + ω * z + ω ^ 2 * z = (1 + ω + ω ^ 2) * z := by ring
    _ = 0 := by rw [hsum]; ring

/-- Recursion phase identity (rational form). -/
theorem recursion_phase (u : ℚ) (j s : ℕ) :
    u * 2 ^ j / 3 ^ (s + 1) = ((u / 3) * 2 ^ j) / 3 ^ s := by
  rw [pow_succ]
  field_simp

/-- Alpha weights sum to one: `∑ i in range N, (1/4)(3/4)^i
= 1 - (3/4)^N`. -/
theorem alpha_sum (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / 4 : ℝ) * (3 / 4) ^ i
      = 1 - (3 / 4) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CollatzConjecture.TwistVanishing
