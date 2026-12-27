import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- Phase-sensitive small-source cylinder alpha bound (abstract core).
-- Signed transition bound on [0, 2^(beta*D)) with alpha = 3887/1000
-- as an explicit caller hypothesis; Fourier/Parseval identification
-- is NOT claimed. Survival/EventuallyEmpty and noDivergentOrbit
-- remain open. Collatz not proved.

namespace CollatzConjecture.SmallSourceAlphaBound

/-- Alpha constant from the part statement, exact rational. -/
def alpha : ℚ := 3887 / 1000

theorem alpha_pos : 0 < alpha := by norm_num [alpha]

theorem alpha_lt_four : alpha < 4 := by norm_num [alpha]

theorem transition_le_of_mem {transition : ℕ → ℚ} {beta D : ℕ}
    {scale : ℚ}
    (hbound : ∀ x : ℕ, x < 2 ^ (beta * D) → transition x ≤ alpha * scale)
    {x : ℕ} (hx : x < 2 ^ (beta * D)) :
    transition x ≤ alpha * scale :=
  hbound x hx

/-- Coarser integer-alpha form: transition <= 4 * scale on the
interval, since alpha < 4 and scale >= 0. -/
theorem transition_le_four_scale {transition : ℕ → ℚ} {beta D : ℕ}
    {scale : ℚ}
    (hbound : ∀ x : ℕ, x < 2 ^ (beta * D) → transition x ≤ alpha * scale)
    (hscale : 0 ≤ scale)
    {x : ℕ} (hx : x < 2 ^ (beta * D)) :
    transition x ≤ 4 * scale := by
  have h1 := hbound x hx
  have h2 : alpha * scale ≤ 4 * scale := by
    apply mul_le_mul_of_nonneg_right _ hscale
    exact le_of_lt alpha_lt_four
  linarith

/-- Interval monotonicity in D. -/
theorem bound_mono_D {transition : ℕ → ℚ} {beta D D' : ℕ}
    {scale : ℚ}
    (hbound : ∀ x : ℕ, x < 2 ^ (beta * D) → transition x ≤ alpha * scale)
    (hD : D' ≤ D) {x : ℕ} (hx : x < 2 ^ (beta * D')) :
    transition x ≤ alpha * scale := by
  apply hbound
  apply lt_of_lt_of_le hx
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.mul_le_mul_left beta hD

end CollatzConjecture.SmallSourceAlphaBound
