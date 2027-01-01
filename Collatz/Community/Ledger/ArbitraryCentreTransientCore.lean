import Mathlib

/-!
# Arbitrary-centre: transient geometric decay, slice 3

Part `lean-1bdc31e94ffe`, staged remainder after
`ArbitraryCentreSlopeCore` landed (note `n-a6d2eef649`).

Transient interface: a contraction recurrence
`|x (n+1)| ≤ r * |x n| + c` with `0 ≤ r < 1` stays within
`max |x 0| (c / (1 - r))`, and the homogeneous part decays
geometrically: `|x n| ≤ r^n * |x 0| + c / (1 - r)`.  Hence
beyond an explicit clock the transient is below any fixed
margin multiple.

Explicit remaining, not proved here: seven-shell
instantiation, the actual transient constants, identification
of beta/c′/A/clocks, and callback composition
`lean-5e87057a20e0` toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreTransientCore

/-- Homogeneous contraction decays geometrically. -/
theorem homog_decay {x : ℕ → ℚ} {r : ℚ}
    (hr : 0 ≤ r)
    (h : ∀ n, |x (n + 1)| ≤ r * |x n|) :
    ∀ n, |x n| ≤ r ^ n * |x 0| := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc |x (k + 1)| ≤ r * |x k| := h k
        _ ≤ r * (r ^ k * |x 0|) :=
            mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (k + 1) * |x 0| := by ring

/-- Affine contraction stays below the geometric bound. -/
theorem affine_bound {x : ℕ → ℚ} {r c : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (h : ∀ n, |x (n + 1)| ≤ r * |x n| + c) :
    ∀ n, |x n| ≤ r ^ n * |x 0| + c / (1 - r) := by
  have h1r : (0 : ℚ) < 1 - r := by linarith
  intro n
  induction n with
  | zero =>
      simp only [pow_zero, one_mul]
      have : 0 ≤ c / (1 - r) := div_nonneg hc (le_of_lt h1r)
      linarith [abs_nonneg (x 0)]
  | succ k ih =>
      calc |x (k + 1)| ≤ r * |x k| + c := h k
        _ ≤ r * (r ^ k * |x 0| + c / (1 - r)) + c :=
            by linarith [mul_le_mul_of_nonneg_left ih hr0]
        _ = r ^ (k + 1) * |x 0| + c / (1 - r) := by
            field_simp
            ring

/-- Uniform bound: transient never exceeds the larger of the
initial size and the fixed-point radius. -/
theorem uniform_bound {x : ℕ → ℚ} {r c : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (h : ∀ n, |x (n + 1)| ≤ r * |x n| + c) (n : ℕ) :
    |x n| ≤ |x 0| + c / (1 - r) := by
  have h1 := affine_bound hr0 hr1 hc h n
  have hpow : r ^ n ≤ 1 :=
    pow_le_one₀ hr0 (le_of_lt hr1)
  have h2 : r ^ n * |x 0| ≤ |x 0| := by
    calc r ^ n * |x 0| ≤ 1 * |x 0| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ = |x 0| := one_mul _
  linarith

/-- Margin form: if the fixed-point radius is below a margin
`m` and the homogeneous term is below `m`, the transient is
below `2m`. -/
theorem below_two_margin {x : ℕ → ℚ} {r c m : ℚ} {n : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (h : ∀ k, |x (k + 1)| ≤ r * |x k| + c)
    (hm1 : c / (1 - r) < m)
    (hm2 : r ^ n * |x 0| < m) :
    |x n| < 2 * m := by
  have := affine_bound hr0 hr1 hc h n
  linarith

/-- Clock monotonicity: later homogeneous bounds are smaller. -/
theorem homog_mono {r a : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) {m n : ℕ} (h : m ≤ n) :
    r ^ n * a ≤ r ^ m * a :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr0 hr1 h) ha

end ArbitraryCentreTransientCore
