import Mathlib

namespace CollatzConjecture.Psi0ContractionEvenOnly

/-- Abstract contraction iteration: a nonnegative sequence contracted by `rho`
at every step decays geometrically. This is the conditional core of the
Psi0 even-only bound; identifying an actual Psi0/PG quantity with such a
sequence is an unproved input, kept as a hypothesis at use sites. -/
theorem contraction_iterate {x : ℕ → ℝ} {rho : ℝ}
    (hrho : 0 ≤ rho) (hx0 : 0 ≤ x 0)
    (hstep : ∀ n, x (n + 1) ≤ rho * x n) :
    ∀ n, x n ≤ rho ^ n * x 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc x (k + 1) ≤ rho * x k := hstep k
        _ ≤ rho * (rho ^ k * x 0) := by
            apply mul_le_mul_of_nonneg_left ih hrho
        _ = rho ^ (k + 1) * x 0 := by ring

/-- Delay lemma: contraction over a delay of `d` steps, from any start time. -/
theorem contraction_delay {x : ℕ → ℝ} {rho : ℝ}
    (hrho : 0 ≤ rho)
    (hstep : ∀ n, x (n + 1) ≤ rho * x n)
    (hx : ∀ n, 0 ≤ x n) :
    ∀ n d, x (n + d) ≤ rho ^ d * x n := by
  intro n d
  induction d with
  | zero => simp
  | succ k ih =>
      have h1 : x (n + (k + 1)) ≤ rho * x (n + k) := by
        have := hstep (n + k)
        rwa [show n + (k + 1) = (n + k) + 1 by ring]
      calc x (n + (k + 1)) ≤ rho * x (n + k) := h1
        _ ≤ rho * (rho ^ k * x n) := mul_le_mul_of_nonneg_left ih hrho
        _ = rho ^ (k + 1) * x n := by ring

/-- Even-only subsequence bound with the stated factor `0.769`:
if every two-step (even-to-even) transition contracts by `0.769`,
the even subsequence decays like `0.769 ^ k`. -/
theorem even_only_bound {x : ℕ → ℝ}
    (hx0 : 0 ≤ x 0)
    (heven : ∀ k, x (2 * (k + 1)) ≤ 0.769 * x (2 * k)) :
    ∀ k, x (2 * k) ≤ (0.769 : ℝ) ^ k * x 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc x (2 * (k + 1)) ≤ 0.769 * x (2 * k) := heven k
        _ ≤ 0.769 * ((0.769 : ℝ) ^ k * x 0) := by
            apply mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (0.769 : ℝ) ^ (k + 1) * x 0 := by ring

/-- Odd-step factor `0.96511` composed with even-only factor `0.769`
gives a two-step factor below `0.743` (exact product `0.74216959`). -/
theorem odd_even_product : (0.96511 : ℝ) * 0.769 = 0.74216959 := by norm_num

theorem odd_even_lt : (0.96511 : ℝ) * 0.769 < 0.743 := by norm_num

/-- Two-step contraction from separate odd/even step bounds:
if `x (n+1) ≤ 0.96511 * x n` and `x (n+2) ≤ 0.769 * x (n+1)`
with `x n ≥ 0`, then `x (n+2) ≤ 0.743 * x n`. -/
theorem two_step_contraction {x : ℕ → ℝ} {n : ℕ}
    (hxn : 0 ≤ x n)
    (hodd : x (n + 1) ≤ 0.96511 * x n)
    (heven : x (n + 2) ≤ 0.769 * x (n + 1)) :
    x (n + 2) ≤ 0.743 * x n := by
  calc x (n + 2) ≤ 0.769 * x (n + 1) := heven
    _ ≤ 0.769 * (0.96511 * x n) :=
        mul_le_mul_of_nonneg_left hodd (by norm_num)
    _ = (0.96511 * 0.769) * x n := by ring
    _ ≤ 0.743 * x n :=
        mul_le_mul_of_nonneg_right (le_of_lt odd_even_lt) hxn

/-- A contracted nonnegative sequence with factor `< 1` tends to zero.
Conditional interface only: the PG/Psi0 instantiation is not proved here. -/
theorem contraction_tendsto_zero {x : ℕ → ℝ} {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hx0 : 0 ≤ x 0)
    (hx : ∀ n, 0 ≤ x n)
    (hstep : ∀ n, x (n + 1) ≤ rho * x n) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  apply squeeze_zero hx (contraction_iterate hrho0 hx0 hstep)
  have h : Filter.Tendsto (fun n : ℕ => rho ^ n * x 0) Filter.atTop (nhds (0 * x 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1).mul_const _
  simpa using h

end CollatzConjecture.Psi0ContractionEvenOnly
