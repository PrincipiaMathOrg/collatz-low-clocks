import Mathlib

namespace CollatzConjecture.H2OccupancyC4

/-- Block contraction occupancy bound (conditional interface):
occupancy contracting by `rho ≤ 1` per block up to input `c` satisfies
`x n ≤ rho^n * x 0 + c * n`. Identifying H2 occupancy with such a
sequence and proving the block step are unproved inputs. -/
theorem block_occupancy_bound {x : ℕ → ℝ} {rho c : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hc : 0 ≤ c)
    (hx : ∀ n, 0 ≤ x n)
    (hstep : ∀ n, x (n + 1) ≤ rho * x n + c) :
    ∀ n, x n ≤ rho ^ n * x 0 + c * n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 : rho * x k ≤ rho * (rho ^ k * x 0 + c * k) :=
        mul_le_mul_of_nonneg_left ih hrho0
      have h2 : rho * (c * k) ≤ c * k := by
        have h : rho * (c * k) ≤ 1 * (c * k) :=
          mul_le_mul_of_nonneg_right hrho1 (by positivity)
        simpa using h
      have h3 : c * ((k + 1 : ℕ) : ℝ) = c * k + c := by push_cast; ring
      calc x (k + 1) ≤ rho * x k + c := hstep k
        _ ≤ rho * (rho ^ k * x 0 + c * k) + c := by linarith
        _ = rho ^ (k + 1) * x 0 + (rho * (c * k) + c) := by ring
        _ ≤ rho ^ (k + 1) * x 0 + c * ((k + 1 : ℕ) : ℝ) := by
            rw [h3]; linarith

theorem block_occupancy_decay {x : ℕ → ℝ} {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hx : ∀ n, 0 ≤ x n)
    (hstep : ∀ n, x (n + 1) ≤ rho * x n) :
    ∀ n, x n ≤ rho ^ n * x 0 := by
  intro n
  have h := block_occupancy_bound hrho0 hrho1 (le_refl 0) hx
    (fun m => by simpa using hstep m) n
  simpa using h

end CollatzConjecture.H2OccupancyC4
