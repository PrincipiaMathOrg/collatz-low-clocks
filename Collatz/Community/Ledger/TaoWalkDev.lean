import Mathlib
import Collatz.Community.Ledger.TaoWalkTails

/-! # Moderate deviations of the Pascal walk (mean 4 per step)

Since `z(2-z) = 1-(z-1)²`, the Chernoff bound at `z = 1 ± d` reads
* `P(S_t ≥ 4t + a) ≤ (1+d)^{-a} (1-d²)^{-2t}`,
* `P(S_t ≤ 4t - a) ≤ (1-d)^{a} (1-d²)^{-2t}`,
for `0 ≤ d < 1` (`dev_up`, `dev_down`); `d ≈ 1/√t` gives Gaussian-scale deviations. -/

namespace CollatzConjecture.TaoWalk
open Real

lemma rho_shift {z : ℝ} (hz0 : 0 < z) (hz1 : z < 2) (a : ℤ) (t : ℕ) :
    z ^ (-((4 * t : ℕ) + a)) * (z ^ 2 / (2 - z) ^ 2) ^ t =
      z ^ (-a) * ((1 - (z - 1) ^ 2) ^ 2)⁻¹ ^ t := by
  have h2 : (0:ℝ) < 2 - z := by linarith
  rw [neg_add, zpow_add₀ hz0.ne', zpow_neg, zpow_natCast, pow_mul]
  have : (1 - (z - 1) ^ 2) = z * (2 - z) := by ring
  rw [this, ← inv_pow, mul_comm _ (z ^ (-a)), mul_assoc, ← mul_pow]
  congr 2
  field_simp

theorem dev_up {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (a : ℤ) (t : ℕ) :
    PE t (fun h => if ((4 * t : ℕ) : ℤ) + a ≤ (h.sum : ℤ) then 1 else 0) [] ≤
      (1 + d) ^ (-a) * ((1 - d ^ 2) ^ 2)⁻¹ ^ t := by
  have := tail_up (z := 1 + d) (by linarith) (by linarith) (((4 * t : ℕ) : ℤ) + a) t
  rw [rho_shift (by linarith) (by linarith)] at this
  simpa using this

theorem dev_down {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (a : ℤ) (t : ℕ) :
    PE t (fun h => if (h.sum : ℤ) ≤ ((4 * t : ℕ) : ℤ) - a then 1 else 0) [] ≤
      (1 - d) ^ a * ((1 - d ^ 2) ^ 2)⁻¹ ^ t := by
  have := tail_down (z := 1 - d) (by linarith) (by linarith) (((4 * t : ℕ) : ℤ) - a) t
  rw [show -((((4 * t : ℕ) : ℤ)) - a) = -((((4 * t : ℕ) : ℤ)) + -a) by ring,
    rho_shift (by linarith) (by linarith)] at this
  simpa using this

end CollatzConjecture.TaoWalk
