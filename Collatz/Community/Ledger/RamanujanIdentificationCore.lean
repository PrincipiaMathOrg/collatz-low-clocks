import Mathlib.Tactic

-- Ramanujan path-pair, fourth staged slice
-- (lean-533e12b257e2; RamanujanBallExcessCore,
-- RamanujanAlphaTailCore, RamanujanRecurrenceCore landed).
-- Distinct alpha values/tail and identification interfaces.
-- NOT established: identification with B_s*v_s(H,u),
-- concrete f_s unfolding, Ramanujan-sum evaluation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanIdentificationCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_three : alpha 3 = 27 / 256 := by
  unfold alpha; norm_num

theorem alpha_four : alpha 4 = 81 / 1024 := by
  unfold alpha; norm_num

theorem alpha_sum_four :
    ∑ i ∈ range 4, alpha i = 175 / 256 := by
  norm_num [sum_range_succ, alpha]

/-- Shifted alpha tail: weights from index n onward are the
    initial weights scaled by (3/4)^n, finite form. -/
theorem alpha_shift (n i : ℕ) :
    alpha (n + i) = (3 / 4 : ℝ) ^ n * alpha i := by
  unfold alpha
  rw [pow_add]
  ring

noncomputable def rho (s v : ℕ) : ℝ :=
  if s ≤ v then 1 else if v + 1 = s then -1 / 2 else 0

/-- Adjacent rho values at the threshold sum to 1/2. -/
theorem rho_threshold_sum (s : ℕ) :
    rho (s + 1) s + rho (s + 1) (s + 1) = 1 / 2 := by
  unfold rho
  rw [if_neg (by omega), if_pos rfl, if_pos (le_refl _)]
  norm_num

/-- Identification interface: if the path expectation is
    identified with B*v and the Ramanujan sum evaluates to
    the stated quotient, both hold jointly. Neither input is
    established here. -/
theorem identification_form {expectation B v rsum N : ℝ}
    (hident : expectation = B * v)
    (heval : rsum = expectation / N) :
    expectation = B * v ∧ rsum = (B * v) / N := by
  exact ⟨hident, by rw [heval, hident]⟩

/-- Ball-excess scaling interface: a bound for q scales to
    the bound for c*q, as a form with the base bound explicit. -/
theorem claimB_scaling {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (e : ι ≃ ι) (c : ℝ)
    (h : ∑ a, q a * q (e a) ≤ ∑ a, q a ^ 2) :
    ∑ a, (c * q a) * (c * q (e a)) ≤
      ∑ a, (c * q a) ^ 2 := by
  have h1 : ∑ a, (c * q a) * (c * q (e a))
      = c ^ 2 * ∑ a, q a * q (e a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _; ring
  have h2 : ∑ a, (c * q a) ^ 2 = c ^ 2 * ∑ a, q a ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

end CollatzConjecture.RamanujanIdentificationCore
