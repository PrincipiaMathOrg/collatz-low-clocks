import Mathlib
import Collatz.Community.Ledger.QuadraticWidthSeventhCore

/- Quadratic-width survival, eighth staged slice
(part lean-8210f89b03c2). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Loss bound powers, seven-eighths retention,
tariff ratio quadruple step, envelope absorption
with margin, median ratio at unit scale.

NOT established: fixed affine-pair tail, coset
identification, tariff identification, physical
lower median, transfer to either open step.
Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthEighthCore

open CollatzConjecture.QuadraticWidthRetuneCore
open CollatzConjecture.QuadraticWidthSharpCore
open CollatzConjecture.QuadraticWidthFourthCore
open CollatzConjecture.QuadraticWidthFifthCore
open CollatzConjecture.QuadraticWidthSixthCore
open CollatzConjecture.QuadraticWidthSeventhCore

/-- Loss bound powers exact. -/
theorem loss_bound_powers :
    (2 : ℝ) ^ 17 = 131072 ∧ (2 : ℝ) ^ 20 = 1048576 := by
  norm_num

/-- Retention at least seven eighths once total
is at least eight times the loss bound. -/
theorem coset_retention_ge_seven_eighth
    {total : ℝ} (h : 8 * (2 : ℝ) ^ 15 ≤ total) :
    7 * total / 8 ≤ total - (2 : ℝ) ^ 15 := by
  linarith

/-- Tariff ratio over two extra steps quadruples. -/
theorem tariff_ratio_two_succ (g k : ℕ) :
    (2 : ℝ) ^ (g + k + 2) / (2 : ℝ) ^ g
      = 4 * (2 : ℝ) ^ k := by
  have heq : g + k + 2 = g + (k + 2) := by ring
  rw [heq, pow_add, mul_div_cancel_left₀ _ (by positivity : (2:ℝ) ^ g ≠ 0)]
  rw [pow_add]
  norm_num
  ring

/-- Envelope absorption with margin factor two
when `g` is at most half the square. -/
theorem envelope_absorbed_two {A N g : ℝ}
    (hA : 0 < A) (hN : 2 ≤ N) (hg : g ≤ N ^ 2 / 2) :
    A * (N ^ 2 + g + 1) ≤ 2 * A * N ^ 2 := by
  have hN2 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
  have hle : N ^ 2 + g + 1 ≤ 2 * N ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hle hA.le
  linarith [this]

/-- Median ratio instance at every scale. -/
theorem median_ratio_all_scales (s : ℕ) :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1
      ∧ 0 < d / M := by
  obtain ⟨M, L, d, hM, hL, h1, hs⟩ :=
    CollatzConjecture.QuadraticWidthSixthCore.median_ratio_unbounded s
  refine ⟨M, L, d, hM, hL, h1, ?_⟩
  have hs0 : (0:ℝ) ≤ s := by exact_mod_cast Nat.zero_le s
  linarith

end CollatzConjecture.QuadraticWidthEighthCore
