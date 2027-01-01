import Mathlib
import Collatz.Community.Ledger.PhaseOperatorFifthCore

/- Phase operator, sixth staged slice
(part lean-a180ed46b4d7). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Jensen factor iterates strictly above one, exact
square, thirds classes summing to the full range,
and two-sided mean-gap lambda bound.

NOT established: operator T, thirds bijection for
actual operator, T(A Fbar)=Fbar identification,
transfer to either open step. Collatz not proved. -/

namespace CollatzConjecture.PhaseOperatorSixthCore

open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore

/-- Jensen factor iterates are strictly above one
for every positive iterate count. -/
theorem jensen_pow_gt_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) < (25275 / 23569) ^ n := by
  have hn' : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (1 : ℝ) < 1 + n * (1706 / 23569 : ℝ) := by
        have hslope : (0 : ℝ) < 1706 / 23569 := by norm_num
        have hpos := mul_pos hn' hslope
        linarith
    _ ≤ (25275 / 23569) ^ n := jensen_bernoulli n

/-- Exact square of the Jensen factor. -/
theorem jensen_factor_sq :
    (25275 / 23569 : ℝ) ^ 2 = 638825625 / 555497761 := by
  norm_num

/-- The three thirds classes below `3N` sum to the
full range count. -/
theorem thirds_sum (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 0)).card
      + ((Finset.range (3 * N)).filter
          (fun u => u % 3 = 1)).card
      + ((Finset.range (3 * N)).filter
          (fun u => u % 3 = 2)).card
      = 3 * N := by
  rw [thirds_count_zero, thirds_count_one, thirds_count_two]
  ring

/-- Two-sided mean-gap lambda bound: absolute sum
bound gives both signs. -/
theorem mean_gap_lambda_abs {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) {lam M : ℝ} (hm : 0 < s.card)
    (hlam : lam - 1 = (∑ i ∈ s, gap i) / s.card)
    (hbound : ∑ i ∈ s, |gap i| ≤ 3 * s.card * M) :
    |lam - 1| ≤ 3 * M := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hm
  have hsum : |∑ i ∈ s, gap i| ≤ 3 * s.card * M :=
    le_trans (Finset.abs_sum_le_sum_abs gap s) hbound
  rw [hlam, abs_div, abs_of_pos hcard,
    div_le_iff₀ hcard]
  convert hsum using 1
  ring

/-- Convex averaging excess is strict for interior
weights: the average strictly exceeds one. -/
theorem jensen_convex_strict {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    (1 : ℝ) < t * (25275 / 23569) + (1 - t) * 1 := by
  have h := jensen_convex_excess (le_of_lt ht) ht1
  have hslope : (0 : ℝ) < 1706 / 23569 := by norm_num
  have hpos := mul_pos ht hslope
  linarith

end CollatzConjecture.PhaseOperatorSixthCore
