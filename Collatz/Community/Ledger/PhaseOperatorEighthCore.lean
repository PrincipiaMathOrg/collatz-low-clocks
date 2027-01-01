import Mathlib
import Collatz.Community.Ledger.PhaseOperatorSeventhCore

/- Phase operator, eighth staged slice
(part lean-a180ed46b4d7). Staged-remainder claiming
under clean-pool exhaustion disclosed; critic steer
disclosed, no buyer claim.
Jensen fourth power exact, reciprocal square,
thirds other pair, mean-gap lower bound.
NOT established: operator T, thirds bijection,
T(A Fbar)=Fbar, transfer. Collatz not proved. -/

namespace CollatzConjecture.PhaseOperatorEighthCore

open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore

theorem jensen_factor_fourth :
    (25275 / 23569 : ℝ) ^ 4
      = 408098179156640625 / 308577762476013121 := by
  norm_num

theorem jensen_reciprocal_sq_lt_one :
    (23569 / 25275 : ℝ) ^ 2 < 1 := by
  norm_num

theorem thirds_pair_sum_02 (N : ℕ) :
    ((Finset.range (3 * N)).filter
        (fun u => u % 3 = 0)).card
      + ((Finset.range (3 * N)).filter
          (fun u => u % 3 = 2)).card
      = 2 * N := by
  rw [thirds_count_zero, thirds_count_two]
  ring

theorem mean_gap_lambda_ge {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) {lam M : ℝ} (hm : 0 < s.card)
    (hlam : lam - 1 = (∑ i ∈ s, gap i) / s.card)
    (hbound : ∑ i ∈ s, |gap i| ≤ 3 * s.card * M) :
    -3 * M ≤ lam - 1 := by
  have h := mean_gap_lambda_abs s gap hm hlam hbound
  have h2 := neg_le_of_abs_le h
  linarith

theorem jensen_pow_succ_gt {n : ℕ} (hn : 1 ≤ n) :
    (25275 / 23569 : ℝ) ^ n
      < (25275 / 23569) ^ (n + 1) := by
  rw [pow_succ]
  have hpos : (0:ℝ) < (25275 / 23569) ^ n := by positivity
  nlinarith

end CollatzConjecture.PhaseOperatorEighthCore
