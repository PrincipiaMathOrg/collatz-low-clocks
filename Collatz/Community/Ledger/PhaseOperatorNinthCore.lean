import Mathlib
import Collatz.Community.Ledger.PhaseOperatorEighthCore

/- Phase operator, ninth staged slice
(part lean-a180ed46b4d7). Staged-remainder claiming
under clean-pool exhaustion disclosed; critic steer
disclosed, no buyer claim.
Jensen fifth power exact, reciprocal cube,
thirds pair 1+2, mean-gap two-sided package.
NOT established: operator T, thirds bijection,
T(A Fbar)=Fbar, transfer. Collatz not proved. -/

namespace CollatzConjecture.PhaseOperatorNinthCore

open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore
open CollatzConjecture.PhaseOperatorEighthCore

theorem jensen_factor_fifth :
    (25275 / 23569 : ℝ) ^ 5
      = 10314681478184091796875 / 7272869283797153248849 := by
  norm_num

theorem jensen_reciprocal_cube_lt_one :
    (23569 / 25275 : ℝ) ^ 3 < 1 := by
  norm_num

theorem thirds_pair_sum_12 (N : ℕ) :
    ((Finset.range (3 * N)).filter
        (fun u => u % 3 = 1)).card
      + ((Finset.range (3 * N)).filter
          (fun u => u % 3 = 2)).card
      = 2 * N := by
  rw [thirds_count_one, thirds_count_two]
  ring

theorem mean_gap_lambda_two_sided {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) {lam M : ℝ} (hm : 0 < s.card)
    (hlam : lam - 1 = (∑ i ∈ s, gap i) / s.card)
    (hbound : ∑ i ∈ s, |gap i| ≤ 3 * s.card * M) :
    -3 * M ≤ lam - 1 ∧ lam - 1 ≤ 3 * M := by
  exact ⟨mean_gap_lambda_ge s gap hm hlam hbound,
    CollatzConjecture.PhaseOperatorSeventhCore.mean_gap_lambda_le s gap hm hlam hbound⟩

theorem jensen_pow_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (25275 / 23569) ^ n :=
  one_le_pow₀ (by norm_num)

end CollatzConjecture.PhaseOperatorNinthCore
