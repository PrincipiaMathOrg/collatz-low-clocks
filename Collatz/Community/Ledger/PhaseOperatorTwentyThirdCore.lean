import Mathlib
import Collatz.Community.Ledger.PhaseOperatorTwentySecondCore

/- Phase operator staged slice 23 (lean-a180ed46b4d7).
Staged-remainder disclosed; critic steer disclosed, no buyer claim.
Jensen power 19 exact, reciprocal, thirds pair, iterates >=1.
NOT established: T, bijection, T(A Fbar)=Fbar, transfer. Not proved. -/

namespace CollatzConjecture.PhaseOperatorTwentyThirdCore
open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore
open CollatzConjecture.PhaseOperatorEighthCore

theorem jensen_factor_pow :
    (25275 / 23569 : ℝ) ^ 19 = 447849528166029826954202838728597096579569234034226132386174867860972881317138671875 / 118708542194146880270436861873339732856296925158958588023105004539585807181500026929 := by norm_num

theorem jensen_reciprocal_pow_lt_one :
    (23569 / 25275 : ℝ) ^ 19 < 1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem thirds_pair_sum (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 1)).card
      + ((Finset.range (3 * N)).filter (fun u => u % 3 = 2)).card
      = 2 * N := by
  rw [thirds_count_one, thirds_count_two]
  ring

theorem jensen_pow_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (25275 / 23569) ^ n := one_le_pow₀ (by norm_num)

end CollatzConjecture.PhaseOperatorTwentyThirdCore
