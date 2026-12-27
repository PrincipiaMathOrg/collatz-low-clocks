import Mathlib
import Collatz.Community.Ledger.PhaseOperatorEighteenthCore

/- Phase operator staged slice 19 (lean-a180ed46b4d7).
Staged-remainder disclosed; critic steer disclosed, no buyer claim.
Jensen power 15 exact, reciprocal, thirds pair, iterates >=1.
NOT established: T, bijection, T(A Fbar)=Fbar, transfer. Not proved. -/

namespace CollatzConjecture.PhaseOperatorNineteenthCore
open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore
open CollatzConjecture.PhaseOperatorEighthCore

theorem jensen_factor_pow :
    (25275 / 23569 : ℝ) ^ 15 = 1097406337591453482949544282335436828129953379742801189422607421875 / 384695712489569075081173239239667344868951396847922234954234904049 := by norm_num

theorem jensen_reciprocal_pow_lt_one :
    (23569 / 25275 : ℝ) ^ 15 < 1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem thirds_pair_sum (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 0)).card
      + ((Finset.range (3 * N)).filter (fun u => u % 3 = 2)).card
      = 2 * N := by
  rw [thirds_count_zero, thirds_count_two]
  ring

theorem jensen_pow_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (25275 / 23569) ^ n := one_le_pow₀ (by norm_num)

end CollatzConjecture.PhaseOperatorNineteenthCore
