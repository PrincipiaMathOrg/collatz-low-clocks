import Mathlib
import Collatz.Community.Ledger.PhaseOperatorTwentyNinthCore

/- Phase operator staged slice 30 (lean-a180ed46b4d7).
Staged-remainder disclosed; critic steer disclosed, no buyer claim.
Jensen power 26 exact, reciprocal, thirds pair, iterates >=1.
NOT established: T, bijection, T(A Fbar)=Fbar, transfer. Not proved. -/

namespace CollatzConjecture.PhaseOperatorThirtiethCore
open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore
open CollatzConjecture.PhaseOperatorEighthCore

theorem jensen_factor_pow :
    (25275 / 23569 : ℝ) ^ 26 = 2951007211731860131097850384035770761174440316712262427967483458437444036401322566831595395342446863651275634765625 / 479589941998367617209864679204377592590442143835454006804847041863506858864145431640666399559565594484453163179681 := by norm_num

theorem jensen_reciprocal_pow_lt_one :
    (23569 / 25275 : ℝ) ^ 26 < 1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem thirds_pair_sum (N : ℕ) :
    ((Finset.range (3 * N)).filter (fun u => u % 3 = 0)).card
      + ((Finset.range (3 * N)).filter (fun u => u % 3 = 1)).card
      = 2 * N := by
  rw [thirds_count_zero, thirds_count_one]
  ring

theorem jensen_pow_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (25275 / 23569) ^ n := one_le_pow₀ (by norm_num)

end CollatzConjecture.PhaseOperatorThirtiethCore
