import Mathlib
import Collatz.Community.Ledger.PhaseOperatorTwentyEighthCore

/- Phase operator staged slice 29 (lean-a180ed46b4d7).
Staged-remainder disclosed; critic steer disclosed, no buyer claim.
Jensen power 25 exact, reciprocal, thirds pair, iterates >=1.
NOT established: T, bijection, T(A Fbar)=Fbar, transfer. Not proved. -/

namespace CollatzConjecture.PhaseOperatorTwentyNinthCore
open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore
open CollatzConjecture.PhaseOperatorEighthCore

theorem jensen_factor_pow :
    (25275 / 23569 : ℝ) ^ 25 = 116755972768817413693287849022186775911946204419871906151037921204251000451090902743089827708899974822998046875 / 20348336458838627740246284492527370384422001096162501879793247140884503324882066767392184630640485149325519249 := by norm_num

theorem jensen_reciprocal_pow_lt_one :
    (23569 / 25275 : ℝ) ^ 25 < 1 := by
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

end CollatzConjecture.PhaseOperatorTwentyNinthCore
