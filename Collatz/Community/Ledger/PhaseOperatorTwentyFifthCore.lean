import Mathlib
import Collatz.Community.Ledger.PhaseOperatorTwentyFourthCore

/- Phase operator staged slice 25 (lean-a180ed46b4d7).
Staged-remainder disclosed; critic steer disclosed, no buyer claim.
Jensen power 21 exact, reciprocal, thirds pair, iterates >=1.
NOT established: T, bijection, T(A Fbar)=Fbar, transfer. Not proved. -/

namespace CollatzConjecture.PhaseOperatorTwentyFifthCore
open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore
open CollatzConjecture.PhaseOperatorSeventhCore
open CollatzConjecture.PhaseOperatorEighthCore

theorem jensen_factor_pow :
    (25275 / 23569 : ℝ) ^ 21 = 286097754736619107972660474827570245595628678162685780412930901320578414015471935272216796875 / 65942329400422619295362751262506487194011076676986064738556246289634751756700985580499205969 := by norm_num

theorem jensen_reciprocal_pow_lt_one :
    (23569 / 25275 : ℝ) ^ 21 < 1 := by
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

end CollatzConjecture.PhaseOperatorTwentyFifthCore
