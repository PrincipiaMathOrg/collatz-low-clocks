import Mathlib
import Collatz.Community.Ledger.PhaseOperatorSixthCore

/- Phase operator, seventh staged slice
(part lean-a180ed46b4d7). Staged-remainder claiming
under clean-pool exhaustion disclosed; critic steer
disclosed, no buyer claim.

Jensen factor reciprocal and cube, iterate
monotonicity, two thirds classes, one-sided
mean-gap bound, exact convex excess.

NOT established: operator T, thirds bijection for
actual operator, T(A Fbar)=Fbar identification,
transfer to either open step. Collatz not proved. -/

namespace CollatzConjecture.PhaseOperatorSeventhCore

open CollatzConjecture.PhaseOperatorCore
open CollatzConjecture.PhaseOperatorSharpCore
open CollatzConjecture.PhaseOperatorFourthCore
open CollatzConjecture.PhaseOperatorFifthCore
open CollatzConjecture.PhaseOperatorSixthCore

/-- Reciprocal Jensen factor is strictly below one:
no one-step contraction at the reciprocal rate. -/
theorem jensen_reciprocal_lt_one :
    (23569 / 25275 : ℝ) < 1 := by norm_num

/-- Exact cube of the Jensen factor. -/
theorem jensen_factor_cube :
    (25275 / 23569 : ℝ) ^ 3
      = 16146317671875 / 13092526729009 := by
  norm_num

/-- Jensen iterates are monotone in the count. -/
theorem jensen_pow_mono {m n : ℕ} (h : m ≤ n) :
    (25275 / 23569 : ℝ) ^ m
      ≤ (25275 / 23569 : ℝ) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

/-- Two of the three thirds classes below `3N`
together count `2N`. -/
theorem thirds_pair_sum (N : ℕ) :
    ((Finset.range (3 * N)).filter
        (fun u => u % 3 = 0)).card
      + ((Finset.range (3 * N)).filter
          (fun u => u % 3 = 1)).card
      = 2 * N := by
  rw [thirds_count_zero, thirds_count_one]
  ring

/-- One-sided mean-gap bound from the two-sided
absolute bound. -/
theorem mean_gap_lambda_le {ι : Type*} (s : Finset ι)
    (gap : ι → ℝ) {lam M : ℝ} (hm : 0 < s.card)
    (hlam : lam - 1 = (∑ i ∈ s, gap i) / s.card)
    (hbound : ∑ i ∈ s, |gap i| ≤ 3 * s.card * M) :
    lam - 1 ≤ 3 * M :=
  le_trans (le_abs_self _)
    (mean_gap_lambda_abs s gap hm hlam hbound)

/-- Exact convex excess over one. -/
theorem jensen_convex_excess_exact (t : ℝ) :
    t * (25275 / 23569) + (1 - t) * 1
      = 1 + t * (1706 / 23569) := by
  field_simp
  ring

end CollatzConjecture.PhaseOperatorSeventhCore
