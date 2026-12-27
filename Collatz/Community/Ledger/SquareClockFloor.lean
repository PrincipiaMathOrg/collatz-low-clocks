import Collatz.Community.Ledger.BandCeiling

/-!
# No checkable positive-wallet member of the square-clock residual (think-3f122af94218)

`BandCeiling.ClockResidualH H B` is `ResidualBand B ∧ ¬ ClockPair H B`, where an arm pays if
its shortcut orbit reaches a positive value `v` with `196609 * v ≤ B` within `H B` steps.

For `B ≥ 196609` an arm that reaches `1` pays, so a positive-wallet member of
`ClockResidualH H` needs an arm (`B` or `9B-1`) that does not reach `1` within `H B` steps.

`VerifiedBelow X D` (an explicit hypothesis, NOT proved here) says every positive `n < X`
reaches `1` within `D` shortcut steps. Published computer verifications of convergence
(e.g. Barina, J. Supercomputing 2021, all n < 2^68) are of this kind for a modest `D`.
Any `D ≤ 196609^2` suffices below, which is far above all known delay records. Under it, no
`B` with `196609 ≤ B` and `9B-1 < X` lies in `ClockResidual`. So a member of
`S♯ ∩ ClockResidual` absent from `E` (alternative (a) of think-3f122af94218) cannot be
exhibited by any finite search below `X`.
-/

namespace CollatzConjecture.SquareClockFloor

open CollatzConjecture CollatzConjecture.BandCeiling Function

/-- External hypothesis shape: every positive `n < X` reaches `1` within `D` shortcut steps. -/
def VerifiedBelow (X D : ℕ) : Prop :=
  ∀ n, 0 < n → n < X → ∃ j ≤ D, shortcutStep^[j] n = 1

/-- Above the wallet threshold, reaching `1` within the clock pays the clock. -/
theorem clockPays_of_reach {H B x j : ℕ} (hB : 196609 ≤ B) (hj : j ≤ H)
    (h : shortcutStep^[j] x = 1) : ClockPays H B x :=
  ⟨j, hj, by omega, by omega⟩

/-- Any horizon `H`: verified convergence within `H B` steps on both arms clears `B`. -/
theorem not_clockResidualH_of_verified {X D B : ℕ} (H : ℕ → ℕ) (hv : VerifiedBelow X D)
    (hB : 196609 ≤ B) (hX : 9 * B - 1 < X) (hD : D ≤ H B) : ¬ ClockResidualH H B := by
  intro h
  apply h.2
  obtain ⟨j, hj, hj1⟩ := hv B (by omega) (by omega)
  obtain ⟨k, hk, hk1⟩ := hv (9 * B - 1) (by omega) hX
  exact ⟨clockPays_of_reach hB (hj.trans hD) hj1, clockPays_of_reach hB (hk.trans hD) hk1⟩

/-- The square clock: any step bound `D ≤ 196609^2` works for every positive-wallet `B`. -/
theorem not_clockResidual_of_verified {X D B : ℕ} (hv : VerifiedBelow X D)
    (hD : D ≤ 196609 ^ 2) (hB : 196609 ≤ B) (hX : 9 * B - 1 < X) : ¬ ClockResidual B :=
  not_clockResidualH_of_verified (fun B => B ^ 2) hv hB hX
    (hD.trans (Nat.pow_le_pow_left hB 2))

/-- Contrapositive form, with no hypothesis: a positive-wallet member of `ClockResidual` has an
arm that does not reach `1` within `B^2` shortcut steps. -/
theorem slow_arm_of_clockResidual {B : ℕ} (hB : 196609 ≤ B) (h : ClockResidual B) :
    (¬ ∃ j ≤ B ^ 2, shortcutStep^[j] B = 1) ∨
      (¬ ∃ j ≤ B ^ 2, shortcutStep^[j] (9 * B - 1) = 1) := by
  by_contra hc
  push_neg at hc
  obtain ⟨⟨j, hj, hj1⟩, ⟨k, hk, hk1⟩⟩ := hc
  exact h.2 ⟨clockPays_of_reach hB hj hj1, clockPays_of_reach hB hk hk1⟩

end CollatzConjecture.SquareClockFloor
