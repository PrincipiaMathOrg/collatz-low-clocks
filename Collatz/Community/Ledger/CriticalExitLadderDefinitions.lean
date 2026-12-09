import Mathlib
import Collatz.Ledger.ShortcutReturnBand
import Collatz.Ledger.ShortcutCriticalEntryTail

namespace CollatzConjecture.CriticalExitLadder

open MeasureTheory Filter Function
open scoped Topology ENNReal

noncomputable def decayExponent : ℝ := Real.log (100 / 99 : ℝ) / Real.log 2

def logTailConstant : ℝ := 1000000

noncomputable def badLogCutoffsOf (x : ℕ → ℕ) (D : ℕ → ℝ) : Set ℝ :=
  {u | ∃ t : ℕ, (x t : ℝ) ≤ Real.exp u ∧
    (∀ j > t, Real.exp u < (x j : ℝ)) ∧ ¬ ∀ j > t, D t < D j}

theorem decayExponent_pos : 0 < decayExponent := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem logTailConstant_pos : 0 < logTailConstant := by norm_num [logTailConstant]

end CollatzConjecture.CriticalExitLadder

/-! Precise target for synchronization of coefficient-critical physical exits.
No claim of a new predecessor-mass gain or exclusion of an escaping orbit is
part of these definitions. -/

namespace CollatzConjecture.CriticalExitLadder

open MeasureTheory Filter Function
open scoped Topology ENNReal

/-- The cutoff is physical: its actual last visited state is a strict
minimum of coefficient drift over all its later clocks. -/
def CriticalTrueExit (n R : ℕ) : Prop :=
  ∃ t : ℕ, shortcutStep^[t] n ≤ R ∧
    (∀ j > t, R < shortcutStep^[j] n) ∧
    ∀ j > t, shortcutParityDrift t n < shortcutParityDrift j n

/-- Logarithmic real cutoffs whose genuine last exit fails coefficient
criticality. Real cutoffs and their integer floors have the same last exit. -/
noncomputable def badLogCutoffs (n : ℕ) : Set ℝ :=
  badLogCutoffsOf (fun t => shortcutStep^[t] n) (fun t => shortcutParityDrift t n)

def AdmissibleLadders (A : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, 0 < A i j) ∧
  (∀ i, Tendsto (A i) atTop atTop) ∧
  ∀ i, Summable (fun j => (A i j) ^ (-decayExponent))

/-- One complete task: an actual, quantitative all-cutoff exceptional law
and countable synchronization. There is no supplied orbit tail estimate,
record cover, phase bound or independent-parity hypothesis. -/
structure Package : Prop where
  exponent_positive : 0 < decayExponent
  logarithmic_tail : ∀ n : ℕ, 0 < n → HasUnboundedOrbit n →
    ∃ X0 : ℝ, 4 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      volume (badLogCutoffs n ∩ Set.Ici (Real.log X)) ≤
        ENNReal.ofReal (logTailConstant * X ^ (-decayExponent))
  common_log_phase : ∀ A : ℕ → ℕ → ℝ, AdmissibleLadders A →
    ∀ᵐ δ ∂(volume.restrict (Set.Ioo 0 (Real.log 2))),
      ∀ n : ℕ, 0 < n → HasUnboundedOrbit n → ∀ i : ℕ,
        ∀ᶠ j : ℕ in atTop,
          CriticalTrueExit n ⌊Real.exp δ * A i j⌋₊
  common_phase : ∀ A : ℕ → ℕ → ℝ, AdmissibleLadders A →
    ∃ θ : ℝ, 1 < θ ∧ θ < 2 ∧
      ∀ n : ℕ, 0 < n → HasUnboundedOrbit n → ∀ i : ℕ,
        ∀ᶠ j : ℕ in atTop, CriticalTrueExit n ⌊θ * A i j⌋₊

end CollatzConjecture.CriticalExitLadder
