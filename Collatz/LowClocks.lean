import Collatz.Community.Ledger.TriplingDepthSevenReduction
import Collatz.Community.Ledger.TriplingClockSevenFourthReduction

/-!
# The Collatz conjecture from the low clocks

The main theorem of this repository: the official statement of the Collatz conjecture (`Challenge.lean`, from
DeepMind's formal-conjectures) follows from one explicit open hypothesis, `RemainingLowClocks`.

`RemainingLowClocks` asks for the tripling comparison `ReachesOne u ↔ ReachesOne v` at every remaining parent `b`:
`b = 2^d u`, `3^D u = 1 + 2^g v` (`TriplingFiniteUpperParameters`), clock `g ≤ 7`, depth `d ≤ 6`, minus the clock-7
families already closed, assuming the induction hypothesis below `b` at the constructed rank
`TriplingDepthSevenPriceBank.rank` (R6). Every clock `g ≥ 8` and every depth `d ≥ 7` is proved.

The reduction was built by many contributors on Principia (https://principia-math.com); see AUTHORS.md.
`RemainingLowClocks` is open, so this repository does not prove the Collatz conjecture.
-/

namespace CollatzConjecture.LowClocks

open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank

/-- The baseline weight of the tripling induction is compatible. -/
theorem baseline_compatible : TriplingRaisedWeightCompatible extendedTriplingWeight :=
  extendedTriplingWeight_compatible

/-- The open hypothesis (R6): the remaining low-clock comparisons at the rank built on the baseline weight. -/
def RemainingLowClocks : Prop :=
  ∀ b d u g v, 0 < b → b % 9 = 1 → b % 4 ≠ 1 → b % 512 ≠ 192 → d ≤ 6 →
    TriplingFiniteUpperParameters b d u g v → g ≤ 7 →
    ¬ (g = 7 ∧ (triplingFiniteUpperPhase d u = 3 ∨ (d = 2 ∧ triplingFiniteUpperPhase d u = 4))) →
    TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank extendedTriplingWeight) ReachesOne b →
    (ReachesOne u ↔ ReachesOne v)

/-- **Main theorem.** The official Collatz statement follows from the remaining low-clock comparisons. -/
theorem collatz_conjecture_of_remainingLowClocks (h : RemainingLowClocks) (n : ℕ) (hn : n > 0) :
    ∃ m, collatzStep^[m] n = 1 :=
  TriplingDepthSevenReduction.collatz_of_remaining_low_profiles baseline_compatible h n hn

/-- The same reduction for every compatible base weight (R6, `TriplingDepthSevenReduction`). -/
theorem collatz_conjecture_of_lowClocks_at {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (h : ∀ b d u g v, 0 < b → b % 9 = 1 → b % 4 ≠ 1 → b % 512 ≠ 192 → d ≤ 6 →
      TriplingFiniteUpperParameters b d u g v → g ≤ 7 →
      ¬ (g = 7 ∧ (triplingFiniteUpperPhase d u = 3 ∨ (d = 2 ∧ triplingFiniteUpperPhase d u = 4))) →
      TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  TriplingDepthSevenReduction.collatz_of_remaining_low_profiles hb h n hn

/-- The earlier frozen reduction (R5, `TriplingClockSevenFourthReduction`): clock `g ≤ 7`, depth `d ≤ 7`. -/
theorem collatz_conjecture_of_lowClocks_R5 {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (h : ∀ b d u g v, 0 < b → b % 9 = 1 → b % 4 ≠ 1 → b % 512 ≠ 192 → d ≤ 7 →
      TriplingFiniteUpperParameters b d u g v → g ≤ 7 →
      (d = 7 → triplingFiniteUpperPhase d u = 9 ∧ g ≤ 7) →
      ¬ (g = 7 ∧ (triplingFiniteUpperPhase d u = 3 ∨ (d = 2 ∧ triplingFiniteUpperPhase d u = 4))) →
      TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  TriplingClockSevenFourthReduction.collatz_of_remaining_low_profiles hb h n hn

end CollatzConjecture.LowClocks
