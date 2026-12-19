import Collatz.Community.Ledger.OriginalTwoMeetingWordReduction
import Collatz.Community.Ledger.OriginalResidualMeetingSpectrum
import Collatz.Community.Ledger.OriginalThirtySevenChild

/-! # Prescribed first meetings at both ends of a lower-rank comparison

For each fixed child clock in the admissible range, every sufficiently
large parent clock occurs. The parent is in the actual fourth residual.
Both ordinary trajectories connect to their corresponding child tips.
-/
namespace CollatzConjecture.OriginalResidualPaidMeetingPairs

open Filter
open OriginalRelativeMeetingWindow (Exact)
open OriginalTwoMeetingWordReduction (First)
open OriginalPaidGateTransport (Reduction)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
set_option Elab.async false

def Pair (F H L l r : ℕ) : Prop :=
  ∃ B C, S B ∧ Residual4 B ∧ Exact B r ∧
    (L < C ∧ C%144=10 ∧ First C l) ∧ Reduction F H r B C

theorem prescribed (F H L l : ℕ) (word : 47219 ≤ l) : ∀ᶠ r in atTop, Pair F H L l r := by
  have estimate:=WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23
  filter_upwards [OriginalTwoMeetingWordReduction.prescribed estimate (by omega : 4 ≤ l)
    (OriginalResidualMeetingSpectrum.word word) F H L,eventually_ge_atTop (47219:ℕ)] with r work enough
  exact work (OriginalResidualMeetingSpectrum.word enough)

theorem twenty_six (F H L : ℕ) : ∀ᶠ r in atTop, Pair F H L 26 r := by
  have estimate:=WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23
  filter_upwards [OriginalPaidGateTransport.lift estimate (OriginalThirtySevenChild.enters L) F H,
    eventually_ge_atTop (47219:ℕ)] with r work enough
  exact work (OriginalResidualMeetingSpectrum.word enough)

#print axioms prescribed
#print axioms twenty_six
end CollatzConjecture.OriginalResidualPaidMeetingPairs
