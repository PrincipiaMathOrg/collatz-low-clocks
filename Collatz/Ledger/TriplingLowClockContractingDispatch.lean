import Collatz.Ledger.TriplingContractingLongMixed
import Collatz.Ledger.TriplingContractingStableTail
import Collatz.Ledger.TriplingContractingPredecessor

namespace CollatzConjecture

def TriplingLowClockContractingDispatchCovered (b : ℕ) : Prop :=
  (0 < b ∧ 8 ^ 9 ∣ 5 * b - 1) ∨
  TriplingLowClockContractingEntry
    (fun b x => TriplingContractingReturnCovered b x ∨ TriplingContractingLongMixedCovered b x ∨
      TriplingContractingAdjacentStableCovered b x ∨ TriplingContractingStableTailCovered b x ∨
      TriplingContractingPredecessorCovered b x) b

theorem triplingAgreement_of_lowClockContractingDispatchCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockContractingDispatchCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases h with ⟨hb, hprefix⟩ | h
  · exact triplingAgreement_of_contractingStableTailCovered hp hW
      (triplingContractingStableTailCovered_of_nine hb le_rfl hprefix) hbelow
  refine triplingAgreement_of_lowClockContractingEntry hp hW ?_ hadm h hbelow
  intro _ _ hterminal hsmall
  rcases hterminal with hterminal | hterminal | hterminal | hterminal | hterminal
  · exact triplingAgreement_of_contractingReturnCovered hp hW hterminal hsmall
  · exact triplingAgreement_of_contractingLongMixedCovered hp hW hterminal hsmall
  · exact triplingAgreement_of_contractingAdjacentStableCovered hp hW hterminal hsmall
  · exact triplingAgreement_of_contractingStableTailCovered hp hW hterminal hsmall
  · exact triplingAgreement_of_contractingPredecessorCovered hp hW hterminal hsmall

#print axioms triplingAgreement_of_lowClockContractingDispatchCovered

end CollatzConjecture
