import Mathlib
import Collatz.Community.Ledger.DelayedVisitorLateHigh
import Collatz.Community.Ledger.WidePaidPopulation

/-! Identify the full-clock decision for every parent in the wide progression. -/
namespace CollatzConjecture.WidePaidReduction
open Function
open private no_bank from Collatz.Community.Ledger.DelayedVisitorLateHigh

/-- At the original wallet, only an affordable upper ancestor can make the old test pass. -/
theorem test_at_parent {m w j : ℕ} (hm : 1000 ≤ m) (wp : 0 < w)
    (bound : w < 2^(250*m+1)) (phase : WidePaidProgression.Phase m w)
    (address : 77+2187*j = 2^(1000*m)*w) :
    let B := 10+144*(2*j)
    TriplingMersenneSupport.S B ∧ DelayedTwentyOneVisitor.Paid (2*j) ∧
      TriplingExactWordDecision.improved (2*j) = false ∧
      (TriplingFullHorizonResidual.test4 (2*j) = true ↔
        ∃ y i : ℕ, 0 < y ∧ 196609*y ≤ B ∧ i ≤ B.log2+1 ∧ shortcutStep^[i] y = 9*B-1) := by
  intro B
  have index_eq := (WidePaidProgression.address (by omega : 1 ≤ m) phase).1
  have same : WidePaidProgression.index m w = j := by omega
  have parent_eq : WidePaidProgression.parent m w = B := by
    unfold WidePaidProgression.parent
    rw [same]
    dsimp [B]
    omega
  have prop := WidePaidPopulation.physical (by omega : 1 ≤ m) wp bound phase
  change TriplingMersenneSupport.S (WidePaidProgression.parent m w) ∧
    DelayedTwentyOneVisitor.Paid (2*WidePaidProgression.index m w) ∧
    (¬ TriplingForwardEndpointResidual.forwardTest (WidePaidProgression.parent m w)
      (9*WidePaidProgression.parent m w-1)) ∧
    (WidePaidProgression.parent m w+1).log2+5 < 3^(10*m-1) at prop
  rw [parent_eq, same] at prop
  obtain ⟨sparse, paid, miss, cap⟩ := prop
  have ternary := (WidePaidProgression.address (by omega : 1 ≤ m) phase).2
  rw [parent_eq] at ternary
  have bank_miss := no_bank hm (B := B) (by dsimp [B]; omega) ternary cap
  have bank : TriplingExactWordDecision.bank B (6*B-1) = false := by
    cases he : TriplingExactWordDecision.bank B (6*B-1) with
    | false => rfl
    | true => exact (bank_miss ((TriplingExactWordDecision.bank_iff (by dsimp [B]; omega)).mp he)).elim
  have forward : ResistantTwoBlockNative.forwardCheck B (9*B-1) = false := by
    cases he : ResistantTwoBlockNative.forwardCheck B (9*B-1) with
    | false => rfl
    | true => exact (miss ((ResistantTwoBlockNative.forwardCheck_true _ _).mp he)).elim
  have improved : TriplingExactWordDecision.improved (2*j) = false := by
    dsimp only [B] at forward bank
    unfold TriplingExactWordDecision.improved
    simp only [forward, bank, Bool.or_false, Bool.and_false]
  refine ⟨sparse, paid, improved, ?_⟩
  have decision := (DelayedPhysicalBankShare.remaining_recognizers paid improved).2.2
  rw [decision]
  exact TriplingShortAncestorResidual.shortAncestor_iff B (9*B-1)

#print axioms test_at_parent
end CollatzConjecture.WidePaidReduction
