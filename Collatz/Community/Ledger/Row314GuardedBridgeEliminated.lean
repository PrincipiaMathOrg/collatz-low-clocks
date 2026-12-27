import Collatz.Community.Ledger.Row314GuardedBridgeNoMark
import Collatz.Community.Ledger.Row314GuardedBridgeNoShield
import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.Row314GuardedBridgeEliminated

open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Ray40Expanded (caller)
open Row314Ray40ThreeGates (Funded Remaining)

/-- Both original source tariff branches are impossible on the guarded
binary bridge. -/
theorem no_source_on_bridge (t : ℕ) : ¬Source (2^24*t) := fun hit =>
  Row314GuardedBridgeNoMark.no_mark_on_guarded_bridge t
    (Row314GuardedBridgeNoShield.mark_of_source hit)

/-- The remaining callback now needs only indices outside this bridge,
with the other original guards and the original rank. -/
def OffBridgeRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2:ℕ)^24∣h → Source h → ¬Purchased (parent h) →
    (∀ s, parent h=value caller s → ¬Funded s) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff_off_bridge {P : ℕ → Prop} : Remaining P ↔ OffBridgeRemaining P := by
  constructor
  · intro remaining h _
    exact remaining h
  · intro off h source
    by_cases bridge : (2:ℕ)^24∣h
    · obtain ⟨t,rfl⟩ := bridge
      exact (no_source_on_bridge t source).elim
    · exact off h bridge source

theorem open_steps_iff_off_bridge :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OffBridgeRemaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans remaining_iff_off_bridge

#print axioms no_source_on_bridge
#print axioms remaining_iff_off_bridge
#print axioms open_steps_iff_off_bridge
end CollatzConjecture.Row314GuardedBridgeEliminated
