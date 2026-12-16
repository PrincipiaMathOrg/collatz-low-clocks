import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Row314Cell27Middle

/-! Cell 27 at the buyer-specific rank. The same cheaper companion-six buyer
prevents promotion in both the inherited and the buyer-specific alternatives. -/
namespace CollatzConjecture.Row314Cell27Buyer

open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight)
open ThreeHeightSixGateCertificates (value)
open Row314Cell27TwoFloor (caller index)
open Row314Cell27Middle (Cut)
open private actual_buyer base_keep index_five from Collatz.Community.Ledger.Row314Cell27Middle
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem buyer_kept (L z : ℕ) : Row314BuyerFootprints.Kept L (value caller z) := by
  obtain ⟨cheap, edge⟩ := actual_buyer z
  refine ⟨base_keep z, fun promoted => promoted.2.2.2.2.elim ?_ ?_⟩
  · exact fun allowed => allowed (Or.inl ⟨_, Or.inl cheap, edge⟩)
  · exact fun unblocked => unblocked (Or.inl ⟨_, Or.inl cheap, edge⟩)

theorem buyer_explicit (L z : ℕ) : Row314BuyerFootprints.Explicit L (index z) := by
  refine ⟨Or.inr ⟨index_five z, ?_⟩, (Row314Cell27Middle.middle_explicit z).2⟩
  change Row314BuyerFootprints.Kept L (82 + 288 * index z)
  rw [← Row314Cell27TwoFloor.caller_index]
  exact buyer_kept L z

theorem pay {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Goal (weight L) P (index z) :=
  Row314Cell27Middle.family_paid inv z

/-- Retain any additional height-two guard at the actual Buyer weight. -/
theorem restrict_height_two {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (guard : ℕ → Prop) :
    (∀ h, h % 8 = 7 → Row314BuyerFootprints.Kept L (parent h) →
      guard h → Goal (weight L) P h) ↔
    (∀ h, h % 8 = 7 → Row314BuyerFootprints.Kept L (parent h) →
      guard h → ¬Cut h → Goal (weight L) P h) := by
  constructor
  · intro old h phase kept hit _
    exact old h phase kept hit
  · intro remaining h phase kept hit
    by_cases cut : Cut h
    · obtain ⟨z, rfl⟩ := cut
      exact pay inv z
    · exact remaining h phase kept hit cut

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Row314CommonRank.Paid (weight L) h → ¬Cut h → Goal (weight L) P h

theorem remaining_iff (L : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BuyerFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h ⟨tight, special, six, checked⟩ paid _
    exact old h tight special six paid checked
  · intro remaining h tight special six paid checked
    by_cases cut : Cut h
    · obtain ⟨z, rfl⟩ := cut
      exact pay inv z
    · exact remaining h ⟨tight, special, six, checked⟩ paid cut

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (remaining_iff L invariant)

#print axioms buyer_explicit
#print axioms restrict_height_two
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Cell27Buyer
