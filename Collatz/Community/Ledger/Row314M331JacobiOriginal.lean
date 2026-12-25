import Collatz.Community.Ledger.Row314M331Trit921
import Collatz.Community.Ledger.Row314BoardM331ExactPrice

namespace CollatzConjecture.Row314M331JacobiOriginal
open Row314BoardMarkedOrigin (issuer stock)
open Row314BoardPrefixRepresentatives (buyer input markedIndex)
open Row314BoardOriginalRemaining (Family Required)
open Row314M331JacobiPorts (height lower upper)
open Row314JacobiTwoPort (Coupon)

theorem physical_921 {P : ℕ → Prop} (inv : ∀ t, P t ↔ P (shortcutStep t)) (n : ℕ)
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (921+6561*n)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (921+6561*n))) :=
  Row314BoardM331ExactPrice.physical inv _ (Row314M331Trit921.paid n) below

theorem remaining_issuers (P : ℕ → Prop) : Family P 28 ↔
    ∀ s, s % 6561 ≠ 921 → ¬Row314PaidCrossed.PaidCrossed stock (issuer s) →
      Required P (input (markedIndex s)) := by
  rw [Row314BoardM331ExactPrice.original_tile]
  constructor
  · intro all s _; exact all s
  · intro unresolved s unpaid
    by_cases hit : s % 6561 = 921
    · obtain ⟨n,rfl⟩ : ∃ n, s = 921+6561*n := ⟨s/6561, by omega⟩
      exact False.elim (unpaid (Row314M331Trit921.paid n))
    · exact unresolved s hit unpaid

theorem tile_of_readings (P : ℕ → Prop)
    (table : ∀ s, s % 6561 ≠ 921 → ∀ a b : Bool,
      Coupon stock (height s) (lower s) (upper s) (a = true) (b = true)) : Family P 28 := by
  apply (remaining_issuers P).mpr
  intro s other unpaid
  exact False.elim (unpaid (Row314M331JacobiPorts.funded (table s other)))

#print axioms physical_921
#print axioms remaining_issuers
#print axioms tile_of_readings
end CollatzConjecture.Row314M331JacobiOriginal
