import Collatz.Community.Ledger.Row314BoardM331ExactPrice
import Collatz.Community.Ledger.Row314BoardPrefix21Exact

namespace CollatzConjecture.Row314BoardM331ExactPriceClient
open Row314BoardMarkedOrigin (issuer stock)
open Row314BoardPrefixRepresentatives (input markedIndex shieldIndex)
open Row314BoardOriginalRemaining (Family Required)
open Row314CrossedFloorBatchCriterion (Remaining)

theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔
      (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family P i) ∧
      (∀ s, ¬Row314PaidCrossed.PaidCrossed stock (issuer s) → Required P (input (markedIndex s))) ∧
      (∀ t, t%2=1 ∨ t%4=0 → Required P (input (shieldIndex t))) := by
  rw [Row314BoardPrefix21Exact.remaining_iff inv]
  exact ⟨fun ⟨early,marks,gates⟩ => ⟨early,fun s un => marks s un
    (Row314BoardM331NoBatchExtra.no_extra s),gates⟩,
    fun ⟨early,marks,gates⟩ => ⟨early,fun s un _ => marks s un,gates⟩⟩

#print axioms original
end CollatzConjecture.Row314BoardM331ExactPriceClient
