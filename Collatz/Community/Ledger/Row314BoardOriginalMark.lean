import Collatz.Community.Ledger.Row314BoardMarkedEquivalence
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314BoardOriginalMark

open Row314CommonRank (parent)
open Row314BoardMarkedOrigin (issuer stock)
open Row314BoardPrefixRepresentatives (input buyer markedIndex shieldIndex marked_off_shield)
open Row314NestedSiblingRule (Mark)
open Row314BoardOriginalRemaining (Required Family)
open Row314CrossedFloorBatchCriterion (Remaining)
open private Extra H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem outside_H (s : ℕ) : ¬H (issuer s) := by
  rintro ⟨j,eqn⟩
  change 82+288*(80509935+127401984*s) =
    8683214126995215154+398899581594900627456*(29990+131072*j) at eqn
  omega

/-- Full original marked predicate at this buyer, with the original source stock. -/
theorem mark_iff (s : ℕ) : Mark Extra (buyer (markedIndex s)) ↔
    ¬ Row314PaidCrossed.PaidCrossed stock (issuer s) ∧ ¬Row314BatchPointed.Extra (issuer s) := by
  rw [Row314BoardMarkedEquivalence.mark_iff s (extra := Extra) (fun _ h => Or.inl h)]
  change (¬Row314CommonRank.Paid stock (issuer s) ∧
    ¬(Row314BatchPointed.Extra (issuer s) ∨ H (issuer s) ∨ Row314PaidCrossed.Crossed stock (issuer s))) ↔
    ¬(Row314CommonRank.Paid stock (issuer s) ∨ Row314PaidCrossed.Crossed stock (issuer s)) ∧ _
  have off := outside_H s
  tauto

theorem from_exclusion (P : ℕ → Prop) (s : ℕ)
    (excluded : Row314PaidCrossed.PaidCrossed stock (issuer s) ∨ Row314BatchPointed.Extra (issuer s)) :
    Required P (input (markedIndex s)) := by
  intro _ cb _ _ _
  have address : parent (2*input (markedIndex s)) = buyer (markedIndex s) := by
    unfold parent input buyer
    omega
  rcases cb with ⟨res,_⟩ | hm
  · rcases res.1 with ⟨_,sh⟩ | ⟨odd,_⟩
    · change Row314TwoFamilyIndependentFootprints.Shield (parent (2*input (markedIndex s))) at sh
      exact (marked_off_shield s (address ▸ sh)).elim
    · omega
  · rw [address] at hm
    have live := (mark_iff s).mp hm
    exact (excluded.elim live.1 live.2).elim

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family P i) ∧
      (∀ s, ¬Row314PaidCrossed.PaidCrossed stock (issuer s) → ¬Row314BatchPointed.Extra (issuer s) →
        Required P (input (markedIndex s))) ∧
      (∀ t, Required P (input (shieldIndex t))) := by
  rw [Row314BoardPrefixRepresentatives.remaining_iff inv]
  constructor
  · rintro ⟨early,marks,gates⟩
    exact ⟨early,fun s _ _ => marks s,gates⟩
  · rintro ⟨early,marks,gates⟩
    refine ⟨early,fun s => ?_,gates⟩
    by_cases done : Row314PaidCrossed.PaidCrossed stock (issuer s) ∨ Row314BatchPointed.Extra (issuer s)
    · exact from_exclusion P s done
    · exact marks s (fun h => done (Or.inl h)) (fun h => done (Or.inr h))

#print axioms mark_iff
#print axioms from_exclusion
#print axioms remaining_iff
end CollatzConjecture.Row314BoardOriginalMark
