import Collatz.Community.Ledger.Row314BoardMarkedOrigin
import Collatz.Community.Ledger.Row314BoardIssuer2526Pick
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314BoardMarkedEquivalence

open Row314BoardMarkedOrigin (issuer stock)
open Row314BoardPrefixRepresentatives (input buyer markedIndex shieldIndex marked_off_shield)
open Row314BoardOriginalRemaining (Required Family)
open Row314CommonRank (Guard parent Paid)
open Row314NestedSiblingRule (Base Mark)
open Row314FootRank (Foot b243_136)
open Row314CrossedFloorBatchCriterion (Remaining)

theorem source_guard (s : ℕ) : Guard (issuer s) := by
  change ¬(2^6 ∣ 46+162*issuer s ∨ 2^7 ∣ 56+216*issuer s ∨
    ∃ g w : ℕ, 3*(82+288*issuer s)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)
  rintro (bad | bad | ⟨g,w,eqn,_⟩)
  · unfold issuer at bad; omega
  · unfold issuer at bad; omega
  · have e : 3*(82+288*issuer s) = 278+4194304*(4^g*w) := by
      rw [eqn,pow_add]; ring
    unfold issuer at e
    omega

theorem source_foot (s : ℕ) : Foot (parent (issuer s)) := by
  let g := b243_136[15]'(by decide +kernel)
  refine ⟨b243_136, .of243_136,g, List.getElem_mem .., ?_⟩
  change (82+288*(80509935+127401984*s)) % 150994944 = 235629874 % 150994944
  omega

theorem base_iff (s : ℕ) (extra : ℕ → Prop) : Base extra (issuer s) ↔
    ¬Paid stock (issuer s) ∧ ¬extra (issuer s) := by
  constructor
  · intro res; exact ⟨res.2.2.2.1, res.2.2.2.2⟩
  · rintro ⟨unpaid,outside⟩
    refine ⟨Or.inr ⟨by unfold issuer; omega,Or.inl (Or.inl (source_foot s))⟩,
      by unfold issuer; omega, ?_, unpaid, outside⟩
    rintro ⟨t, h | h | h | h | h | h⟩ <;> unfold issuer at h <;> omega

/-- This direction reconstructs the original selected graph edge at its actual
parameter and uses the original comparison of stock prices. -/
theorem mark_iff (s : ℕ) {extra : ℕ → Prop} (extendsBatch : ∀ h, Row314BatchPointed.Extra h → extra h) :
    Mark extra (buyer (markedIndex s)) ↔ ¬Paid stock (issuer s) ∧ ¬extra (issuer s) := by
  constructor
  · intro hm; exact (base_iff s extra).mp (Row314BoardMarkedOrigin.origin s extra hm).2
  · intro live
    exact Row314OwnerFloorDiscount.unshielded_mark extendsBatch (source_guard s)
      ((base_iff s extra).mpr live) (by unfold issuer; omega)
      (Row314BoardIssuer2526Pick.selected s)
      (by convert Row314BoardIssuer2526Pick.physical s using 1; unfold buyer markedIndex; omega)
      (marked_off_shield s)

/-- Any collection of stock payments can be applied before checking the single
remaining marked representative, without weakening the original caller. -/
theorem remaining_iff_unpaid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family P i) ∧
      (∀ s, ¬Paid stock (issuer s) → Required P (input (markedIndex s))) ∧
      (∀ t, Required P (input (shieldIndex t))) := by
  rw [Row314BoardPrefixRepresentatives.remaining_iff inv]
  constructor
  · rintro ⟨early,marks,gates⟩; exact ⟨early,fun s _ => marks s,gates⟩
  · rintro ⟨early,marks,gates⟩
    refine ⟨early,fun s => ?_,gates⟩
    by_cases paid : Paid stock (issuer s)
    · exact Row314BoardMarkedOrigin.from_paid P s paid
    · exact marks s paid

#print axioms source_guard
#print axioms source_foot
#print axioms mark_iff
#print axioms remaining_iff_unpaid
end CollatzConjecture.Row314BoardMarkedEquivalence
