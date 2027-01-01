import Collatz.Community.Ledger.Row314B02H11GuardedCover
import Collatz.Community.Ledger.Row314B02H11Section9
import Collatz.Community.Ledger.Row314B02H11Incidence0
import Collatz.Community.Ledger.Row314B02H11Incidence1
import Collatz.Community.Ledger.Row314B02H11Incidence2
import Collatz.Community.Ledger.Row314B02H11Incidence3
import Collatz.Community.Ledger.Row314B02H11Incidence4
import Collatz.Community.Ledger.Row314B02H11Incidence5
import Collatz.Community.Ledger.Row314B02H11Incidence6
import Collatz.Community.Ledger.Row314B02H11Incidence7
import Collatz.Community.Ledger.Row314B02H11Incidence8
import Collatz.Community.Ledger.Row314B02H11Incidence11
import Collatz.Community.Ledger.Row314B02H11Incidence12

namespace CollatzConjecture.Row314B02H11SingleSection
open Row314B02H11GuardedCover (buyer Settled required)
open Row314B02H11SiblingPrices (receiver)
open Row314B02H11Section9 (z)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxRecDepth 16000

def OnSection (P : ℕ → Prop) : Prop :=
  ∀ j : ℕ, Below old P (receiver j) → (P (z j) ↔ P (9*z j-197))

private theorem list_eq : required = [(10155723135045778,61628086298345472),(29534867459330194,246512345193381888),(145689366048985234,493024690386763776),(247354644153946258,493024690386763776),(30698418567827602,61628086298345472),(111705649190457490,246512345193381888),(83013080691691666,493024690386763776),(474372492973494418,493024690386763776),(246214267702268050,277326388342554624),(16239699611794,80244904034304),(361489440535138450,657366253849018368),(55631321960468626,328683126924509184)] := by decide +kernel

theorem coverage {P : ℕ → Prop} (inv : Inv P) (sectionPaid : OnSection P)
    (t : ℕ) (below : Below old P (buyer t)) : Q P (buyer t) := by
  apply Row314B02H11GuardedCover.coverage t inv below
  intro r mem
  rw [list_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence0.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence1.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence2.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence3.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence4.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence5.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence6.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence7.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence8.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact (Row314B02H11Section9.original_iff j inv earlier).2 (sectionPaid j earlier)
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence11.at_price j inv ⟨price,earlier⟩
  · subst r
    intro j price earlier
    exact Row314B02H11Incidence12.at_price j inv ⟨price,earlier⟩

theorem section_iff {P : ℕ → Prop} (inv : Inv P) :
    (∀ t : ℕ, Below old P (buyer t) → Q P (buyer t)) ↔ OnSection P := by
  constructor
  · intro allPaid j below
    apply (Row314B02H11Section9.original_iff j inv below).1
    have addr : receiver j = buyer (1720820+8503056*j) :=
      Row314B02H11SiblingPrices.receiver_register j
    rw [addr] at below ⊢
    exact allPaid _ below
  · intro sectionPaid t below
    exact coverage inv sectionPaid t below

#print axioms coverage
#print axioms section_iff
end CollatzConjecture.Row314B02H11SingleSection
