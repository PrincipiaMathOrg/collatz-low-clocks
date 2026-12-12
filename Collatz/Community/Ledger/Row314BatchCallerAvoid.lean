import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314CompFiveCallerAudit
import Collatz.Community.Ledger.Row314CompFiveLocateAvoidChapter1

namespace CollatzConjecture.Row314BatchCallerAvoid

open Row314GraphModularAvoid (In)
open Row314CompFiveBadResidues (caller)
open Row314CompFiveLocate (pick)

theorem selected_avoids {t c : ℕ} {z : Row314EnvelopeLocate.Contact}
    (selection : pick t = some z)
    (used : Row314CompFiveGraph.Used z.index z.parameter c) : ¬ In caller c :=
  Row314GraphModularAvoid.safe Row314CompFiveCallerAudit.audit used
    (Row314CompFiveLocateAvoid.pick_caller_safe t selection)

theorem not_discounted {c : ℕ} (phase : In caller c) :
    ¬ Row314BatchPointed.Discounted c := by
  rintro ⟨_,h,_,_,_,⟨z,selected,used,_⟩,_⟩
  exact (selected_avoids selected used) phase

/-- On this phase only the original structural height-one obligation can remain. -/
theorem callback_iff {h : ℕ} (phase : In caller (Row314CommonRank.parent h)) :
    Row314BatchPointed.Callback h ↔ Row314BatchPointed.Residual h ∧
      Row314OwnTwoLift.OwnOne (Row314CommonRank.parent h) :=
  ⟨fun hit => hit.resolve_right (not_discounted phase), Or.inl⟩

theorem of_cofactor {q : ℕ} (phase : q % 402653184 = 246822029) :
    ¬ Row314BatchPointed.Discounted (82 + 576*q) := by
  apply not_discounted
  change (82 + 576*q) % 231928233984 = 142169488786 % 231928233984
  omega

theorem first (t : ℕ) :
    ¬ Row314BatchPointed.Discounted (207022154202514 + 1352605460594688*t) := by
  apply not_discounted
  change (207022154202514 + 1352605460594688*t) % 231928233984 =
    142169488786 % 231928233984
  omega

theorem second (t : ℕ) :
    ¬ Row314BatchPointed.Discounted (657890641067410 + 1352605460594688*t) := by
  apply not_discounted
  change (657890641067410 + 1352605460594688*t) % 231928233984 =
    142169488786 % 231928233984
  omega

#print axioms not_discounted
#print axioms of_cofactor
#print axioms first
#print axioms second

end CollatzConjecture.Row314BatchCallerAvoid
