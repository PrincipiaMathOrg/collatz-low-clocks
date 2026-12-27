import Collatz.Community.Ledger.Row314B02WholeParentClocks

open CollatzConjecture
open CollatzConjecture.Row314B02WholeParentClocks

#check listed_count
#check meeting
#check comparison
#print axioms listed_count
#print axioms meeting
#print axioms comparison

namespace CollatzConjecture.Row314B02WholeParentClient

theorem all_listed_comparisons {P : Nat → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    rows.length = 76 ∧ ∀ (r : Cell), r ∈ rows → ∀ v : Nat,
      let B := 82 + 576 * (r.first + r.stride * v)
      P B ↔ P (9 * B - 1) :=
  ⟨listed_count, comparison inv⟩

#print axioms all_listed_comparisons

end CollatzConjecture.Row314B02WholeParentClient
