import Collatz.Community.Ledger.Row314OriginalQSixPrices
import Collatz.Community.Ledger.Row314GlobalQRay3GraphOriginal

namespace CollatzConjecture.Row314OriginalQSixGraphBuyers

open Row314OriginalQSixPrices
open Axis36OddGate (Agree)
open Row314CommonRank (Below)
open Row314CrossedFloorBatchCriterion (weight)

theorem original2 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (ray2.b t)) : Agree P (ray2.b t) :=
  ray2.original t (Row314GlobalQRay3Graph.unmarked_of_mod (by unfold ray2.b; omega)) inv below

#print axioms original2

theorem original30 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (ray30.b t)) : Agree P (ray30.b t) :=
  ray30.original t (Row314GlobalQRay3Graph.unmarked_of_mod (by unfold ray30.b; omega)) inv below

#print axioms original30

theorem original113 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (ray113.b t)) : Agree P (ray113.b t) :=
  ray113.original t (Row314GlobalQRay3Graph.unmarked_of_mod (by unfold ray113.b; omega)) inv below

#print axioms original113

theorem original146 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (ray146.b t)) : Agree P (ray146.b t) :=
  ray146.original t (Row314GlobalQRay3Graph.unmarked_of_mod (by unfold ray146.b; omega)) inv below

#print axioms original146

theorem original300 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (ray300.b t)) : Agree P (ray300.b t) :=
  ray300.original t (Row314GlobalQRay3Graph.unmarked_of_mod (by unfold ray300.b; omega)) inv below

#print axioms original300

theorem original313 (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below weight P (ray313.b t)) : Agree P (ray313.b t) :=
  ray313.original t (Row314GlobalQRay3Graph.unmarked_of_mod (by unfold ray313.b; omega)) inv below

#print axioms original313

end CollatzConjecture.Row314OriginalQSixGraphBuyers
