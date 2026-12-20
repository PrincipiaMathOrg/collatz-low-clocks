import Mathlib

namespace CollatzConjecture.MaxclassChainPersistence

/-- Maxclass chain entry persistence core (conditional interface):
given `deep ≤ maxclass ≤ coll` (explicit hypotheses) and an injective
entry map `R`, distinct entries persist distinctly and the chain
bounds compose: `deep ≤ coll`. Identifying Deep/maxclass/coll/R_p
with actual occupancy objects is unproved. -/
theorem maxclass_chain {deep maxclass coll : ℝ}
    (h1 : deep ≤ maxclass) (h2 : maxclass ≤ coll) :
    deep ≤ coll := le_trans h1 h2

theorem entry_persistence {α β : Type*} {R : α → β}
    (hR : Function.Injective R) {x y : α} (h : R x = R y) :
    x = y := hR h

theorem chain_entry_persistence {α β : Type*} {R : α → β}
    {deep maxclass coll : ℝ}
    (hR : Function.Injective R)
    (h1 : deep ≤ maxclass) (h2 : maxclass ≤ coll) :
    deep ≤ coll ∧ ∀ x y : α, R x = R y → x = y :=
  ⟨le_trans h1 h2, fun _ _ h => hR h⟩

end CollatzConjecture.MaxclassChainPersistence
