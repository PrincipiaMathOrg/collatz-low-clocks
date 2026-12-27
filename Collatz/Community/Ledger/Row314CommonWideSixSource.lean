import Collatz.Community.Ledger.Row314CarryOriginalAtlas
import Collatz.Community.Ledger.Row314CommonRawCountedSource

namespace CollatzConjecture.Row314CommonWideSixSource
open Row314CarryOriginalAtlas (Chart check)
open Row314Common13Original (sourceIndex)
open Row314CommonRawOriginal (Paid)

/-- Specialize the original registration and both trajectories to a marked common buyer. -/
theorem slot (charts : List Chart) (verified : charts.all check = true) (i : Fin charts.length)
    (r m a b : Nat) (coordinates : (charts[i.val].residue, charts[i.val].modulus) = (a,m))
    (first : sourceIndex r = a + m*b) : ∀ k, Paid (sourceIndex (r + m*k)) := by
  apply Row314CommonRawCountedSource.lift r m a b first
  have hit := List.all_eq_true.mp verified _ (List.getElem_mem i.isLt)
  have e := congrArg Prod.fst coordinates
  have f := congrArg Prod.snd coordinates
  change charts[i.val].residue = a at e
  change charts[i.val].modulus = m at f
  intro k P inv prior
  rw [← e, ← f] at prior ⊢
  exact Row314CarryOriginalAtlas.original _ hit k inv prior

end CollatzConjecture.Row314CommonWideSixSource
#print axioms CollatzConjecture.Row314CommonWideSixSource.slot
