import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314CommonTernaryCounting

namespace CollatzConjecture.Row314CommonRawCountedSource
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (sourceIndex)
open Row314RegisteredCarryCharts (Chart check)
open Row314CommonTernaryCounting (Cover)

abbrev Book := Cover (fun v => Paid (sourceIndex v))

theorem lift (r m a b : Nat) (first : sourceIndex r = a + m*b)
    (grant : ∀ j, Paid (a + m*j)) : ∀ k, Paid (sourceIndex (r + m*k)) := by
  intro k
  have h : sourceIndex (r + m*k) = a + m*(b + 65536*k) := by
    calc
      _ = sourceIndex r + m*(65536*k) := by unfold sourceIndex; ring
      _ = _ := by rw [first]; ring
  rw [h]
  intro P inv prior
  exact grant (b + 65536*k) inv prior

/-- A physical chart's original fee and both trajectories are supplied by its enrolled page. -/
theorem slot (page : List Chart) (valid : page.all check = true) (i : Fin page.length)
    (r m a b : Nat) (coordinates : (page[i.val].residue, page[i.val].modulus) = (a,m))
    (first : sourceIndex r = a + m*b) : ∀ k, Paid (sourceIndex (r + m*k)) := by
  apply lift r m a b first
  have sel := List.all_eq_true.mp valid _ (List.getElem_mem i.isLt)
  have e := congrArg Prod.fst coordinates
  have f := congrArg Prod.snd coordinates
  change page[i.val].residue = a at e
  change page[i.val].modulus = m at f
  intro j P inv prior
  rw [← e, ← f] at prior ⊢
  exact Row314RegisteredCarryCharts.original _ sel _ inv prior

#print axioms lift
#print axioms slot
end CollatzConjecture.Row314CommonRawCountedSource
