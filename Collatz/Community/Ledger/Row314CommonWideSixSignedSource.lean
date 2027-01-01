import Collatz.Community.Ledger.Row314WideSixSignedAtlas
import Collatz.Community.Ledger.Row314CommonRaw24Crests

namespace CollatzConjecture.Row314CommonWideSixSignedSource
open Function
open Row314CarryOriginalAtlas (Chart)
open Row314SignedCarryBuyer (Sign)
open Row314Common13Original (sourceIndex)
open Row314CommonRawOriginal (Paid)
open Row314RegisteredCarryCharts (source)
open Row314DirectAffineCoupons (val)

structure Entry where
  chart : Chart
  upper : Sign

def checked (e : Entry) : Bool := Row314WideSixSignedAtlas.check e.chart .zero e.upper

theorem original (e : Entry) (ok : checked e = true) (j : Nat)
    (crest : e.upper.Admits (shortcutStep^[24] (9*val source (e.chart.residue+e.chart.modulus*j)-1))) :
    Paid (e.chart.residue+e.chart.modulus*j) := by
  intro P inv prior
  exact Row314WideSixSignedAtlas.original e.chart .zero e.upper ok j trivial crest inv prior

/-- Read an original signed payment from the common marked source on every natural lift. -/
theorem slot (entries : List Entry) (ok : entries.all checked = true) (i : Fin entries.length)
    (r m a b : Nat) (coords : (entries[i.val].chart.residue,entries[i.val].chart.modulus) = (a,m))
    (upper : entries[i.val].upper ≠ .minus) (first : sourceIndex r = a+m*b) :
    ∀ k, Paid (sourceIndex (r+m*k)) := by
  apply Row314CommonRaw24Crests.lift r m a b first entries[i.val].upper upper
  have h := List.all_eq_true.mp ok _ (List.getElem_mem i.isLt)
  have x := congrArg Prod.fst coords
  have y := congrArg Prod.snd coords
  change entries[i.val].chart.residue = a at x
  change entries[i.val].chart.modulus = m at y
  intro j sign
  rw [← x, ← y] at sign ⊢
  exact original entries[i.val] h j sign

#print axioms original
#print axioms slot
end CollatzConjecture.Row314CommonWideSixSignedSource
