import Collatz.Community.Ledger.Row314CommonWindowSection027
import Collatz.Community.Ledger.Row314CommonSource1767

namespace CollatzConjecture.Row314CommonWindowWhole1767
open Row314CommonRawCountedSource (Book)
open Row314CommonTernaryCounting (shape volume)

def extra : Book 27 81 :=
  (.fork .gap .gap (.fork .gap (.fork (.fork (.full (fun k => Row314CommonSource1767.paid432 _ (by omega))) .gap .gap) .gap .gap) .gap))

theorem extra_size : volume 11 (shape extra) = 2187 := by decide +kernel

def combined : Book 27 81 := Row314CommonTernaryUnion.join 11 Row314CommonWindowSection027.combined extra

theorem combined_size : volume 11 (shape combined) = 3805 := by decide +kernel
end CollatzConjecture.Row314CommonWindowWhole1767
#print axioms CollatzConjecture.Row314CommonWindowWhole1767.extra_size
#print axioms CollatzConjecture.Row314CommonWindowWhole1767.combined_size
