import Collatz.Community.Ledger.Row314B15PrimitiveBlock0
import Collatz.Community.Ledger.Row314B15PrimitiveBlock1
import Collatz.Community.Ledger.Row314B15PrimitiveBlock2
import Collatz.Community.Ledger.Row314B15PrimitiveBlock3
import Collatz.Community.Ledger.Row314B15PrimitiveBlock4
import Collatz.Community.Ledger.Row314B15PrimitiveBlock5
import Collatz.Community.Ledger.Row314B15PrimitiveBlock6

namespace CollatzConjecture.Row314B15PrimitivePages
open Row314B15PrimitiveCut (Good join)

/-- The seven adjacent certified ranges cover the original graph. -/
theorem complete : Good 0 4865 :=
  join (join Row314B15PrimitiveBlock0.complete
      (join Row314B15PrimitiveBlock1.complete Row314B15PrimitiveBlock2.complete))
    (join (join Row314B15PrimitiveBlock3.complete Row314B15PrimitiveBlock4.complete)
      (join Row314B15PrimitiveBlock5.complete Row314B15PrimitiveBlock6.complete))

#print axioms complete
end CollatzConjecture.Row314B15PrimitivePages
