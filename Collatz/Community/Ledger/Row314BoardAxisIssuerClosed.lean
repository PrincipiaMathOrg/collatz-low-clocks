import Collatz.Community.Ledger.Row314BoardAxisIssuerBlock0
import Collatz.Community.Ledger.Row314BoardAxisIssuerBlock1
import Collatz.Community.Ledger.Row314BoardAxisIssuerBlock2

namespace CollatzConjecture.Row314BoardAxisIssuerClosed
open Row314BoardAxisIssuerTest (Good join)

theorem complete : Good 0 4865 :=
  (join Row314BoardAxisIssuerBlock0.complete (join Row314BoardAxisIssuerBlock1.complete Row314BoardAxisIssuerBlock2.complete))

#print axioms complete
end CollatzConjecture.Row314BoardAxisIssuerClosed
