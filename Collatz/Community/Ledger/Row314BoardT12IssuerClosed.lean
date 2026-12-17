import Collatz.Community.Ledger.Row314BoardT12IssuerBlock0
import Collatz.Community.Ledger.Row314BoardT12IssuerBlock1
import Collatz.Community.Ledger.Row314BoardT12IssuerBlock2

namespace CollatzConjecture.Row314BoardT12IssuerClosed
open Row314BoardT12IssuerTest (Good join)

theorem complete : Good 0 4865 :=
  (join Row314BoardT12IssuerBlock0.complete (join Row314BoardT12IssuerBlock1.complete Row314BoardT12IssuerBlock2.complete))

#print axioms complete
end CollatzConjecture.Row314BoardT12IssuerClosed
