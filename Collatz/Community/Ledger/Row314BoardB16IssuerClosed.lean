import Collatz.Community.Ledger.Row314BoardB16IssuerBlock0
import Collatz.Community.Ledger.Row314BoardB16IssuerBlock1
import Collatz.Community.Ledger.Row314BoardB16IssuerBlock2

namespace CollatzConjecture.Row314BoardB16IssuerClosed
open Row314BoardB16IssuerTest (Good join)

theorem complete : Good 0 4865 :=
  (join Row314BoardB16IssuerBlock0.complete (join Row314BoardB16IssuerBlock1.complete Row314BoardB16IssuerBlock2.complete))

#print axioms complete
end CollatzConjecture.Row314BoardB16IssuerClosed
