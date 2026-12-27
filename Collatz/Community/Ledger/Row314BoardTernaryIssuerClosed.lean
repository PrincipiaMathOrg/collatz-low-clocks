import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock0
import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock1
import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock2
import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock3
import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock4
import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock5
import Collatz.Community.Ledger.Row314BoardTernaryIssuerBlock6
namespace CollatzConjecture.Row314BoardTernaryIssuerClosed
open Row314BoardTernaryIssuerTest (Good join)

theorem complete : Good 0 4865 :=
  join (join Row314BoardTernaryIssuerBlock0.complete
           (join Row314BoardTernaryIssuerBlock1.complete Row314BoardTernaryIssuerBlock2.complete))
       (join (join Row314BoardTernaryIssuerBlock3.complete Row314BoardTernaryIssuerBlock4.complete)
             (join Row314BoardTernaryIssuerBlock5.complete Row314BoardTernaryIssuerBlock6.complete))

#print axioms complete
end CollatzConjecture.Row314BoardTernaryIssuerClosed
