import Collatz.Community.Ledger.Row314Receiver231681Block0
import Collatz.Community.Ledger.Row314Receiver231681Block1
import Collatz.Community.Ledger.Row314Receiver231681Block2

namespace CollatzConjecture.Row314Receiver231681Closed
open Row314Receiver231681Test (Good join)

theorem complete : Good 0 4865 :=
  (join Row314Receiver231681Block0.complete (join Row314Receiver231681Block1.complete Row314Receiver231681Block2.complete))

#print axioms complete
end CollatzConjecture.Row314Receiver231681Closed
