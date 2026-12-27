import Collatz.Community.Ledger.Row314Receiver231681Block2A
import Collatz.Community.Ledger.Row314Receiver231681Block2B
import Collatz.Community.Ledger.Row314Receiver231681Block2C

namespace CollatzConjecture.Row314Receiver231681Block2
open Row314Receiver231681Test

theorem complete : Good 3264 1601 :=
  (join Row314Receiver231681Block2A.complete (join Row314Receiver231681Block2B.complete Row314Receiver231681Block2C.complete))

end CollatzConjecture.Row314Receiver231681Block2
