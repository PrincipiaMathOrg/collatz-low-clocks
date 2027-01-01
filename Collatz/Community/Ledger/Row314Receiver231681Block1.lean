import Collatz.Community.Ledger.Row314Receiver231681Block1A
import Collatz.Community.Ledger.Row314Receiver231681Block1B
import Collatz.Community.Ledger.Row314Receiver231681Block1C

namespace CollatzConjecture.Row314Receiver231681Block1
open Row314Receiver231681Test

theorem complete : Good 1632 1632 :=
  (join Row314Receiver231681Block1A.complete (join Row314Receiver231681Block1B.complete Row314Receiver231681Block1C.complete))

end CollatzConjecture.Row314Receiver231681Block1
