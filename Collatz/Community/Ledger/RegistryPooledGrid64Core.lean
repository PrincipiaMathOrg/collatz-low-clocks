import Collatz.Community.Ledger.RegistryPooledGrid
import Collatz.Community.Ledger.RegistryPooledProxy64

namespace CollatzConjecture.RegistryPooledGrid64
open RegistryPooledGrid RegistryPooledProxyData

def test (i : ℕ) : Bool := testRow upper64 lower64 false 64 6 last64 i
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem first_row : test 0=true := by decide +kernel

end CollatzConjecture.RegistryPooledGrid64
