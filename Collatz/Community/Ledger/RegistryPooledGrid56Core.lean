import Collatz.Community.Ledger.RegistryPooledGrid
import Collatz.Community.Ledger.RegistryPooledProxy56

namespace CollatzConjecture.RegistryPooledGrid56
open RegistryPooledGrid RegistryPooledProxyData

def test (i : ℕ) : Bool := testRow upper56 lower56 true 56 3 last56 i
set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
theorem first_row : test 0=true := by decide +kernel

end CollatzConjecture.RegistryPooledGrid56
