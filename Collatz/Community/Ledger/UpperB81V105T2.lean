import Collatz.Community.Ledger.UpperB81V105Pool

namespace CollatzConjecture.UpperB81V105T2
open NativeUpperPathAPI (Tree upper)
open UpperB81V105Pool (forms buyer)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def t2 : Tree := (.done [2677,922,97,1773])

theorem t2_ok : NativeUpperPathAPI.verify forms.toArray buyer (upper buyer) 18 8 t2 = true := by
  decide +kernel

end CollatzConjecture.UpperB81V105T2
