import Collatz.Community.Ledger.UpperB81V105Pool

namespace CollatzConjecture.UpperB81V105T5
open NativeUpperPathAPI (Tree upper)
open UpperB81V105Pool (forms buyer)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def t5 : Tree := (.fork (.done [438,1012,175,3312,3183,1543,697]) (.done [2184,2304,97,1773]))

theorem t5_ok : NativeUpperPathAPI.verify forms.toArray buyer (upper buyer) 17042 16 t5 = true := by
  decide +kernel

end CollatzConjecture.UpperB81V105T5
