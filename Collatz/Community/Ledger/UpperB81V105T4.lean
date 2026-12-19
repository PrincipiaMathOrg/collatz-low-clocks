import Collatz.Community.Ledger.UpperB81V105Pool

namespace CollatzConjecture.UpperB81V105T4
open NativeUpperPathAPI (Tree upper)
open UpperB81V105Pool (forms buyer)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def t4 : Tree := (.fork (.done [79,175,3112,3183,1543,697]) (.fork (.fork (.done [438,1012,374,232,34,97,1773]) (.done [2677,922,34,97,1773])) (.fork (.fork (.done [2677,922,34,97,1773]) (.done [3398,374,232,34,97,1773])) (.fork (.fork (.done [870,922,34,97,1773]) (.done [234,2601,697])) (.done [191,3479,1216,1207,34,97,1773])))))

theorem t4_ok : NativeUpperPathAPI.verify forms.toArray buyer (upper buyer) 658 15 t4 = true := by
  decide +kernel

end CollatzConjecture.UpperB81V105T4
