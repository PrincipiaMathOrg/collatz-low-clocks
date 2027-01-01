import Collatz.Community.Ledger.Row314Exact62Wallet02
import Collatz.Community.Ledger.Row314Exact62Wallet03
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Exact62Wallet09
import Collatz.Community.Ledger.Row314Raw53FloorWalletCore

namespace CollatzConjecture.Row314Raw53FloorWallet.Page18
open Row314DirectAffineCoupons (Form stock)
open Row314Shared54Coupons (priced)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def wallets : List Form := [(975999538, 1207959552), (64611458866, 77309411328), (269733682, 301989888), (687961663282, 4174708211712), (50960129842, 309237645312)]

theorem all_funded : ∀ d ∈ wallets, Funded d := by
  intro d inside
  unfold wallets at inside
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet98
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet230
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet68
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet91
  rcases List.mem_cons.mp inside with eq | inside
  · subst d
    exact Row314Exact62Coupons.wallet105
  nomatch inside

#print axioms all_funded
end CollatzConjecture.Row314Raw53FloorWallet.Page18
