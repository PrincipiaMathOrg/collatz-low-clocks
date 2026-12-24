import Collatz.Community.Ledger.Row314Common13WalletBankCore
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor013

namespace CollatzConjecture.Row314Common13WalletBank
open Row314Common13WalletAffine (Ray Registered)

def rays000 : Array {r : Ray // Registered r} := #[
  ⟨⟨290319321394, 309237645312, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j⟩,
  ⟨⟨100590856498, 309237645312, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 j⟩,
  ⟨⟨412706098, 603979776, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 j⟩,
  ⟨⟨14026825522, 154618822656, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 j⟩,
  ⟨⟨372019762, 1207959552, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j⟩,
  ⟨⟨37674436402, 38654705664, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j⟩,
  ⟨⟨2600556850, 38654705664, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 j⟩,
  ⟨⟨2949771826, 4831838208, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 j⟩,
  ⟨⟨127701418546, 309237645312, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 j⟩,
  ⟨⟨1111505176882, 1236950581248, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 j⟩,
  ⟨⟨96301573426, 154618822656, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 j⟩,
  ⟨⟨161613874, 301989888, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j⟩,
  ⟨⟨1627863346, 2415919104, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 j⟩,
  ⟨⟨1460530, 603979776, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j⟩,
  ⟨⟨73605252754, 38654705664, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry124 j⟩,
  ⟨⟨5042746162, 19327352832, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 j⟩,
  ⟨⟨294156082, 603979776, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet216 j⟩,
  ⟨⟨9824523058, 28991029248, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet324 j⟩,
  ⟨⟨797778226, 3057647616, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 j⟩,
  ⟨⟨18347083570, 38654705664, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 j⟩,
  ⟨⟨7838621798194, 8349416423424, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 j⟩,
  ⟨⟨269733682, 301989888, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j⟩,
  ⟨⟨184553362, 603979776, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 j⟩,
  ⟨⟨14358211282, 9663676416, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry310 j⟩,
  ⟨⟨36541304722, 77309411328, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 j⟩,
  ⟨⟨85268089234, 77309411328, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 j⟩,
  ⟨⟨1204239250, 1207959552, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 j⟩,
  ⟨⟨508920850, 603979776, 2^30⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 j⟩,
  ⟨⟨3999368242, 4831838208, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j⟩,
  ⟨⟨16391605042, 38654705664, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 j⟩,
  ⟨⟨975999538, 1207959552, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 j⟩,
  ⟨⟨578518066, 1207959552, 1⟩, by
    intro j
    simpa only [Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 j⟩]

theorem original000 (i : Nat) (r : Ray) (he : readRay rays000 i = some r) :
    Registered r := readRay_original rays000 i r he

end CollatzConjecture.Row314Common13WalletBank
