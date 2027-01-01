import Collatz.Community.Ledger.Row314Common13Original
import Collatz.Community.Ledger.Row314Common13WalletAffine
import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Exact62Wallet17
import Collatz.Community.Ledger.Row314Common13WalletC28
import Collatz.Community.Ledger.Row314Common13WalletF15

namespace CollatzConjecture.Row314Common13WalletPilots
open Row314Common13Original (issuer)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13WalletAffine (Ray Registered)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem ticket54 (k : ℕ) : Witness (issuer (12973+4251528*k)) := by
  let certified : Ray := ⟨6033134386,6115295232,1⟩
  have old : Registered certified := by
    intro j
    simpa only [certified, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet409 j
  have budget := Row314Common13WalletAffine.bound (r:=certified) (d:=86058370331724926762505010) (ds:=28201821519970069387545673728) (cap:=1) old (by decide +kernel)
  have w := Row314DirectAffineCoupons.grant (s:=(842312751361632847666,276030719456218208796672)) (d:=(86058370331724926762505010,28201821519970069387545673728)) (hs:=27) (hd:=69) (fee:=1) (cross:=false) budget (by decide +kernel) k
  have addr : issuer (12973+4251528*k)=Row314DirectAffineCoupons.val (842312751361632847666,276030719456218208796672) k := by unfold issuer Row314DirectAffineCoupons.val; ring
  rw [addr]
  exact w
#print axioms ticket54

theorem ticket34 (k : ℕ) : Witness (issuer (447295+708588*k)) := by
  let certified : Ray := ⟨2238023314,5435817984,2^30⟩
  have old : Registered certified := by
    intro j
    simpa only [certified, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry885 j
  have budget := Row314Common13WalletAffine.bound (r:=certified) (d:=3956083898085939389623797394) (ds:=6267071448882237641676816384) (cap:=1073741824) old (by decide +kernel)
  have w := Row314DirectAffineCoupons.grant (s:=(29040695576469124761394,46005119909369701466112)) (d:=(3956083898085939389623797394,6267071448882237641676816384)) (hs:=27) (hd:=71) (fee:=1073741824) (cross:=false) budget (by decide +kernel) k
  have addr : issuer (447295+708588*k)=Row314DirectAffineCoupons.val (29040695576469124761394,46005119909369701466112) k := by unfold issuer Row314DirectAffineCoupons.val; ring
  rw [addr]
  exact w
#print axioms ticket34

theorem ticket62 (k : ℕ) : Witness (issuer (14715283+19131876*k)) := by
  let certified : Ray := ⟨4140896232754,4947802324992,1⟩
  have old : Registered certified := by
    intro j
    simpa only [certified, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet417 j
  have budget := Row314Common13WalletAffine.bound (r:=certified) (d:=280803898937742509932604979291442) (ds:=365083372865730067631050523148288) (cap:=1) old (by decide +kernel)
  have w := Row314DirectAffineCoupons.grant (s:=(955390702640444224653106,1242138237552981939585024)) (d:=(280803898937742509932604979291442,365083372865730067631050523148288)) (hs:=27) (hd:=90) (fee:=1) (cross:=false) budget (by decide +kernel) k
  have addr : issuer (14715283+19131876*k)=Row314DirectAffineCoupons.val (955390702640444224653106,1242138237552981939585024) k := by unfold issuer Row314DirectAffineCoupons.val; ring
  rw [addr]
  exact w
#print axioms ticket62

theorem ticketC28 (k : ℕ) : Witness (issuer (7660345+17006112*k)) := by
  let certified : Ray := ⟨25288271506,43486543872,2^30⟩
  have old : Registered certified := by
    intro j
    simpa only [certified, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Common13RemainingWallets.carry572 j
  have budget := Row314Common13WalletAffine.bound (r:=certified) (d:=11562930713506727579757138699922) (ds:=25669924654621645380308239908864) (cap:=1073741824) old (by decide +kernel)
  have w := Row314DirectAffineCoupons.grant (s:=(497348414818509810124594,1104122877824872835186688)) (d:=(11562930713506727579757138699922,25669924654621645380308239908864)) (hs:=44) (hd:=97) (fee:=1073741824) (cross:=false) budget (by decide +kernel) k
  have addr : issuer (7660345+17006112*k)=Row314DirectAffineCoupons.val (497348414818509810124594,1104122877824872835186688) k := by unfold issuer Row314DirectAffineCoupons.val; ring
  rw [addr]
  exact w
#print axioms ticketC28

theorem ticketF15 (k : ℕ) : Witness (issuer (50967481+51018336*k)) := by
  let certified : Ray := ⟨2704494808882,9895604649984,1⟩
  have old : Registered certified := by
    intro j
    simpa only [certified, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Common13RemainingWallets.wallet300 j
  have budget := Row314Common13WalletAffine.bound (r:=certified) (d:=729438925425936872824452829925170) (ds:=730166745731460135262101046296576) (cap:=1) old (by decide +kernel)
  have w := Row314DirectAffineCoupons.grant (s:=(3309066909361715926615858,3312368633474618505560064)) (d:=(729438925425936872824452829925170,730166745731460135262101046296576)) (hs:=44) (hd:=105) (fee:=1) (cross:=true) budget (by decide +kernel) k
  have addr : issuer (50967481+51018336*k)=Row314DirectAffineCoupons.val (3309066909361715926615858,3312368633474618505560064) k := by unfold issuer Row314DirectAffineCoupons.val; ring
  rw [addr]
  exact w
#print axioms ticketF15

end CollatzConjecture.Row314Common13WalletPilots
