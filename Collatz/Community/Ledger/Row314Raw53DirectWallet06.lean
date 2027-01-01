import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage03
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage04
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage05
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage06

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w96 : Wallet := ⟨(2025049906, 77309411328), Row314Raw53FloorWallet.Page03.all_funded (2025049906, 77309411328) (by decide +kernel)⟩
theorem price96 (k : ℕ) : stock (2025049906 + 77309411328 * k) = 2025049906 + 77309411328 * k := w96.price k

def w97 : Wallet := ⟨(536207413042, 2473901162496), Row314Raw53FloorWallet.Page03.all_funded (536207413042, 2473901162496) (by decide +kernel)⟩
theorem price97 (k : ℕ) : stock (536207413042 + 2473901162496 * k) = 536207413042 + 2473901162496 * k := w97.price k

def w98 : Wallet := ⟨(479600500008754, 1266637395197952), Row314Raw53FloorWallet.Page04.all_funded (479600500008754, 1266637395197952) (by decide +kernel)⟩
theorem price98 (k : ℕ) : stock (479600500008754 + 1266637395197952 * k) = 479600500008754 + 1266637395197952 * k := w98.price k

def w99 : Wallet := ⟨(323783381477170, 633318697598976), Row314Raw53FloorWallet.Page04.all_funded (323783381477170, 633318697598976) (by decide +kernel)⟩
theorem price99 (k : ℕ) : stock (323783381477170 + 633318697598976 * k) = 323783381477170 + 633318697598976 * k := w99.price k

def w100 : Wallet := ⟨(434838350849842, 633318697598976), Row314Raw53FloorWallet.Page04.all_funded (434838350849842, 633318697598976) (by decide +kernel)⟩
theorem price100 (k : ℕ) : stock (434838350849842 + 633318697598976 * k) = 434838350849842 + 633318697598976 * k := w100.price k

def w101 : Wallet := ⟨(99044922746674, 158329674399744), Row314Raw53FloorWallet.Page04.all_funded (99044922746674, 158329674399744) (by decide +kernel)⟩
theorem price101 (k : ℕ) : stock (99044922746674 + 158329674399744 * k) = 99044922746674 + 158329674399744 * k := w101.price k

def w102 : Wallet := ⟨(4456857986866, 39582418599936), Row314Raw53FloorWallet.Page04.all_funded (4456857986866, 39582418599936) (by decide +kernel)⟩
theorem price102 (k : ℕ) : stock (4456857986866 + 39582418599936 * k) = 4456857986866 + 39582418599936 * k := w102.price k

def w103 : Wallet := ⟨(260351009482546, 316659348799488), Row314Raw53FloorWallet.Page04.all_funded (260351009482546, 316659348799488) (by decide +kernel)⟩
theorem price103 (k : ℕ) : stock (260351009482546 + 316659348799488 * k) = 260351009482546 + 316659348799488 * k := w103.price k

def w104 : Wallet := ⟨(1414503211198258, 5066549580791808), Row314Raw53FloorWallet.Page04.all_funded (1414503211198258, 5066549580791808) (by decide +kernel)⟩
theorem price104 (k : ℕ) : stock (1414503211198258 + 5066549580791808 * k) = 1414503211198258 + 5066549580791808 * k := w104.price k

def w105 : Wallet := ⟨(2314693996701490, 10133099161583616), Row314Raw53FloorWallet.Page05.all_funded (2314693996701490, 10133099161583616) (by decide +kernel)⟩
theorem price105 (k : ℕ) : stock (2314693996701490 + 10133099161583616 * k) = 2314693996701490 + 10133099161583616 * k := w105.price k

def w106 : Wallet := ⟨(1972761230386, 2473901162496), Row314Raw53FloorWallet.Page05.all_funded (1972761230386, 2473901162496) (by decide +kernel)⟩
theorem price106 (k : ℕ) : stock (1972761230386 + 2473901162496 * k) = 1972761230386 + 2473901162496 * k := w106.price k

def w107 : Wallet := ⟨(172920604978, 618475290624), Row314Raw53FloorWallet.Page05.all_funded (172920604978, 618475290624) (by decide +kernel)⟩
theorem price107 (k : ℕ) : stock (172920604978 + 618475290624 * k) = 172920604978 + 618475290624 * k := w107.price k

def w108 : Wallet := ⟨(420924149093170, 5066549580791808), Row314Raw53FloorWallet.Page05.all_funded (420924149093170, 5066549580791808) (by decide +kernel)⟩
theorem price108 (k : ℕ) : stock (420924149093170 + 5066549580791808 * k) = 420924149093170 + 5066549580791808 * k := w108.price k

def w109 : Wallet := ⟨(1250009699122, 2473901162496), Row314Raw53FloorWallet.Page06.all_funded (1250009699122, 2473901162496) (by decide +kernel)⟩
theorem price109 (k : ℕ) : stock (1250009699122 + 2473901162496 * k) = 1250009699122 + 2473901162496 * k := w109.price k

def w110 : Wallet := ⟨(78124164046642, 133590662774784), Row314Raw53FloorWallet.Page06.all_funded (78124164046642, 133590662774784) (by decide +kernel)⟩
theorem price110 (k : ℕ) : stock (78124164046642 + 133590662774784 * k) = 78124164046642 + 133590662774784 * k := w110.price k

def w111 : Wallet := ⟨(23918187110194, 66795331387392), Row314Raw53FloorWallet.Page06.all_funded (23918187110194, 66795331387392) (by decide +kernel)⟩
theorem price111 (k : ℕ) : stock (23918187110194 + 66795331387392 * k) = 23918187110194 + 66795331387392 * k := w111.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
