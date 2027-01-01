import Collatz.Community.Ledger.Row314Exact62Wallet17
import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage00
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage01

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w64 : Wallet := ⟨(413404139314, 927712935936), Row314Exact62Coupons.wallet413⟩
theorem price64 (k : ℕ) : stock (413404139314 + 927712935936 * k) = 413404139314 + 927712935936 * k := w64.price k

def w65 : Wallet := ⟨(104166494002, 927712935936), Row314Exact62Coupons.wallet414⟩
theorem price65 (k : ℕ) : stock (104166494002 + 927712935936 * k) = 104166494002 + 927712935936 * k := w65.price k

def w66 : Wallet := ⟨(722641784626, 927712935936), Row314Exact62Coupons.wallet415⟩
theorem price66 (k : ℕ) : stock (722641784626 + 927712935936 * k) = 722641784626 + 927712935936 * k := w66.price k

def w67 : Wallet := ⟨(39866060657458, 79164837199872), Row314Exact62Coupons.wallet416⟩
theorem price67 (k : ℕ) : stock (39866060657458 + 79164837199872 * k) = 39866060657458 + 79164837199872 * k := w67.price k

def w68 : Wallet := ⟨(10738185135922, 12524124635136), Row314Exact62Coupons.wallet422⟩
theorem price68 (k : ℕ) : stock (10738185135922 + 12524124635136 * k) = 10738185135922 + 12524124635136 * k := w68.price k

def w69 : Wallet := ⟨(34055318186290, 1266637395197952), Row314Raw53FloorWallet.Page00.all_funded (34055318186290, 1266637395197952) (by decide +kernel)⟩
theorem price69 (k : ℕ) : stock (34055318186290 + 1266637395197952 * k) = 34055318186290 + 1266637395197952 * k := w69.price k

def w70 : Wallet := ⟨(3713364822108466, 5066549580791808), Row314Raw53FloorWallet.Page00.all_funded (3713364822108466, 5066549580791808) (by decide +kernel)⟩
theorem price70 (k : ℕ) : stock (3713364822108466 + 5066549580791808 * k) = 3713364822108466 + 5066549580791808 * k := w70.price k

def w71 : Wallet := ⟨(1430746605874, 9895604649984), Row314Raw53FloorWallet.Page00.all_funded (1430746605874, 9895604649984) (by decide +kernel)⟩
theorem price71 (k : ℕ) : stock (1430746605874 + 9895604649984 * k) = 1430746605874 + 9895604649984 * k := w71.price k

def w72 : Wallet := ⟨(1924184051506, 3710851743744), Row314Raw53FloorWallet.Page00.all_funded (1924184051506, 3710851743744) (by decide +kernel)⟩
theorem price72 (k : ℕ) : stock (1924184051506 + 3710851743744 * k) = 1924184051506 + 3710851743744 * k := w72.price k

def w73 : Wallet := ⟨(7603254890290, 14843406974976), Row314Raw53FloorWallet.Page00.all_funded (7603254890290, 14843406974976) (by decide +kernel)⟩
theorem price73 (k : ℕ) : stock (7603254890290 + 14843406974976 * k) = 7603254890290 + 14843406974976 * k := w73.price k

def w74 : Wallet := ⟨(10964968574770, 14843406974976), Row314Raw53FloorWallet.Page01.all_funded (10964968574770, 14843406974976) (by decide +kernel)⟩
theorem price74 (k : ℕ) : stock (10964968574770 + 14843406974976 * k) = 10964968574770 + 14843406974976 * k := w74.price k

def w75 : Wallet := ⟨(899985346354, 1855425871872), Row314Raw53FloorWallet.Page01.all_funded (899985346354, 1855425871872) (by decide +kernel)⟩
theorem price75 (k : ℕ) : stock (899985346354 + 1855425871872 * k) = 899985346354 + 1855425871872 * k := w75.price k

def w76 : Wallet := ⟨(22138745425714, 29686813949952), Row314Raw53FloorWallet.Page01.all_funded (22138745425714, 29686813949952) (by decide +kernel)⟩
theorem price76 (k : ℕ) : stock (22138745425714 + 29686813949952 * k) = 22138745425714 + 29686813949952 * k := w76.price k

def w77 : Wallet := ⟨(485957209906, 7421703487488), Row314Raw53FloorWallet.Page01.all_funded (485957209906, 7421703487488) (by decide +kernel)⟩
theorem price77 (k : ℕ) : stock (485957209906 + 7421703487488 * k) = 485957209906 + 7421703487488 * k := w77.price k

def w78 : Wallet := ⟨(946416291634, 1855425871872), Row314Raw53FloorWallet.Page01.all_funded (946416291634, 1855425871872) (by decide +kernel)⟩
theorem price78 (k : ℕ) : stock (946416291634 + 1855425871872 * k) = 946416291634 + 1855425871872 * k := w78.price k

def w79 : Wallet := ⟨(1367897227038514, 1899956092796928), Row314Raw53FloorWallet.Page01.all_funded (1367897227038514, 1899956092796928) (by decide +kernel)⟩
theorem price79 (k : ℕ) : stock (1367897227038514 + 1899956092796928 * k) = 1367897227038514 + 1899956092796928 * k := w79.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
