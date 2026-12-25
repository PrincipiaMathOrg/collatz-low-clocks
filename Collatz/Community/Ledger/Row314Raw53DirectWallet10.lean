import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage12
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage13
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage14

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w160 : Wallet := ⟨(99888344764210, 237494511599616), Row314Raw53FloorWallet.Page12.all_funded (99888344764210, 237494511599616) (by decide +kernel)⟩
theorem price160 (k : ℕ) : stock (99888344764210 + 237494511599616 * k) = 99888344764210 + 237494511599616 * k := w160.price k

def w161 : Wallet := ⟨(594635820850, 927712935936), Row314Raw53FloorWallet.Page12.all_funded (594635820850, 927712935936) (by decide +kernel)⟩
theorem price161 (k : ℕ) : stock (594635820850 + 927712935936 * k) = 594635820850 + 927712935936 * k := w161.price k

def w162 : Wallet := ⟨(385017089842, 463856467968), Row314Raw53FloorWallet.Page13.all_funded (385017089842, 463856467968) (by decide +kernel)⟩
theorem price162 (k : ℕ) : stock (385017089842 + 463856467968 * k) = 385017089842 + 463856467968 * k := w162.price k

def w163 : Wallet := ⟨(52551429820210, 118747255799808), Row314Raw53FloorWallet.Page13.all_funded (52551429820210, 118747255799808) (by decide +kernel)⟩
theorem price163 (k : ℕ) : stock (52551429820210 + 118747255799808 * k) = 52551429820210 + 118747255799808 * k := w163.price k

def w164 : Wallet := ⟨(268599988018, 1855425871872), Row314Raw53FloorWallet.Page13.all_funded (268599988018, 1855425871872) (by decide +kernel)⟩
theorem price164 (k : ℕ) : stock (268599988018 + 1855425871872 * k) = 268599988018 + 1855425871872 * k := w164.price k

def w165 : Wallet := ⟨(14262886895410, 14843406974976), Row314Raw53FloorWallet.Page13.all_funded (14262886895410, 14843406974976) (by decide +kernel)⟩
theorem price165 (k : ℕ) : stock (14262886895410 + 14843406974976 * k) = 14262886895410 + 14843406974976 * k := w165.price k

def w166 : Wallet := ⟨(1845440188210, 1855425871872), Row314Raw53FloorWallet.Page13.all_funded (1845440188210, 1855425871872) (by decide +kernel)⟩
theorem price166 (k : ℕ) : stock (1845440188210 + 1855425871872 * k) = 1845440188210 + 1855425871872 * k := w166.price k

def w167 : Wallet := ⟨(8502052294450, 59373627899904), Row314Raw53FloorWallet.Page13.all_funded (8502052294450, 59373627899904) (by decide +kernel)⟩
theorem price167 (k : ℕ) : stock (8502052294450 + 59373627899904 * k) = 8502052294450 + 59373627899904 * k := w167.price k

def w168 : Wallet := ⟨(2180195979058, 7421703487488), Row314Raw53FloorWallet.Page13.all_funded (2180195979058, 7421703487488) (by decide +kernel)⟩
theorem price168 (k : ℕ) : stock (2180195979058 + 7421703487488 * k) = 2180195979058 + 7421703487488 * k := w168.price k

def w169 : Wallet := ⟨(63577080631090, 118747255799808), Row314Raw53FloorWallet.Page13.all_funded (63577080631090, 118747255799808) (by decide +kernel)⟩
theorem price169 (k : ℕ) : stock (63577080631090 + 118747255799808 * k) = 63577080631090 + 118747255799808 * k := w169.price k

def w170 : Wallet := ⟨(2476221566770, 3710851743744), Row314Raw53FloorWallet.Page14.all_funded (2476221566770, 3710851743744) (by decide +kernel)⟩
theorem price170 (k : ℕ) : stock (2476221566770 + 3710851743744 * k) = 2476221566770 + 3710851743744 * k := w170.price k

def w171 : Wallet := ⟨(11984080690, 28991029248), Row314Raw53FloorWallet.Page14.all_funded (11984080690, 28991029248) (by decide +kernel)⟩
theorem price171 (k : ℕ) : stock (11984080690 + 28991029248 * k) = 11984080690 + 28991029248 * k := w171.price k

def w172 : Wallet := ⟨(506455495335730, 949978046398464), Row314Raw53FloorWallet.Page14.all_funded (506455495335730, 949978046398464) (by decide +kernel)⟩
theorem price172 (k : ℕ) : stock (506455495335730 + 949978046398464 * k) = 506455495335730 + 949978046398464 * k := w172.price k

def w173 : Wallet := ⟨(4655903265586, 5566277615616), Row314Raw53FloorWallet.Page14.all_funded (4655903265586, 5566277615616) (by decide +kernel)⟩
theorem price173 (k : ℕ) : stock (4655903265586 + 5566277615616 * k) = 4655903265586 + 5566277615616 * k := w173.price k

def w174 : Wallet := ⟨(303172014898, 1391569403904), Row314Raw53FloorWallet.Page14.all_funded (303172014898, 1391569403904) (by decide +kernel)⟩
theorem price174 (k : ℕ) : stock (303172014898 + 1391569403904 * k) = 303172014898 + 1391569403904 * k := w174.price k

def w175 : Wallet := ⟨(161223768658738, 178120883699712), Row314Raw53FloorWallet.Page14.all_funded (161223768658738, 178120883699712) (by decide +kernel)⟩
theorem price175 (k : ℕ) : stock (161223768658738 + 178120883699712 * k) = 161223768658738 + 178120883699712 * k := w175.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
