import Collatz.Community.Ledger.Row314Exact62Wallet00
import Collatz.Community.Ledger.Row314Exact62Wallet01
import Collatz.Community.Ledger.Row314Exact62Wallet02
import Collatz.Community.Ledger.Row314Exact62Wallet03
import Collatz.Community.Ledger.Row314Raw53DirectBook

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w0 : Wallet := ⟨(32396682034, 77309411328), Row314Exact62Coupons.wallet2⟩
theorem price0 (k : ℕ) : stock (32396682034 + 77309411328 * k) = 32396682034 + 77309411328 * k := w0.price k

def w1 : Wallet := ⟨(2949771826, 4831838208), Row314Exact62Coupons.wallet3⟩
theorem price1 (k : ℕ) : stock (2949771826 + 4831838208 * k) = 2949771826 + 4831838208 * k := w1.price k

def w2 : Wallet := ⟨(674009650, 1207959552), Row314Exact62Coupons.wallet7⟩
theorem price2 (k : ℕ) : stock (674009650 + 1207959552 * k) = 674009650 + 1207959552 * k := w2.price k

def w3 : Wallet := ⟨(372019762, 1207959552), Row314Exact62Coupons.wallet8⟩
theorem price3 (k : ℕ) : stock (372019762 + 1207959552 * k) = 372019762 + 1207959552 * k := w3.price k

def w4 : Wallet := ⟨(70029874, 1207959552), Row314Exact62Coupons.wallet17⟩
theorem price4 (k : ℕ) : stock (70029874 + 1207959552 * k) = 70029874 + 1207959552 * k := w4.price k

def w5 : Wallet := ⟨(654015538, 2415919104), Row314Exact62Coupons.wallet25⟩
theorem price5 (k : ℕ) : stock (654015538 + 2415919104 * k) = 654015538 + 2415919104 * k := w5.price k

def w6 : Wallet := ⟨(43461082162, 77309411328), Row314Exact62Coupons.wallet33⟩
theorem price6 (k : ℕ) : stock (43461082162 + 77309411328 * k) = 43461082162 + 77309411328 * k := w6.price k

def w7 : Wallet := ⟨(16391605042, 38654705664), Row314Exact62Coupons.wallet36⟩
theorem price7 (k : ℕ) : stock (16391605042 + 38654705664 * k) = 16391605042 + 38654705664 * k := w7.price k

def w8 : Wallet := ⟨(145916596018, 463856467968), Row314Exact62Coupons.wallet40⟩
theorem price8 (k : ℕ) : stock (145916596018 + 463856467968 * k) = 145916596018 + 463856467968 * k := w8.price k

def w9 : Wallet := ⟨(11934093106, 38654705664), Row314Exact62Coupons.wallet44⟩
theorem price9 (k : ℕ) : stock (11934093106 + 38654705664 * k) = 11934093106 + 38654705664 * k := w9.price k

def w10 : Wallet := ⟨(198693347122, 309237645312), Row314Exact62Coupons.wallet51⟩
theorem price10 (k : ℕ) : stock (198693347122 + 309237645312 * k) = 198693347122 + 309237645312 * k := w10.price k

def w11 : Wallet := ⟨(401573170, 1207959552), Row314Exact62Coupons.wallet54⟩
theorem price11 (k : ℕ) : stock (401573170 + 1207959552 * k) = 401573170 + 1207959552 * k := w11.price k

def w12 : Wallet := ⟨(21647757106, 28991029248), Row314Exact62Coupons.wallet58⟩
theorem price12 (k : ℕ) : stock (21647757106 + 28991029248 * k) = 21647757106 + 28991029248 * k := w12.price k

def w13 : Wallet := ⟨(269733682, 301989888), Row314Exact62Coupons.wallet68⟩
theorem price13 (k : ℕ) : stock (269733682 + 301989888 * k) = 269733682 + 301989888 * k := w13.price k

def w14 : Wallet := ⟨(9242551090, 19327352832), Row314Exact62Coupons.wallet80⟩
theorem price14 (k : ℕ) : stock (9242551090 + 19327352832 * k) = 9242551090 + 19327352832 * k := w14.price k

def w15 : Wallet := ⟨(1306436953906, 1391569403904), Row314Exact62Coupons.wallet81⟩
theorem price15 (k : ℕ) : stock (1306436953906 + 1391569403904 * k) = 1306436953906 + 1391569403904 * k := w15.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
