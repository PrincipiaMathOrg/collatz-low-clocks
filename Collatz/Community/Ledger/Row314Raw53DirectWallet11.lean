import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage14
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage15
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage16
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage17

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w176 : Wallet := ⟨(13440185127730, 22265110462464), Row314Raw53FloorWallet.Page14.all_funded (13440185127730, 22265110462464) (by decide +kernel)⟩
theorem price176 (k : ℕ) : stock (13440185127730 + 22265110462464 * k) = 13440185127730 + 22265110462464 * k := w176.price k

def w177 : Wallet := ⟨(10067260068658, 22265110462464), Row314Raw53FloorWallet.Page15.all_funded (10067260068658, 22265110462464) (by decide +kernel)⟩
theorem price177 (k : ℕ) : stock (10067260068658 + 22265110462464 * k) = 10067260068658 + 22265110462464 * k := w177.price k

def w178 : Wallet := ⟨(23811725841202, 89060441849856), Row314Raw53FloorWallet.Page15.all_funded (23811725841202, 89060441849856) (by decide +kernel)⟩
theorem price178 (k : ℕ) : stock (23811725841202 + 89060441849856 * k) = 23811725841202 + 89060441849856 * k := w178.price k

def w179 : Wallet := ⟨(4415732241202, 4947802324992), Row314Raw53FloorWallet.Page15.all_funded (4415732241202, 4947802324992) (by decide +kernel)⟩
theorem price179 (k : ℕ) : stock (4415732241202 + 4947802324992 * k) = 4415732241202 + 4947802324992 * k := w179.price k

def w180 : Wallet := ⟨(4009857831730, 4947802324992), Row314Raw53FloorWallet.Page15.all_funded (4009857831730, 4947802324992) (by decide +kernel)⟩
theorem price180 (k : ℕ) : stock (4009857831730 + 4947802324992 * k) = 4009857831730 + 4947802324992 * k := w180.price k

def w181 : Wallet := ⟨(12650494258, 309237645312), Row314Raw53FloorWallet.Page16.all_funded (12650494258, 309237645312) (by decide +kernel)⟩
theorem price181 (k : ℕ) : stock (12650494258 + 309237645312 * k) = 12650494258 + 309237645312 * k := w181.price k

def w182 : Wallet := ⟨(580429232434, 4947802324992), Row314Raw53FloorWallet.Page16.all_funded (580429232434, 4947802324992) (by decide +kernel)⟩
theorem price182 (k : ℕ) : stock (580429232434 + 4947802324992 * k) = 580429232434 + 4947802324992 * k := w182.price k

def w183 : Wallet := ⟨(317811276082, 618475290624), Row314Raw53FloorWallet.Page16.all_funded (317811276082, 618475290624) (by decide +kernel)⟩
theorem price183 (k : ℕ) : stock (317811276082 + 618475290624 * k) = 317811276082 + 618475290624 * k := w183.price k

def w184 : Wallet := ⟨(43075975474, 154618822656), Row314Raw53FloorWallet.Page16.all_funded (43075975474, 154618822656) (by decide +kernel)⟩
theorem price184 (k : ℕ) : stock (43075975474 + 154618822656 * k) = 43075975474 + 154618822656 * k := w184.price k

def w185 : Wallet := ⟨(21257206066, 309237645312), Row314Raw53FloorWallet.Page16.all_funded (21257206066, 309237645312) (by decide +kernel)⟩
theorem price185 (k : ℕ) : stock (21257206066 + 309237645312 * k) = 21257206066 + 309237645312 * k := w185.price k

def w186 : Wallet := ⟨(580826933180722, 1266637395197952), Row314Raw53FloorWallet.Page16.all_funded (580826933180722, 1266637395197952) (by decide +kernel)⟩
theorem price186 (k : ℕ) : stock (580826933180722 + 1266637395197952 * k) = 580826933180722 + 1266637395197952 * k := w186.price k

def w187 : Wallet := ⟨(248768837938, 309237645312), Row314Raw53FloorWallet.Page16.all_funded (248768837938, 309237645312) (by decide +kernel)⟩
theorem price187 (k : ℕ) : stock (248768837938 + 309237645312 * k) = 248768837938 + 309237645312 * k := w187.price k

def w188 : Wallet := ⟨(38027892570418, 316659348799488), Row314Raw53FloorWallet.Page16.all_funded (38027892570418, 316659348799488) (by decide +kernel)⟩
theorem price188 (k : ℕ) : stock (38027892570418 + 316659348799488 * k) = 38027892570418 + 316659348799488 * k := w188.price k

def w189 : Wallet := ⟨(1193773648021418059637554, 77309411328), Row314Raw53FloorWallet.Page16.all_funded (1193773648021418059637554, 77309411328) (by decide +kernel)⟩
theorem price189 (k : ℕ) : stock (1193773648021418059637554 + 77309411328 * k) = 1193773648021418059637554 + 77309411328 * k := w189.price k

def w190 : Wallet := ⟨(6033134386, 6115295232), Row314Raw53FloorWallet.Page16.all_funded (6033134386, 6115295232) (by decide +kernel)⟩
theorem price190 (k : ℕ) : stock (6033134386 + 6115295232 * k) = 6033134386 + 6115295232 * k := w190.price k

def w191 : Wallet := ⟨(3161862825778, 12524124635136), Row314Raw53FloorWallet.Page17.all_funded (3161862825778, 12524124635136) (by decide +kernel)⟩
theorem price191 (k : ℕ) : stock (3161862825778 + 12524124635136 * k) = 3161862825778 + 12524124635136 * k := w191.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
