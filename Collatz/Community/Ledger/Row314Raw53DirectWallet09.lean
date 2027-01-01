import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage11
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage12

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w144 : Wallet := ⟨(895464907570, 1236950581248), Row314Raw53FloorWallet.Page11.all_funded (895464907570, 1236950581248) (by decide +kernel)⟩
theorem price144 (k : ℕ) : stock (895464907570 + 1236950581248 * k) = 895464907570 + 1236950581248 * k := w144.price k

def w145 : Wallet := ⟨(841050104626, 1236950581248), Row314Raw53FloorWallet.Page11.all_funded (841050104626, 1236950581248) (by decide +kernel)⟩
theorem price145 (k : ℕ) : stock (841050104626 + 1236950581248 * k) = 841050104626 + 1236950581248 * k := w145.price k

def w146 : Wallet := ⟨(121658286898, 309237645312), Row314Raw53FloorWallet.Page11.all_funded (121658286898, 309237645312) (by decide +kernel)⟩
theorem price146 (k : ℕ) : stock (121658286898 + 309237645312 * k) = 121658286898 + 309237645312 * k := w146.price k

def w147 : Wallet := ⟨(82781807410, 309237645312), Row314Raw53FloorWallet.Page11.all_funded (82781807410, 309237645312) (by decide +kernel)⟩
theorem price147 (k : ℕ) : stock (82781807410 + 309237645312 * k) = 82781807410 + 309237645312 * k := w147.price k

def w148 : Wallet := ⟨(189601293106, 618475290624), Row314Raw53FloorWallet.Page11.all_funded (189601293106, 618475290624) (by decide +kernel)⟩
theorem price148 (k : ℕ) : stock (189601293106 + 618475290624 * k) = 189601293106 + 618475290624 * k := w148.price k

def w149 : Wallet := ⟨(6222652210, 38654705664), Row314Raw53FloorWallet.Page11.all_funded (6222652210, 38654705664) (by decide +kernel)⟩
theorem price149 (k : ℕ) : stock (6222652210 + 38654705664 * k) = 6222652210 + 38654705664 * k := w149.price k

def w150 : Wallet := ⟨(68833649458, 77309411328), Row314Raw53FloorWallet.Page11.all_funded (68833649458, 77309411328) (by decide +kernel)⟩
theorem price150 (k : ℕ) : stock (68833649458 + 77309411328 * k) = 68833649458 + 77309411328 * k := w150.price k

def w151 : Wallet := ⟨(1139576573746, 1855425871872), Row314Raw53FloorWallet.Page12.all_funded (1139576573746, 1855425871872) (by decide +kernel)⟩
theorem price151 (k : ℕ) : stock (1139576573746 + 1855425871872 * k) = 1139576573746 + 1855425871872 * k := w151.price k

def w152 : Wallet := ⟨(3161134632754, 3710851743744), Row314Raw53FloorWallet.Page12.all_funded (3161134632754, 3710851743744) (by decide +kernel)⟩
theorem price152 (k : ℕ) : stock (3161134632754 + 3710851743744 * k) = 3161134632754 + 3710851743744 * k := w152.price k

def w153 : Wallet := ⟨(12551057215282, 14843406974976), Row314Raw53FloorWallet.Page12.all_funded (12551057215282, 14843406974976) (by decide +kernel)⟩
theorem price153 (k : ℕ) : stock (12551057215282 + 14843406974976 * k) = 12551057215282 + 14843406974976 * k := w153.price k

def w154 : Wallet := ⟨(1069363924786, 14843406974976), Row314Raw53FloorWallet.Page12.all_funded (1069363924786, 14843406974976) (by decide +kernel)⟩
theorem price154 (k : ℕ) : stock (1069363924786 + 14843406974976 * k) = 1069363924786 + 14843406974976 * k := w154.price k

def w155 : Wallet := ⟨(281510055730, 1855425871872), Row314Raw53FloorWallet.Page12.all_funded (281510055730, 1855425871872) (by decide +kernel)⟩
theorem price155 (k : ℕ) : stock (281510055730 + 1855425871872 * k) = 281510055730 + 1855425871872 * k := w155.price k

def w156 : Wallet := ⟨(12243140775730, 29686813949952), Row314Raw53FloorWallet.Page12.all_funded (12243140775730, 29686813949952) (by decide +kernel)⟩
theorem price156 (k : ℕ) : stock (12243140775730 + 29686813949952 * k) = 12243140775730 + 29686813949952 * k := w156.price k

def w157 : Wallet := ⟨(5433759534898, 7421703487488), Row314Raw53FloorWallet.Page12.all_funded (5433759534898, 7421703487488) (by decide +kernel)⟩
theorem price157 (k : ℕ) : stock (5433759534898 + 7421703487488 * k) = 5433759534898 + 7421703487488 * k := w157.price k

def w158 : Wallet := ⟨(3240934998183730, 15199648742375424), Row314Raw53FloorWallet.Page12.all_funded (3240934998183730, 15199648742375424) (by decide +kernel)⟩
theorem price158 (k : ℕ) : stock (3240934998183730 + 15199648742375424 * k) = 3240934998183730 + 15199648742375424 * k := w158.price k

def w159 : Wallet := ⟨(327941001010, 1855425871872), Row314Raw53FloorWallet.Page12.all_funded (327941001010, 1855425871872) (by decide +kernel)⟩
theorem price159 (k : ℕ) : stock (327941001010 + 1855425871872 * k) = 327941001010 + 1855425871872 * k := w159.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
