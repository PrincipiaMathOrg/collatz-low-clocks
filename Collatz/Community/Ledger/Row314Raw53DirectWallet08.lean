import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage08
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage09
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage10
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage11

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w128 : Wallet := ⟨(383620386610, 927712935936), Row314Raw53FloorWallet.Page08.all_funded (383620386610, 927712935936) (by decide +kernel)⟩
theorem price128 (k : ℕ) : stock (383620386610 + 927712935936 * k) = 383620386610 + 927712935936 * k := w128.price k

def w129 : Wallet := ⟨(1226964897586, 1855425871872), Row314Raw53FloorWallet.Page09.all_funded (1226964897586, 1855425871872) (by decide +kernel)⟩
theorem price129 (k : ℕ) : stock (1226964897586 + 1855425871872 * k) = 1226964897586 + 1855425871872 * k := w129.price k

def w130 : Wallet := ⟨(28293261594418, 59373627899904), Row314Raw53FloorWallet.Page09.all_funded (28293261594418, 59373627899904) (by decide +kernel)⟩
theorem price130 (k : ℕ) : stock (28293261594418 + 59373627899904 * k) = 28293261594418 + 59373627899904 * k := w130.price k

def w131 : Wallet := ⟨(7127998304050, 7421703487488), Row314Raw53FloorWallet.Page09.all_funded (7127998304050, 7421703487488) (by decide +kernel)⟩
theorem price131 (k : ℕ) : stock (7127998304050 + 7421703487488 * k) = 7127998304050 + 7421703487488 * k := w131.price k

def w132 : Wallet := ⟨(2320404274, 3710851743744), Row314Raw53FloorWallet.Page09.all_funded (2320404274, 3710851743744) (by decide +kernel)⟩
theorem price132 (k : ℕ) : stock (2320404274 + 3710851743744 * k) = 2320404274 + 3710851743744 * k := w132.price k

def w133 : Wallet := ⟨(2320404274, 28991029248), Row314Raw53FloorWallet.Page09.all_funded (2320404274, 28991029248) (by decide +kernel)⟩
theorem price133 (k : ℕ) : stock (2320404274 + 28991029248 * k) = 2320404274 + 28991029248 * k := w133.price k

def w134 : Wallet := ⟨(113561183026, 154618822656), Row314Raw53FloorWallet.Page10.all_funded (113561183026, 154618822656) (by decide +kernel)⟩
theorem price134 (k : ℕ) : stock (113561183026 + 154618822656 * k) = 113561183026 + 154618822656 * k := w134.price k

def w135 : Wallet := ⟨(3669893938, 77309411328), Row314Raw53FloorWallet.Page10.all_funded (3669893938, 77309411328) (by decide +kernel)⟩
theorem price135 (k : ℕ) : stock (3669893938 + 77309411328 * k) = 3669893938 + 77309411328 * k := w135.price k

def w136 : Wallet := ⟨(218346955570, 618475290624), Row314Raw53FloorWallet.Page10.all_funded (218346955570, 618475290624) (by decide +kernel)⟩
theorem price136 (k : ℕ) : stock (218346955570 + 618475290624 * k) = 218346955570 + 618475290624 * k := w136.price k

def w137 : Wallet := ⟨(4179501874, 38654705664), Row314Raw53FloorWallet.Page10.all_funded (4179501874, 38654705664) (by decide +kernel)⟩
theorem price137 (k : ℕ) : stock (4179501874 + 38654705664 * k) = 4179501874 + 38654705664 * k := w137.price k

def w138 : Wallet := ⟨(3131974450, 77309411328), Row314Raw53FloorWallet.Page10.all_funded (3131974450, 77309411328) (by decide +kernel)⟩
theorem price138 (k : ℕ) : stock (3131974450 + 77309411328 * k) = 3131974450 + 77309411328 * k := w138.price k

def w139 : Wallet := ⟨(5604516658, 154618822656), Row314Raw53FloorWallet.Page10.all_funded (5604516658, 154618822656) (by decide +kernel)⟩
theorem price139 (k : ℕ) : stock (5604516658 + 154618822656 * k) = 5604516658 + 154618822656 * k := w139.price k

def w140 : Wallet := ⟨(133865284402, 1236950581248), Row314Raw53FloorWallet.Page10.all_funded (133865284402, 1236950581248) (by decide +kernel)⟩
theorem price140 (k : ℕ) : stock (133865284402 + 1236950581248 * k) = 133865284402 + 1236950581248 * k := w140.price k

def w141 : Wallet := ⟨(696604566322, 1236950581248), Row314Raw53FloorWallet.Page10.all_funded (696604566322, 1236950581248) (by decide +kernel)⟩
theorem price141 (k : ℕ) : stock (696604566322 + 1236950581248 * k) = 696604566322 + 1236950581248 * k := w141.price k

def w142 : Wallet := ⟨(139102921522, 618475290624), Row314Raw53FloorWallet.Page10.all_funded (139102921522, 618475290624) (by decide +kernel)⟩
theorem price142 (k : ℕ) : stock (139102921522 + 618475290624 * k) = 139102921522 + 618475290624 * k := w142.price k

def w143 : Wallet := ⟨(7982687026, 19327352832), Row314Raw53FloorWallet.Page11.all_funded (7982687026, 19327352832) (by decide +kernel)⟩
theorem price143 (k : ℕ) : stock (7982687026 + 19327352832 * k) = 7982687026 + 19327352832 * k := w143.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
