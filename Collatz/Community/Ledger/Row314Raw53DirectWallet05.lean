import Collatz.Community.Ledger.Row314Raw53DirectBook
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage01
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage02
import Collatz.Community.Ledger.Row314Raw53FloorWalletPage03

namespace CollatzConjecture.Row314Raw53DirectBook.Prices
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)

def w80 : Wallet := ⟨(20723507564338, 29686813949952), Row314Raw53FloorWallet.Page01.all_funded (20723507564338, 29686813949952) (by decide +kernel)⟩
theorem price80 (k : ℕ) : stock (20723507564338 + 29686813949952 * k) = 20723507564338 + 29686813949952 * k := w80.price k

def w81 : Wallet := ⟨(285398175538, 927712935936), Row314Raw53FloorWallet.Page01.all_funded (285398175538, 927712935936) (by decide +kernel)⟩
theorem price81 (k : ℕ) : stock (285398175538 + 927712935936 * k) = 285398175538 + 927712935936 * k := w81.price k

def w82 : Wallet := ⟨(747782442802, 1855425871872), Row314Raw53FloorWallet.Page01.all_funded (747782442802, 1855425871872) (by decide +kernel)⟩
theorem price82 (k : ℕ) : stock (747782442802 + 1855425871872 * k) = 747782442802 + 1855425871872 * k := w82.price k

def w83 : Wallet := ⟨(75779444530, 463856467968), Row314Raw53FloorWallet.Page01.all_funded (75779444530, 463856467968) (by decide +kernel)⟩
theorem price83 (k : ℕ) : stock (75779444530 + 463856467968 * k) = 75779444530 + 463856467968 * k := w83.price k

def w84 : Wallet := ⟨(92133848420146, 118747255799808), Row314Raw53FloorWallet.Page01.all_funded (92133848420146, 118747255799808) (by decide +kernel)⟩
theorem price84 (k : ℕ) : stock (92133848420146 + 118747255799808 * k) = 92133848420146 + 118747255799808 * k := w84.price k

def w85 : Wallet := ⟨(887075278642, 1855425871872), Row314Raw53FloorWallet.Page01.all_funded (887075278642, 1855425871872) (by decide +kernel)⟩
theorem price85 (k : ℕ) : stock (887075278642 + 1855425871872 * k) = 887075278642 + 1855425871872 * k := w85.price k

def w86 : Wallet := ⟨(9315084570418, 14843406974976), Row314Raw53FloorWallet.Page02.all_funded (9315084570418, 14843406974976) (by decide +kernel)⟩
theorem price86 (k : ℕ) : stock (9315084570418 + 14843406974976 * k) = 9315084570418 + 14843406974976 * k := w86.price k

def w87 : Wallet := ⟨(6106593005362, 59373627899904), Row314Raw53FloorWallet.Page02.all_funded (6106593005362, 59373627899904) (by decide +kernel)⟩
theorem price87 (k : ℕ) : stock (6106593005362 + 59373627899904 * k) = 6106593005362 + 59373627899904 * k := w87.price k

def w88 : Wallet := ⟨(8009129299762, 29686813949952), Row314Raw53FloorWallet.Page02.all_funded (8009129299762, 29686813949952) (by decide +kernel)⟩
theorem price88 (k : ℕ) : stock (8009129299762 + 29686813949952 * k) = 8009129299762 + 29686813949952 * k := w88.price k

def w89 : Wallet := ⟨(692858031922, 927712935936), Row314Raw53FloorWallet.Page02.all_funded (692858031922, 927712935936) (by decide +kernel)⟩
theorem price89 (k : ℕ) : stock (692858031922 + 927712935936 * k) = 692858031922 + 927712935936 * k := w89.price k

def w90 : Wallet := ⟨(608489606962, 1855425871872), Row314Raw53FloorWallet.Page02.all_funded (608489606962, 1855425871872) (by decide +kernel)⟩
theorem price90 (k : ℕ) : stock (608489606962 + 1855425871872 * k) = 608489606962 + 1855425871872 * k := w90.price k

def w91 : Wallet := ⟨(48084470894386, 59373627899904), Row314Raw53FloorWallet.Page02.all_funded (48084470894386, 59373627899904) (by decide +kernel)⟩
theorem price91 (k : ℕ) : stock (48084470894386 + 59373627899904 * k) = 48084470894386 + 59373627899904 * k := w91.price k

def w92 : Wallet := ⟨(4654097141554, 7421703487488), Row314Raw53FloorWallet.Page02.all_funded (4654097141554, 7421703487488) (by decide +kernel)⟩
theorem price92 (k : ℕ) : stock (4654097141554 + 7421703487488 * k) = 4654097141554 + 7421703487488 * k := w92.price k

def w93 : Wallet := ⟨(1214382329650, 4947802324992), Row314Raw53FloorWallet.Page03.all_funded (1214382329650, 4947802324992) (by decide +kernel)⟩
theorem price93 (k : ℕ) : stock (1214382329650 + 4947802324992 * k) = 1214382329650 + 4947802324992 * k := w93.price k

def w94 : Wallet := ⟨(201070761725746, 316659348799488), Row314Raw53FloorWallet.Page03.all_funded (201070761725746, 316659348799488) (by decide +kernel)⟩
theorem price94 (k : ℕ) : stock (201070761725746 + 316659348799488 * k) = 201070761725746 + 316659348799488 * k := w94.price k

def w95 : Wallet := ⟨(106607922994, 154618822656), Row314Raw53FloorWallet.Page03.all_funded (106607922994, 154618822656) (by decide +kernel)⟩
theorem price95 (k : ℕ) : stock (106607922994 + 154618822656 * k) = 106607922994 + 154618822656 * k := w95.price k

end CollatzConjecture.Row314Raw53DirectBook.Prices
