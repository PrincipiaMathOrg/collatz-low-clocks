import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Common34C27
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Common34C48

namespace CollatzConjecture.Row314Common17And44Signed30Donors014
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨4085549, 14348907, 0, 1, 1, 6314951730176043962079601519762834, 22178814901593101608586319281258496, 1073741824, false, 42, 103, 0, 0⟩
private def fee0 : Ray := ⟨40131632530, 73383542784, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry894 j
  · decide +kernel

def entry1 : Entry := ⟨4131935, 14348907, 0, 1, 1, 7569362525382425692081153490495122, 26286002846332564869435637666676736, 1073741824, false, 42, 108, 0, 0⟩
private def fee1 : Ray := ⟨2052007570, 10871635968, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry177 j
  · decide +kernel

def entry2 : Entry := ⟨4143707, 14348907, 0, 1, 1, 3373745710743902116453920980546098, 11682667931703362164193616740745216, 1, false, 42, 110, 0, 0⟩
private def fee2 : Ray := ⟨729231922, 2415919104, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet109 j
  · decide +kernel

def entry3 : Entry := ⟨4223816, 14348907, 0, 1, 1, 17409781950320206144371578255515954, 59143506404248270956230184750022656, 1, true, 42, 106, 0, 0⟩
private def fee3 : Ray := ⟨47681708338, 48922361856, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet222 j
  · decide +kernel

def entry4 : Entry := ⟨4341914, 14348907, 0, 1, 1, 339371800287911750818062782908478002, 1121536121443522767762587207111540736, 1, false, 42, 115, 0, 0⟩
private def fee4 : Ray := ⟨47992418866, 57982058496, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet513 j
  · decide +kernel

def entry5 : Entry := ⟨4398695, 14348907, 0, 1, 1, 32232178533259778098681316607207058, 105144011385330259477742550666706944, 1073741824, false, 42, 110, 0, 0⟩
private def fee5 : Ray := ⟨2703173266, 5435817984, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry468 j
  · decide +kernel

def entry6 : Entry := ⟨4447538, 14348907, 0, 1, 1, 452640052352685439000768430946610, 1460333491462920270524202092593152, 1, false, 42, 107, 0, 0⟩
private def fee6 : Ray := ⟨1627863346, 2415919104, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 j
  · decide +kernel

def entry7 : Entry := ⟨4927139, 14348907, 0, 1, 1, 52887363514680211658166382544530, 154019547927729872281849439453184, 1073741824, false, 42, 99, 0, 0⟩
private def fee7 : Ray := ⟨3471492754, 8153726976, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1550 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors014

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors014.verified0
