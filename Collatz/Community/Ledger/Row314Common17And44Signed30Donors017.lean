import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Common34F2
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34F27
import Collatz.Community.Ledger.Row314Shared54Carry014

namespace CollatzConjecture.Row314Common17And44Signed30Donors017
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨152, 19683, 0, 1, 2, 363018516288670191721782998458162, 46730671726813448656774466962980864, 1, false, 42, 112, 2, 0⟩
private def fee0 : Ray := ⟨198693347122, 309237645312, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 j
  · decide +kernel

def entry1 : Entry := ⟨233, 2187, 0, 1, 2, 446849965999392354621886258, 4178047632588158427784544256, 1, false, 42, 87, 2, 0⟩
private def fee1 : Ray := ⟨10964968574770, 14843406974976, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet80 j
  · decide +kernel

def entry2 : Entry := ⟨395, 19683, 0, 1, 2, 14686568585300103045084098954290, 730166745731460135262101046296576, 1, false, 42, 106, 2, 0⟩
private def fee2 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry3 : Entry := ⟨530, 2187, 0, 1, 2, 2769549040767954435990771099538, 11408855402054064613470328848384, 1073741824, false, 42, 100, 2, 0⟩
private def fee3 : Ray := ⟨4989020050, 4831838208, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry316 j
  · decide +kernel

def entry4 : Entry := ⟨719, 729, 0, 1, 2, 5501219981853710243228347090, 5570730176784211237046059008, 1073741824, false, 42, 89, 2, 0⟩
private def fee4 : Ray := ⟨9375378130, 9663676416, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry311 j
  · decide +kernel

def entry5 : Entry := ⟨881, 19683, 0, 1, 2, 2246386673713030172715969298, 50136571591057901133414531072, 1073741824, true, 42, 89, 2, 0⟩
private def fee5 : Ray := ⟨71135587090, 86973087744, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1873 j
  · decide +kernel

def entry6 : Entry := ⟨962, 2187, 0, 1, 2, 1839532510195445163883401010, 4178047632588158427784544256, 1, false, 42, 87, 2, 0⟩
private def fee6 : Ray := ⟨1069363924786, 14843406974976, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet872 j
  · decide +kernel

def entry7 : Entry := ⟨2312, 6561, 0, 1, 2, 35348594069653232559516731026, 100273143182115802266829062144, 1073741824, false, 42, 90, 2, 0⟩
private def fee7 : Ray := ⟨149603986, 2717908992, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry281 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors017

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors017.verified0
