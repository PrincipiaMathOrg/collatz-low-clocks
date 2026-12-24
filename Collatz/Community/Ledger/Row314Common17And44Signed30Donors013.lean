import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Shared54Carry005

namespace CollatzConjecture.Row314Common17And44Signed30Donors013
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨4004792, 4782969, 0, 1, 3, 305685297336893280428054927475730, 365083372865730067631050523148288, 1073741824, false, 42, 105, 1, 0⟩
private def fee0 : Ray := ⟨4057302034, 4831838208, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry20 j
  · decide +kernel

def entry1 : Entry := ⟨4017833, 4782969, 0, 1, 3, 690031608957384310961927122241170, 821437588947892652169863677083648, 1073741824, false, 42, 103, 1, 0⟩
private def fee1 : Ray := ⟨1357563538, 2717908992, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry56 j
  · decide +kernel

def entry2 : Entry := ⟨4271363, 4782969, 0, 1, 1, 20866088031347339565250238295035698, 23365335863406724328387233481490432, 1, false, 42, 111, 0, 0⟩
private def fee2 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry3 : Entry := ⟨4395698, 4782969, 0, 1, 1, 47182935813653179351431218120338, 51339849309243290760616479817728, 1073741824, false, 42, 99, 0, 0⟩
private def fee3 : Ray := ⟨2263533202, 2717908992, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry223 j
  · decide +kernel

def entry4 : Entry := ⟨324206, 14348907, 0, 1, 1, 148480013040967419893925963310738, 6571500711583141217358909416669184, 1073741824, false, 42, 106, 0, 0⟩
private def fee4 : Ray := ⟨2703173266, 5435817984, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry468 j
  · decide +kernel

def entry5 : Entry := ⟨943289, 14348907, 0, 1, 1, 192003173281193845553816003511346, 2920666982925840541048404185186304, 1, false, 42, 108, 0, 0⟩
private def fee5 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry6 : Entry := ⟨1527164, 14348907, 0, 1, 1, 174852433908176091228403978946194, 1642875177895785304339727354167296, 1073741824, false, 42, 104, 0, 0⟩
private def fee6 : Ray := ⟨10365650578, 5435817984, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1067 j
  · decide +kernel

def entry7 : Entry := ⟨3095648, 14348907, 0, 1, 1, 2126614135863627044186101717091986, 9857251067374711826038364125003776, 1073741824, false, 42, 105, 0, 0⟩
private def fee7 : Ray := ⟨4448536210, 4076863488, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry108 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors013

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors013.verified0
