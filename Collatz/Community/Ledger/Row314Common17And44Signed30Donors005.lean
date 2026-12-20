import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Exact30ComplementWallet051
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C12
import Collatz.Community.Ledger.Row314Common34C73
import Collatz.Community.Ledger.Row314Exact30ComplementWallet024
import Collatz.Community.Ledger.Row314Exact30ComplementWallet113

namespace CollatzConjecture.Row314Common17And44Signed30Donors005
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨368702, 1594323, 0, 1, 3, 337716509577521430684013335617842, 1460333491462920270524202092593152, 1, false, 42, 107, 1, 0⟩
private def fee0 : Ray := ⟨33142546738, 38654705664, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 j
  · decide +kernel

def entry1 : Entry := ⟨811772, 1594323, 0, 1, 1, 4461301099319167261063802198060434, 8762000948777521623145212555558912, 1073741824, false, 42, 108, 0, 0⟩
private def fee1 : Ray := ⟨82683784594, 28991029248, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry7 j
  · decide +kernel

def entry2 : Entry := ⟨1462364, 1594323, 0, 1, 1, 2057418806918200328019865174152634162, 2243072242887045535525174414223081472, 1, false, 42, 116, 0, 0⟩
private def fee2 : Ray := ⟨7603955926622002, 7599824371187712, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1242 j
  · decide +kernel

def entry3 : Entry := ⟨424673, 4782969, 0, 1, 1, 64830602555633729843728366964626, 730166745731460135262101046296576, 1073741824, false, 42, 106, 0, 0⟩
private def fee3 : Ray := ⟨35970355090, 38654705664, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry284 j
  · decide +kernel

def entry4 : Entry := ⟨1364597, 4782969, 0, 1, 1, 29294879705302829987625126529042, 102679698618486581521232959635456, 1073741824, true, 42, 100, 0, 0⟩
private def fee4 : Ray := ⟨54915696658, 86973087744, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry413 j
  · decide +kernel

def entry5 : Entry := ⟨144170, 14348907, 0, 1, 1, 234763636498875110976471769356946, 23365335863406724328387233481490432, 1073741824, true, 42, 111, 0, 0⟩
private def fee5 : Ray := ⟨126773435026, 154618822656, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry2353 j
  · decide +kernel

def entry6 : Entry := ⟨1920419, 43046721, 0, 1, 1, 1563577492318561102026432140596018, 35048003795110086492580850222235648, 1, false, 42, 110, 0, 0⟩
private def fee6 : Ray := ⟨521005224754, 927712935936, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray594 j
  · decide +kernel

def entry7 : Entry := ⟨10509227, 43046721, 0, 1, 1, 1353658391513844458644319768329618, 5544703725398275402146579820314624, 1073741824, true, 42, 101, 0, 0⟩
private def fee7 : Ray := ⟨76996590994, 146767085568, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Exact30ComplementWallets.ray2713 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors005

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors005.verified0
