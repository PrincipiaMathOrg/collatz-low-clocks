import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry011

namespace CollatzConjecture.Row314Common17And44Signed30Donors016
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨704852, 1594323, 0, 1, 1, 3966664179462741900763824060906135346, 8972288971548182142100697656892325888, 1, false, 42, 118, 0, 0⟩
private def fee0 : Ray := ⟨456942477106, 463856467968, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 j
  · decide +kernel

def entry1 : Entry := ⟨727451, 1594323, 0, 1, 1, 1364614467093889678917177996158244658, 2990762990516060714033565885630775296, 1, false, 42, 118, 0, 0⟩
private def fee1 : Ray := ⟨63657547570, 154618822656, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 j
  · decide +kernel

def entry2 : Entry := ⟨307790, 1594323, 0, 1, 1, 18043113825930561891478225866756658, 93461343453626897313548933925961728, 1, false, 42, 113, 0, 0⟩
private def fee2 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry3 : Entry := ⟨2853215, 4782969, 0, 1, 1, 14272795878529699460342930573194813234, 23926103924128485712268527085046202368, 1, false, 42, 121, 0, 0⟩
private def fee3 : Ray := ⟨50960129842, 309237645312, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet92 j
  · decide +kernel

def entry4 : Entry := ⟨2924738, 4782969, 0, 1, 1, 14287675039948047588088300992612658, 23365335863406724328387233481490432, 1, false, 42, 111, 0, 0⟩
private def fee4 : Ray := ⟨1460530, 603979776, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j
  · decide +kernel

def entry5 : Entry := ⟨121733, 1594323, 0, 1, 1, 1784051002423541464471157840056882, 23365335863406724328387233481490432, 1, false, 42, 111, 0, 0⟩
private def fee5 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry6 : Entry := ⟨71, 2187, 0, 1, 2, 11721809593860035064605790994, 356526731314189519170947776512, 1073741824, false, 42, 95, 2, 0⟩
private def fee6 : Ray := ⟨5762536210, 77309411328, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry34 j
  · decide +kernel

def entry7 : Entry := ⟨125, 6561, 0, 1, 2, 1924213008947965137240376978, 100273143182115802266829062144, 1073741824, false, 42, 90, 2, 0⟩
private def fee7 : Ray := ⟨1055573650, 2717908992, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry222 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors016

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors016.verified0
