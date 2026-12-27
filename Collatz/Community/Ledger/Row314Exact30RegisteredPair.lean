import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Exact30PositiveWallet001
import Collatz.Community.Ledger.Row314Exact30InteriorBuyer

namespace CollatzConjecture.Row314Exact30RegisteredPair
open Row314Common13TicketData (Entry)
open Row314Common13WalletAffine (Ray Registered)
open Row314Exact30RegisteredPages (valid verified pair)
open Row314Exact30OriginalClient (source buyer)
open Row314Exact30InteriorBuyer (at_buyer markedIndex)

def positive : Entry := ⟨482816, 531441, 0, 1, 2, 5306882191957055505187105588348210, 5841333965851681082096808370372608, 1, false, 42, 109, 2, 0⟩
def negative : Entry := ⟨1676, 2187, 0, 1, 1, 35831201265557197592026063339033138, 46730671726813448656774466962980864, 1, false, 42, 112, 0, 0⟩
def called : Ray := ⟨4527286617394,4947802324992,1⟩
def interior : Ray := ⟨372019762,1207959552,1⟩

theorem cofactor (k : ℕ) : Row314RunOneSourceOriginalClient.Witness (source (482816+531441*k)) := by
  have up : Registered called := by
    intro j
    simpa only [called, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Exact30PositiveWallets.ray36 j
  have lo : Registered interior := by
    intro j
    simpa only [interior, Row314Common13WalletAffine.val, Nat.one_mul] using Row314Common13SecondInterior.wallet j
  exact pair (verified up (by decide +kernel : valid called positive = true))
    (verified lo (by decide +kernel : valid interior negative = true))
    ⟨0,1,by decide,by decide⟩ ⟨220,243,by decide,by decide⟩ (by decide) (by decide) k

theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (markedIndex (482816+531441*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (482816+531441*k))) :=
  at_buyer (cofactor k) inv prior

#print axioms cofactor
#print axioms original
end CollatzConjecture.Row314Exact30RegisteredPair
