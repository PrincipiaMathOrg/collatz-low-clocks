import Collatz.Community.Ledger.WalletPumpedContacts
import Collatz.Community.Ledger.WalletCriticalBookPrices
import Collatz.Community.Ledger.WalletCriticalOriginalTickets
namespace CollatzConjecture.WalletPumpedOriginal
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx index_eq)
open WalletLadderWords (C)
open WalletPumpedContacts (port target input value clock suffix)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open WalletCappedBlocks (Ticket)
def physical (b:Bool):Row:=if b then .r40 else .r29
theorem rates (b:Bool) (R:ℕ):old (axis (physical b) R)=K*(2^30*axis (physical b) R):=by
  cases b with
  | false=>exact WalletCriticalOriginalTickets.rates false R
  | true=>exact WalletCriticalOriginalTickets.rates true R
theorem ticket (z:Row) {m R u g:ℕ}
    (eq:3^m*(port false u+1)=2^m*(target z false R+1))
    (tariff:K*(2^30*axis z R)≤old (axis z R))
    (price:2^g*input u<2^30*axis z R):
    Ticket old g (idx z R) (79341+2^17*u) (clock z) (37+m+suffix z):=by
  unfold Ticket
  rw [←index_eq]
  refine ⟨?_,(WalletPumpedContacts.contact z eq false).symm,(WalletPumpedContacts.contact z eq true).symm⟩
  calc
    _≤2^g*(K*input u):=Nat.mul_le_mul_left _ (WalletCurrentGateBlocks.ceiling _)
    _=K*(2^g*input u):=by ring
    _<K*(2^30*axis z R):=Nat.mul_lt_mul_of_pos_left price (Nat.succ_pos _)
    _≤_:=tariff
theorem no_source (b:Bool) {m R u g:ℕ}
    (eq:3^m*(port false u+1)=2^m*(target (physical b) false R+1))
    (price:2^g*input u<2^30*axis (physical b) R):
    ¬Row314ResidualBuyerRank.Source (idx (physical b) R):=
  WalletCurrentGateBlocks.no_source (ticket _ eq (rates b R).ge price)
#print axioms ticket
#print axioms no_source
end CollatzConjecture.WalletPumpedOriginal
