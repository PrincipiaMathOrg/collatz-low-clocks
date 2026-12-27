import Collatz.Community.Ledger.WalletNestedPrice
import Collatz.Community.Ledger.WalletPumpedOriginal
import Collatz.Community.Ledger.WalletCriticalBookTransfer
namespace CollatzConjecture.WalletNestedOriginal
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx index_eq)
open WalletCriticalBookTransfer (Licensed)
open WalletNestedSeed (n donor Ball suffix)
open WalletCappedBlocks (Ticket)
open WalletPumpedContacts (clock)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
def depth (g:ℕ):ℕ:=WalletPumpedPhysical.lengthFor (g+32)
theorem ticket (z:Row) {g R:ℕ} (hit:Ball z (depth g) R) (lic:Licensed z R):
    ∃t:ℕ, Ticket old g (idx z R) (n t) (clock z) (169+depth g+suffix z):=by
  obtain ⟨t,lt,dyn⟩:=WalletNestedPrice.affordable z g R hit
  refine ⟨t,?_⟩
  unfold Ticket
  rw [←index_eq]
  refine ⟨?_,(dyn false).symm,(dyn true).symm⟩
  calc
    _≤2^g*(K*donor t):=Nat.mul_le_mul_left _ (WalletCurrentGateBlocks.ceiling _)
    _=K*(2^g*donor t):=by ring
    _<K*(2^30*axis z R):=Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)
    _=_:=(WalletCriticalBookTransfer.price lic).symm
theorem exclude (b:Bool) {g R:ℕ} (hit:Ball (WalletPumpedOriginal.physical b) (depth g) R):
    ¬Row314ResidualBuyerRank.Source (idx (WalletPumpedOriginal.physical b) R):=by
  have neq:WalletPumpedOriginal.physical b ≠ .k24:=by cases b <;> decide
  obtain ⟨t,h⟩:=ticket _ hit (fun k=>(neq k).elim)
  exact WalletCurrentGateBlocks.no_source h
#print axioms ticket
#print axioms exclude
end CollatzConjecture.WalletNestedOriginal
