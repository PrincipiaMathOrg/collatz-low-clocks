import Collatz.Community.Ledger.WalletRoundedFrontier
import Collatz.Community.Ledger.WalletPoleTerminalPrices
import Collatz.Community.Ledger.WalletFivePolePurchases
namespace CollatzConjecture.WalletRoundedNative
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open WalletRoundedBlock (Align donor)
open WalletRoundedBoundary (buyer)
abbrev C := 217548082
abbrev M := 4831838208
theorem unit_price (t : ℕ) : old (C+M*t)=K*(C+M*t) := by
  apply WalletFivePolePurchases.native _ (WalletPoleTerminalPrices.unit_00 t)
  change (217548082+4831838208*t)%2304=2098;omega

theorem pays {g N x i key h u : ℕ} (gp : 0<g) (idx : i≤N)
    (atB : Row314CommonRank.parent key=buyer C M g N x)
    (owner : old (buyer C M g N x)=K*buyer C M g N x)
    (align : Align u h (buyer C M g N x) (donor C M g x i)) : Row314CommonRank.Paid old key :=
  WalletRoundedPaid.covered (Nat.succ_pos _) (by decide) (by decide) (by decide)
    (Nat.mul_pos gp (by decide)) idx unit_price owner atB align
#print axioms unit_price
#print axioms pays
end CollatzConjecture.WalletRoundedNative
