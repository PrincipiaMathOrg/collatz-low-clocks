import Collatz.Community.Ledger.WalletChartCleanClasses
import Collatz.Community.Ledger.WalletChartFullOriginal
namespace CollatzConjecture.WalletChartCleanOriginal
open WalletChartProbe (root region depth)
open WalletChartNaturalPrice (Match W)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (axis)
open WalletCriticalBookPrices (idx)
open WalletCriticalBookTransfer (Licensed)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
open WalletLadderWords (C)

theorem pay {a l b t j h k n g}
    (p:Match (region a) b (root l+2^(depth a l)*t) j h k n)
    (fit:Funded (region a) b j h k g)
    (lic:Licensed (region a) (root l+2^(depth a l)*t)):
    2^g*old (C n.toNat)<old (axis (region a) (root l+2^(depth a l)*t)) ∧
    PaidCrossed old (idx (region a) (root l+2^(depth a l)*t)):=by
  have cash:=WalletChartCleanClasses.cash p fit
  apply WalletChartFullOriginal.full p fit lic
  intro d mh eq
  omega

#print axioms pay
end CollatzConjecture.WalletChartCleanOriginal
