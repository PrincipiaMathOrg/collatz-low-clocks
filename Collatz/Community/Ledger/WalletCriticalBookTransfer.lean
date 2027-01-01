import Collatz.Community.Ledger.WalletCriticalBookPrices
import Collatz.Community.Ledger.WalletCriticalOriginalTickets
import Collatz.Community.Ledger.K24GateRayChartPrice
namespace CollatzConjecture.WalletCriticalBookTransfer
open WalletCriticalSampleCheck
open WalletCriticalBookPrices (book idx)
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent Paid Below)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
def kidx (v:ℕ):ℕ:=25+27*(2048+4096*v)
theorem kshape (v:ℕ):axis .k24 v=K24GateRayChartPrice.B (kidx v):=by
  unfold axis A S K24GateRayChartPrice.B kidx
  ring
def Licensed (z:Row) (v:ℕ):Prop:=z=.k24→Shield (axis z v)
theorem price {z v} (lic:Licensed z v):old (axis z v)=K*(2^30*axis z v):=by
  cases z with
  | r29=>exact WalletCriticalOriginalTickets.rates false v
  | r40=>exact WalletCriticalOriginalTickets.rates true v
  | k24=>
    have sh:=lic rfl
    rw [kshape] at sh ⊢
    exact K24GateRayChartPrice.shield_price Extra _ sh
theorem paid {z e} (mem:e∈book z) (u:ℕ) (lic:Licensed z (e.r+2^e.d*u)):
    Paid old (idx z (e.r+2^e.d*u)) :=
  WalletCappedBlocks.buy (WalletCriticalBookPrices.ticket mem u (price lic).ge)
theorem full {P:ℕ→Prop} (inv:∀ n,P n↔P (shortcutStep n)) {z e} (mem:e∈book z)
    (u:ℕ) (lic:Licensed z (e.r+2^e.d*u)):
    Below old P (axis z (e.r+2^e.d*u))→ThreeLowPairRank.Q P (axis z (e.r+2^e.d*u)):=by
  rw [WalletCriticalBookPrices.index_eq]
  exact Row314CommonRank.pay inv (paid mem u lic)
theorem no_source {z e} (mem:e∈book z) (u:ℕ):¬Row314ResidualBuyerRank.Source (idx z (e.r+2^e.d*u)):=by
  classical
  by_cases lic:Licensed z (e.r+2^e.d*u)
  · exact WalletCurrentGateBlocks.no_source (WalletCriticalBookPrices.ticket mem u (price lic).ge)
  · unfold Licensed at lic
    push_neg at lic
    obtain ⟨r,sh⟩:=lic
    subst z
    rw [kshape] at sh
    exact K24GateRayChartPrice.not_source ((WalletCriticalBookPrices.index_eq _ _).symm.trans (kshape _)) sh
#print axioms full
#print axioms no_source
end CollatzConjecture.WalletCriticalBookTransfer
