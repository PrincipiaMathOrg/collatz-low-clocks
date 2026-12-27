import Collatz.Community.Ledger.WalletPumpPortfolioEscape
import Collatz.Community.Ledger.WalletChartFullOriginal
namespace CollatzConjecture.WalletPumpPortfolioOriginal
open WalletPortPumpSeries (Sheet checked line fits)
open WalletPortPumpMask (chosen)
open WalletPortPumpEscape (stride)
open WalletCriticalBookTransfer (Licensed)
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx)
open WalletPumpedFresh (row Visible)
open WalletLadderWords (C)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)

theorem pay {z f e R n g} (registered:f∈WalletPortPumpBook.book z) (hit:line f e R n)
    (fit:fits z f e g) (big:7≤g) (lic:Licensed z R) :
    2^g*old (C n.toNat)<old (axis z R) ∧ PaidCrossed old (idx z R) :=by
  have ok:=WalletPortPumpBook.member registered
  have valid:WalletPortPumpWords.valid z f.seed=true:=by
    simp only [checked,Bool.and_eq_true] at ok
    exact ok.1
  exact WalletChartFullOriginal.full
    (WalletPortPumpWords.physical valid (WalletPortPumpSeries.license ok hit))
    (WalletPortPumpPrice.funding valid (WalletPortPumpSeries.price ok fit)) lic
    (fun _ bad=>((Nat.not_lt.mpr big) (WalletChartFaultTables.digits bad).1).elim)

theorem original (b:Bool) (g h a:ℕ):
    ∃v:ℕ,∀t:ℕ,let R:=256*(a+2^h*(v+stride b g*t))
      (∃u:ℕ,2^g*old (C u)<old (axis (row b) R)) ∧ PaidCrossed old (idx (row b) R) ∧
      ¬Row314ResidualBuyerRank.Source (idx (row b) R) ∧ ¬Visible (axis (row b) R) ∧
      ¬WalletPumpedPhysical.location (row b) R ∧ (∀m,¬WalletNestedSeed.Ball (row b) m R) ∧
      (∀c∈WalletNestedAtlasTable.table (row b),R%c.m≠c.r) ∧
      (∀c∈WalletPortAtlasTable.table (row b),R%c.m≠c.r):=by
  obtain ⟨v,all⟩:=WalletPortPumpEscape.purchase b g h a
  refine ⟨v,fun t=>?_⟩
  obtain ⟨⟨u,raw,l,h'⟩,strict⟩:=all t
  have neq:row b≠.k24:=by cases b <;> decide
  obtain ⟨cheap,bought⟩:=WalletChartOriginalEvery.original raw (fun k=>(neq k).elim) l h'
  exact ⟨⟨u,cheap⟩,bought,fun src=>src.crossed bought,strict⟩

#print axioms pay
#print axioms original
end CollatzConjecture.WalletPumpPortfolioOriginal
