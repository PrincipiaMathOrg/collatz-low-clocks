import Collatz.Community.Ledger.WalletChartCleanChecks
import Collatz.Community.Ledger.WalletFarClockPhysical
namespace CollatzConjecture.WalletChartCleanClasses
open WalletChartProbe (root region clocks depth)
open WalletChartNaturalPrice (Match W)
open WalletChartAllMembers (Funded fault)
open WalletCriticalSampleCheck (axis)
open WalletLadderWords (C)

theorem cash {a l b t j h k n g}
    (p:Match (region a) b (root l+2^(depth a l)*t) j h k n)
    (fit:Funded (region a) b j h k g):2^g*C n.toNat<W*axis (region a) (root l+2^(depth a l)*t):=by
  have pos:=WalletChartNaturalPorts.genuine p.1
  lift n to ℕ using pos
  simp only [Int.toNat_natCast]
  by_cases short:j+g<7289166140
  · exact WalletFarClockPhysical.affordable p.1 fit.1 (Or.inr short)
  by_contra! no
  obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le no
  have mem:=fault p fit eq
  have gd: g<7:=(WalletChartFaultTables.digits mem).1
  have test:=WalletChartProbe.find (WalletChartCleanChecks.verified a l gd) mem b
  have time:clocks a l g≤20+j:=by
    have small:clocks a l g≤400:=by cases a <;> cases l <;> simp [clocks,depth,region,WalletPumpedContacts.clock] <;> omega
    omega
  exact WalletChartProbe.exclude test p fit time eq

#print axioms cash
end CollatzConjecture.WalletChartCleanClasses
