import Collatz.Community.Ledger.WalletSecondRelease
namespace CollatzConjecture.WalletSecondStockCycles
open WalletSecondRelease (J E K)
open WalletMatchedReturn (periodic)
open WalletMatchedCycles (follow)
open WalletMatchedStock (C V tile112)
open WalletWholeCalledExit (Y)
open WalletScaledSignedLift (physical)
local notation "T" => shortcutStep
set_option maxRecDepth 15000
set_option maxHeartbeats 300000
theorem first (t : ℕ) :
    follow 984770902183611232881 (251+3*t) (-1443676290381317860489972431)=
      (-9847709021836112328810,153+2*t) :=
  periodic (by decide +kernel : follow 984770902183611232881 251 (-1443676290381317860489972431)=(-9847709021836112328810,153))
    (by decide +kernel : follow 984770902183611232881 3 (-9847709021836112328810)=(-9847709021836112328810,2)) t

theorem second (s : ℕ) :
    follow 1162261467 (K s) (-11622614665)=(1162261467,19+s) :=by
  simpa [K] using periodic (by decide +kernel : follow 1162261467 42 (-11622614665)=(1162261467,19))
    (by decide +kernel : follow 1162261467 2 1162261467=(1162261467,1)) s


#print axioms first
#print axioms second
end CollatzConjecture.WalletSecondStockCycles
