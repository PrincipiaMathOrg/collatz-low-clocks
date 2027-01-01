import Collatz.Community.Ledger.WalletRayFortyLimits
import Collatz.Community.Ledger.WalletRayFortyThreshold
namespace CollatzConjecture.WalletRayFortyUnique
open WalletRayFortyTwoForms (q B n)
open WalletWholePairDepth (Both)
open WalletCashSlope (tube)
open WalletRayFortyZero (Hit)
open WalletSixArmThreshold (price_upper last)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 8500
set_option maxRecDepth 6500
theorem buy {R : ℕ} (hit : Hit R) : Both (q R) 2155 :=by
  obtain ⟨v,vp,fee,l,h⟩:=WalletRayFortyZero.values hit
  intro a;refine ⟨2155,le_rfl,?_⟩
  have cheap:=(price_upper vp).trans_lt fee
  cases a
  · change actualRate*last (shortcutStep^[2155] (WalletWholeH1.b (q R)))<WalletWholeH1.b (q R)
    rw [WalletRayFortyTwoForms.original];exact (congrArg (fun z=>actualRate*last z<B R) l).mpr cheap
  · change actualRate*last (shortcutStep^[2155] (9*WalletWholeH1.b (q R)-1))<WalletWholeH1.b (q R)
    rw [WalletRayFortyTwoForms.original];exact (congrArg (fun z=>actualRate*last z<B R) h).mpr cheap
end CollatzConjecture.WalletRayFortyUnique
