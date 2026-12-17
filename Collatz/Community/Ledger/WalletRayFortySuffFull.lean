import Collatz.Community.Ledger.WalletRayFortyMove
import Collatz.Community.Ledger.WalletRayFortyBuy
namespace CollatzConjecture.WalletRayFortyUnique
open WalletRayFortyTwoForms (q B n)
open WalletWholePairDepth (Both)
open WalletCashSlope (tube)
open WalletRayFortyZero (Hit)
open WalletSixArmThreshold (price_upper last)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 8500
set_option maxRecDepth 6500
private theorem tight {g d seed m H : ℕ} (le : g ≤ d) (paid : 2^g∣9*n seed+20)
    (use : ∀ R,2^g∣9*n R+20 → Both (q R) H) : ∃ K H,∀ x,K ≤ x → Both (q (seed+2^d*m*x)) H:=by
  obtain ⟨u,eq⟩:=paid
  have scaled : 2^d=2^g*2^(d-g):=by rw [←pow_add,show g+(d-g)=d by omega]
  refine ⟨0,H,?_⟩;intro x _;exact use _ (move (g:=g) (d:=d) (k:=2^(d-g)) (seed:=seed) (m:=m) (x:=x) (u:=u) eq scaled rfl)
theorem poscert {d seed m : ℕ} (lo : 2125 ≤ d) (paid : Hit seed) : (∃ K H,∀ x,K ≤ x → Both (q (seed+2^d*m*x)) H):=
  tight (g:=2125) (d:=d) (seed:=seed) (m:=m) (H:=2155) lo paid (fun R h=>buy (R:=R) h)
end CollatzConjecture.WalletRayFortyUnique
