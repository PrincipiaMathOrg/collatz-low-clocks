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
theorem negcert {d seed m : ℕ} (odd : Odd m) (hi : d ≤ 2126) (test : ∃ K H,∀ x,K ≤ x → Both (q (seed+2^d*m*x)) H) : Hit seed:=by
  obtain ⟨K,H,run⟩:=test
  have shape (x : ℕ) : q (seed+2^d*m*x)=tube (q seed) (24+d) (2187*m) x:=by dsimp only [q,tube];rw [pow_add];ring
  have translated : ∃ K H,∀ x,K ≤ x → Both (tube (q seed) (24+d) (2187*m) x) H:=
    ⟨K,H,fun x h=>shape x ▸ run x h⟩
  obtain ⟨⟨i,li,l⟩,⟨j,lj,r⟩⟩:=(WalletClassCharacterization.pair_iff (q seed) (24+d) (2187*m) ((by decide : Odd (2187:ℕ)).mul odd)).mp translated
  exact WalletRayFortyLimits.necessary (R:=seed) (i:=i) (j:=j) (by omega) (by omega) l r
end CollatzConjecture.WalletRayFortyUnique
