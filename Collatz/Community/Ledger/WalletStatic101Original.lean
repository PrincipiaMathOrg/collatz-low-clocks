import Collatz.Community.Ledger.WalletStatic101Density
import Collatz.Community.Ledger.WalletH1AdditiveTariff
import Collatz.Community.Ledger.Row314BatchCrossedShield
namespace CollatzConjecture.WalletStatic101Original
open WalletStatic101 (C)
open WalletWholeCalledExit (O Y)
open OriginalMarkedOwner (tariff)
open WalletStatic101Density (small large)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

theorem price (U:ℕ) : tariff (C U)=2^30*C U :=by
  obtain ⟨s,eq⟩:=WalletStatic101.on_ray U
  apply shield_stock (by rw [eq];omega)
  rw [eq]
  exact Row314CarrySixShield.direct (.ray1 s)

theorem bounded {v U V t u d:ℕ}
    (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V)
    (value:3^(138+t)*V=1+2*u) (hit:u%2^d ∈ PairedWalk.words small large d) :
    WalletBoundedPaid.Bounded tariff (O v/288) ((465+t)+(1+d)) :=
  WalletStatic101Density.from_word tariff (price U).le
    (WalletRowOriginalPrice.physical _) head shell value hit

theorem paid {v U V t u d:ℕ}
    (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V)
    (value:3^(138+t)*V=1+2*u) (hit:u%2^d ∈ PairedWalk.words small large d) :
    Row314CommonRank.Paid tariff (O v/288) :=
  (WalletBoundedPaid.exhaust _ _).mpr ⟨_,bounded head shell value hit⟩
#print axioms price
#print axioms bounded
#print axioms paid
end CollatzConjecture.WalletStatic101Original
