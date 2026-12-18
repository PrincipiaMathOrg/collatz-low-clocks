import Collatz.Community.Ledger.WalletAllParentFamilies
import Collatz.Community.Ledger.WalletDenseTritOriginal
namespace CollatzConjecture.WalletAllParentOriginal
open Row314CommonRank (Paid parent)
open OriginalMarkedOwner (tariff)
open WalletDenseTritUpper (C)
open WalletAllParentProfiles (Won)
open PairedWalk (Sparse)
theorem price {g h:ℕ} (win:Won g (parent h)) : Paid tariff h :=
  WalletParentWindow.price tariff WalletDenseTritOriginal.fee WalletRowOriginalPrice.physical win
theorem every (h s g:ℕ) (pos:0<s) : ∃ b d, 0<d ∧
    Sparse (fun t=>¬Paid tariff (h+s*(b+d*t))) :=
  WalletParentWindow.every tariff WalletDenseTritOriginal.fee WalletRowOriginalPrice.physical h s g pos
theorem bounded_gaps {ι:Type*} (F:Finset ι) (h s g:ι→ℕ) (pos:∀ i∈F,0<s i)
    (A step:ℕ) (positive:0<step) :
    ∃ K,∀ a,∃ t<K,∀ i∈F,WalletParentFamilies.Bought tariff (g i) (h i+s i*(A+step*(a+t))) :=
  WalletParentFamilies.bounded_gaps tariff WalletDenseTritOriginal.fee WalletRowOriginalPrice.physical F h s g pos A step positive
local notation "T" => shortcutStep

theorem fixed_book {ι:Type*} (F:Finset ι) (h s g:ι→ℕ) (pos:∀ i∈F,0<s i) :
    ∃ b d K,0<d ∧ ∀ i∈F,∃ z,∀ t,
    let x:=h i+s i*(b+d*t)
    ∃ n,2^(g i)*tariff (C n)<tariff (parent x) ∧ T^[K] (parent x)=T^[K+z] (C n) ∧
        T^[K] (9*parent x-1)=T^[K+z] (9*C n-1) ∧ Paid tariff x :=
  WalletFixedProfiles.fixed_book tariff WalletDenseTritOriginal.fee WalletRowOriginalPrice.physical F h s g pos
#print axioms fixed_book
#print axioms bounded_gaps
end CollatzConjecture.WalletAllParentOriginal
