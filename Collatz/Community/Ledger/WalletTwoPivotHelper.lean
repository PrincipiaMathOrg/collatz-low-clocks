import Collatz.Community.Ledger.WalletZeroPivot
import Collatz.Community.Ledger.RayPackedTarget
namespace CollatzConjecture.WalletTwoPivotHelper
open NativeUpperPathAPI (Form)
open WalletTernaryBasin (Zero)
open WalletZeroPivot (val)
def f : Form :=⟨3668330025307954,2868888232525824,0⟩

theorem ready : RayPackedStock.Ready f.a f.s :=by
  apply RayPackedStock.interior .b41472_37042Path 0 (by decide +kernel)
  · decide +kernel
  · decide +kernel

private theorem read (d p : ℤ) (pos : 0<d) (odd : d%2=1)
    (lo : WalletZeroPivot.scan d 60 (val d (-p) f)=some false)
    (up : WalletZeroPivot.scan d 60 (9*val d (-p) f-d)=some true) :
    ¬Zero d (val d (-p) f) ∧ Zero d (9*val d (-p) f-d) :=
  ⟨fun h=>Bool.noConfusion ((WalletZeroPivot.sound pos odd lo).mp h),
   (WalletZeroPivot.sound pos odd up).mpr rfl⟩

theorem lower : ¬Zero 31381059609 (val 31381059609 (-40125677255) f) ∧
    Zero 31381059609 (9*val 31381059609 (-40125677255) f-31381059609) :=
  read _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem upper : ¬Zero 94143178827 (val 94143178827 (-120377031761) f) ∧
    Zero 94143178827 (9*val 94143178827 (-120377031761) f-94143178827) :=
  read _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms ready
#print axioms lower
#print axioms upper
end CollatzConjecture.WalletTwoPivotHelper
