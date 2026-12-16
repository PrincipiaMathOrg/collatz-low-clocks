import Collatz.Community.Ledger.NativeSecondShield
import Collatz.Community.Ledger.NativeSecondTerminal
import Collatz.Community.Ledger.HeavyLockOriginalPrice
namespace CollatzConjecture.NativeSecondPrice
open NativeSecondShield (buyer)
open HeavyLockOriginalPrice (Mark cost)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

theorem address (z : ℕ) : buyer z%143327232=126786898 :=by
  rw [NativeSecondShield.physical]
  omega

theorem unmarked {s : ℕ} {rate : ℕ→ℕ} {F keep extra : ℕ→Prop} (z : ℕ) :
    ¬Row314CostedPointed.Discounted s rate F keep extra (buyer z) :=by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact NativeSecondTerminal.avoids used (address z)

theorem price (extra : ℕ→Prop) (z : ℕ) :
    cost extra (buyer z)=Row314CostedPointed.K*(2^30*buyer z) :=by
  classical
  have clear : ¬Mark extra (buyer z) := unmarked z
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x=>Row314CostedPointed.K*x)
      (shield_stock (NativeSecondShield.shape z).2.2.1 (NativeSecondShield.shield z)))
#print axioms unmarked
#print axioms price
end CollatzConjecture.NativeSecondPrice
