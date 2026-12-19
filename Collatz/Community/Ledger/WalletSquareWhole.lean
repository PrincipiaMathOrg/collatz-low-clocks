import Collatz.Community.Ledger.WalletClosedSquares
namespace CollatzConjecture.WalletSquareWhole
open WalletFiniteSquare (screen initial localCurve)
set_option maxRecDepth 8500
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 60000000
def wins (r : ℕ) := decide (r=35) || decide (r=89)
private theorem table : ∀ r : Fin 1024, screen (initial 82 9 6 10 r)
    (initial 737 81 6 10 r) 15 (wins r)=true :=by decide +kernel
theorem exact (t i j : ℕ) (lo : i≤16) (hi : j≤16) :
    shortcutStep^[i] (82+576*t)=shortcutStep^[j] (9*(82+576*t)-1) ↔
      i=16 ∧ j=16 ∧ (t%1024=35 ∨ t%1024=89) :=by
  have real:=WalletClosedSquares.on_row (c:=6) (d:=10) (h:=15)
    (by decide) wins table t i j lo hi
  change shortcutStep^[i] (82+576*t)=shortcutStep^[j] (737+5184*t) ↔ _ at real
  rw [show 9*(82+576*t)-1=737+5184*t by omega]
  simpa [wins] using real
#print axioms exact
end CollatzConjecture.WalletSquareWhole
