import Collatz.Community.Ledger.WalletClosedSquares
namespace CollatzConjecture.WalletSquareFull
open WalletFiniteSquare (screen initial localCurve)
set_option maxRecDepth 8500
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 60000000
def wins (r : ℕ) := decide (r=59)
private theorem table : ∀ r : Fin 64, screen (initial 4130631442 9 30 6 r)
    (initial 37175682977 81 30 6 r) 35 (wins r)=true :=by decide +kernel
theorem exact (t i j : ℕ) (lo : i≤36) (hi : j≤36) :
    shortcutStep^[i] (4130631442+9663676416*t)=shortcutStep^[j] (9*(4130631442+9663676416*t)-1) ↔
      i=36 ∧ j=36 ∧ (t%64=59) :=by
  have real:=WalletClosedSquares.on_row (c:=30) (d:=6) (h:=35)
    (by decide) wins table t i j lo hi
  change shortcutStep^[i] (4130631442+9663676416*t)=shortcutStep^[j] (37175682977+86973087744*t) ↔ _ at real
  rw [show 9*(4130631442+9663676416*t)-1=37175682977+86973087744*t by omega]
  simpa [wins] using real
#print axioms exact
end CollatzConjecture.WalletSquareFull
