import Collatz.Community.Ledger.WalletClosedSquares
namespace CollatzConjecture.WalletSquareRay
open WalletFiniteSquare (screen initial localCurve)
set_option maxRecDepth 8500
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 60000000
def wins (r : ℕ) := decide (r=13)
private theorem table : ∀ r : Fin 64, screen (initial 27023769890578 19683 30 6 r)
    (initial 243213929015201 177147 30 6 r) 35 (wins r)=true :=by decide +kernel
theorem exact (t i j : ℕ) (lo : i≤36) (hi : j≤36) :
    shortcutStep^[i] (27023769890578+21134460321792*t)=shortcutStep^[j] (9*(27023769890578+21134460321792*t)-1) ↔
      i=36 ∧ j=36 ∧ (t%64=13) :=by
  have real:=WalletClosedSquares.on_row (c:=30) (d:=6) (h:=35)
    (by decide) wins table t i j lo hi
  change shortcutStep^[i] (27023769890578+21134460321792*t)=shortcutStep^[j] (243213929015201+190210142896128*t) ↔ _ at real
  rw [show 9*(27023769890578+21134460321792*t)-1=243213929015201+190210142896128*t by omega]
  simpa [wins] using real
#print axioms exact
end CollatzConjecture.WalletSquareRay
