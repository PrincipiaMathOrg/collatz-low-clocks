import Collatz.Community.Ledger.Row314StratDirect
import Collatz.Community.Ledger.Row314StratDirectMore
namespace CollatzConjecture.Row314StratDirectPlus
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
def Cells (A X : ℕ → Prop) (G : ℕ → ℕ) (v : ℕ) : Prop :=
  Row314StratDirect.Cells A X G v ∨ Row314StratDirectMore.Cells A X G v
theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight A X G L) P (2098+2304*v)) :
    Q P (2098+2304*v) :=
  hit.elim (fun h => Row314StratDirect.covered inv cheap h live below)
    (fun h => Row314StratDirectMore.covered inv cheap h live below)
#print axioms covered
end CollatzConjecture.Row314StratDirectPlus
