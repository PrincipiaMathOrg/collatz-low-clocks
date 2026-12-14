import Collatz.Community.Ledger.Row314RepriceLower
import Collatz.Community.Ledger.Row314CarryDirect
import Collatz.Community.Ledger.Row314CarryDirectMore
namespace CollatzConjecture.Row314CarryDirectPlus
open Row314RepriceLower (Menu pay)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
def Cells (A X : ℕ → Prop) (G : ℕ → ℕ) (v : ℕ) : Prop :=
  Row314CarryDirect.Cells A X G v ∨ Row314CarryDirectMore.Cells A X G v
theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (menu : Menu A X G L W)
    (cheap : ∀ b, Row314DirectSupport.Donors b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith W P (2098+2304*v)) :
    Q P (2098+2304*v) :=
  hit.elim (fun h => Row314CarryDirect.covered inv menu cheap h live below)
    (fun h => Row314CarryDirectMore.covered inv menu cheap h live below)
#print axioms covered
end CollatzConjecture.Row314CarryDirectPlus
