import Collatz.Community.Ledger.Row314RaisedFiveLower
import Collatz.Community.Ledger.Row314RaisedFiveDirect
import Collatz.Community.Ledger.Row314RaisedFiveDirectMore
namespace CollatzConjecture.Row314RaisedFiveDirectPlus
open Row314RaisedFiveLower (Menu pay)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
def Cells (A X : ℕ → Prop) (G : ℕ → ℕ) (v : ℕ) : Prop :=
  Row314RaisedFiveDirect.Cells A X G v ∨ Row314RaisedFiveDirectMore.Cells A X G v
theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {V W : ℕ → ℕ} (menu : Menu A X G L V W)
    (cheap : ∀ b, Row314DirectSupport.Donors b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith W P (2098+2304*v)) :
    Q P (2098+2304*v) :=
  hit.elim (fun h => Row314RaisedFiveDirect.covered inv menu cheap h live below)
    (fun h => Row314RaisedFiveDirectMore.covered inv menu cheap h live below)
#print axioms covered
end CollatzConjecture.Row314RaisedFiveDirectPlus
