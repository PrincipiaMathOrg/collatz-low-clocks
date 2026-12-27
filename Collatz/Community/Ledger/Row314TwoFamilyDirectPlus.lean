import Collatz.Community.Ledger.Row314TwoFamilyLower
import Collatz.Community.Ledger.Row314TwoFamilyDirect
import Collatz.Community.Ledger.Row314TwoFamilyDirectMore
namespace CollatzConjecture.Row314TwoFamilyDirectPlus
open Row314TwoFamilyLower (Menu pay)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
def Cells (A X : ℕ → Prop) (G : ℕ → ℕ) (v : ℕ) : Prop :=
  Row314TwoFamilyDirect.Cells A X G v ∨ Row314TwoFamilyDirectMore.Cells A X G v
theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (menu : Menu A X G L W)
    (cheap : ∀ b, Row314DirectSupport.Donors b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith W P (2098+2304*v)) :
    Q P (2098+2304*v) :=
  hit.elim (fun h => Row314TwoFamilyDirect.covered inv menu cheap h live below)
    (fun h => Row314TwoFamilyDirectMore.covered inv menu cheap h live below)
#print axioms covered
end CollatzConjecture.Row314TwoFamilyDirectPlus
