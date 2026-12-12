import Collatz.Community.Ledger.Row314LocalizedDirect
import Collatz.Community.Ledger.Row314LocalizedDirectMore
namespace CollatzConjecture.Row314LocalizedDirectPlus
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (weight)
def Cells (A X : ℕ → Prop) (G : ℕ → ℕ) (v : ℕ) : Prop :=
  Row314LocalizedDirect.Cells A X G v ∨ Row314LocalizedDirectMore.Cells A X G v
theorem covered {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314DirectSupport.Donors b → A b) {v : ℕ} (hit : Cells A X G v)
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (weight A X G L) P (2098+2304*v)) :
    Q P (2098+2304*v) :=
  hit.elim (fun h => Row314LocalizedDirect.covered inv cheap h live below)
    (fun h => Row314LocalizedDirectMore.covered inv cheap h live below)
#print axioms covered
end CollatzConjecture.Row314LocalizedDirectPlus
