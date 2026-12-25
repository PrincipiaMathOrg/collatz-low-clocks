import Collatz.Community.Ledger.HeightOneE4PortfolioCount
import Collatz.Community.Ledger.OneFamilySparseCofinal243Client

namespace CollatzConjecture.OneFamilySparseCofinal243Count
open OneFamilySparseCofinal243Ports OneFamilySparseCofinal243 OneFamilySparseCofinal243Client
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private physical_iff licenses from Collatz.Community.Ledger.OneFamilySparseCofinal243Client

def degree (v : ℕ) (x : Chart) : ℕ := 10 + 144*v + x.shift
def cutoff (x : Chart) : ℕ := 2+x.depth

/-- All entries are still priced at exactly the degree's original unshifted buyer.
The portfolio may repeat or nest valid funded entries. -/
theorem selected (xs : List Chart) (validity : ∀ x∈xs, valid x=true) (v : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*v))
    (readout : 0 < padicValRat 3 (HeightOneE4PortfolioCount.product (degree v) cutoff xs)) :
    Q P (10+144*v) := by
  apply HeightOneE4PortfolioCount.funded _ _ _ (fun x _ => by dsimp [degree];omega) _ readout
  intro x hx hit
  have ok := validity x hx
  have co := (physical_iff ok v).mp (show HeightOneE4TensorSelector.Active (readCell v x) from hit)
  change v%3^x.depth=x.residue at co
  have decomp : v=x.residue+3^x.depth*(v/3^x.depth) := by
    simpa [co] using (Nat.mod_add_div v (3^x.depth)).symm
  have purchase := OneFamilySparseCofinal243Ports.original ok (v/3^x.depth) inv
  have source : TriplingAgreementBelowWith V P (10+144*(x.residue+3^x.depth*(v/3^x.depth))) := by
    simpa only [←decomp] using below
  simpa only [←decomp] using purchase source

theorem original (v : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*v))
    (readout : 0 < padicValRat 3 (HeightOneE4PortfolioCount.product (degree v) cutoff portfolio)) :
    Q P (10+144*v) := selected portfolio licenses v inv below readout

#print axioms original
end CollatzConjecture.OneFamilySparseCofinal243Count
