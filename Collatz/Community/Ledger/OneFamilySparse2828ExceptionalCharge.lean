import Collatz.Community.Ledger.OneFamilySparse2828ExceptionalPorts
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparse2828ExceptionalCharge
open OneFamilySparse2828ExceptionalPorts (Chart base step buyer catalogue)
open OneFamilyChainEndToEnd (V)
open HeightOneJacobiChargeSeries (atCharge observed)

/-- Only the original physical buyer indexes the coefficient. -/
def reading (c : Chart) (b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge (base c)))
    (2^22 * 3^(c.depth + (if c.leftSector then 14 else 12)))

theorem reading_iff (c : Chart) (b : ℕ) :
    reading c b ↔ ∃ j, b=buyer c j := by
  rw [reading,HeightOneJacobiChargeSeries.observed_iff,
    HeightOneBuyerCoefficient.selected_iff]
  have modulus : 2^22 * 3^(c.depth + (if c.leftSector then 14 else 12))=step c := by
    unfold step OneFamilySparse2828ExceptionalPorts.periodU
    cases sector : c.leftSector <;> simp [sector,pow_add] <;> ring
  rw [modulus]
  rfl

def accepted (b : ℕ) : Prop := ∃ c ∈ catalogue, reading c b

theorem funded {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (seen : accepted b) (below : TriplingAgreementBelowWith V P b) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨c,listed,hit⟩ := seen
  obtain ⟨j,rfl⟩ := (reading_iff c _).mp hit
  exact OneFamilySparse2828ExceptionalPorts.original c
    (List.all_eq_true.mp OneFamilySparse2828ExceptionalPorts.catalogue_valid c listed) inv j below

theorem residual : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬accepted b) := by
  constructor
  · intro done P inv b pos live h below
    exact done P inv b pos live h.1 below
  · intro rest P inv b pos live h below
    by_cases paid : accepted b
    · exact funded inv paid below
    · exact rest P inv b pos live ⟨h,paid⟩ below

#print axioms reading_iff
#print axioms funded
#print axioms residual
end CollatzConjecture.OneFamilySparse2828ExceptionalCharge
