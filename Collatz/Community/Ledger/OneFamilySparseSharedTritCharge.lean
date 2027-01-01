import Collatz.Community.Ledger.OneFamilySparseSharedTritIntervals
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparseSharedTritCharge
open OneFamilySparseSharedTritIntervals (Chart base step buyer valid)
open HeightOneJacobiChargeSeries (atCharge observed)
open OneFamilyChainEndToEnd (V)

def reading (c : Chart) (b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge (base c))) (2^3*3^(c.depth+2))

theorem reading_iff (c : Chart) (b : ℕ) : reading c b ↔ ∃ j, b=buyer c j := by
  rw [reading,HeightOneJacobiChargeSeries.observed_iff,
    HeightOneBuyerCoefficient.selected_iff]
  have price : 2^3*3^(c.depth+2)=step c := by unfold step; rw [pow_add]; ring
  rw [price]
  rfl

theorem original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    {b : ℕ} (c : Chart) (ok : valid c=true) (hit : reading c b)
    (below : TriplingAgreementBelowWith V P b) : TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨j,rfl⟩ := (reading_iff c b).mp hit
  exact OneFamilySparseSharedTritIntervals.original c ok inv j below

def accepted (b : ℕ) : Prop := ∃ c : Chart, valid c=true ∧ reading c b

theorem residual : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
  OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬accepted b) := by
  constructor
  · intro done P inv b pos live res below
    exact done P inv b pos live res.1 below
  · intro openPort P inv b pos live res below
    by_cases h : accepted b
    · obtain ⟨c,ok,hit⟩ := h
      exact original inv c ok hit below
    · exact openPort P inv b pos live ⟨res,h⟩ below

#print axioms original
#print axioms residual
end CollatzConjecture.OneFamilySparseSharedTritCharge
