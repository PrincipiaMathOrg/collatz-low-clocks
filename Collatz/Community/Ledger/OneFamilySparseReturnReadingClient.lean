import Collatz.Community.Ledger.OneFamilySparseReturnReading

namespace CollatzConjecture.OneFamilySparseReturnReadingClient
open OneFamilySparseReturnReading
open HeightOneSparseJacobiOriginal (Accepts)

def address : ℕ := 77457944895539120253544128114059602466346192753823883743115692858292169165053232413032179469754344814232876189123752573696716868111872531
def letters : List (ℕ × ℕ) :=
  [(546975,623744), (465311,530621), (386537,440792), (381567,435122), (378095,431162), (369279,421109), (342569,390653), (326313,372113), (252425,287864), (55535,63332), (50847,57986), (43247,49319), (28041,31985), (3753,4283)]

theorem checked : cert letters (1459+4096*address) (4096*3^287) = true := by decide +kernel

theorem selected_fourteen {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hit : Accepts B (154+432*address) (2^4*3^290))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    TriplingOneFamilySparseRequests.Q P B :=
  original_of_reading inv letters (e:=287) checked hit below

theorem remaining :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ Covered B) :=
  residual_iff

#print axioms checked
#print axioms selected_fourteen
#print axioms remaining
end CollatzConjecture.OneFamilySparseReturnReadingClient
