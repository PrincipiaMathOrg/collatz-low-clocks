import Collatz.Community.Ledger.OneFamilySparseFiveShellsReadout
import Collatz.Community.Ledger.OneFamilySparseFourShellsClient
import Collatz.Community.Ledger.OneFamilySparse15280ShellBuyer

namespace CollatzConjecture.OneFamilySparseFiveShellsResidual

open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
theorem funded : StepOn Hits := by
  intro P inv c _positive _source hit below
  rcases hit with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩
  · subst c
    exact OneFamilySparseFourShellsClient.original8554 inv j below
  · subst c
    exact OneFamilySparseFourShellsClient.original8785 inv j below
  · subst c
    exact OneFamilySparseFourShellsClient.original9466 inv j below
  · subst c
    exact OneFamilySparseFourShellsClient.original9469 inv j below
  · subst c
    exact OneFamilySparse15280.shell_original inv j below

/-- Other restrictions on the current residual may be retained. -/
theorem outside_iff (R : ℕ → Prop) : StepOn R ↔ StepOn (fun c => R c ∧ ¬ Hits c) := by
  constructor
  · intro all P inv c positive source guard below
    exact all P inv c positive source guard.1 below
  · intro outside P inv c positive source guard below
    by_cases hit : Hits c
    · exact funded P inv c positive source hit below
    · exact outside P inv c positive source ⟨guard, hit⟩ below

theorem residual : StepOn Residual4 ↔ StepOn (fun c => Residual4 c ∧ ¬ Hits c) :=
  outside_iff Residual4

theorem residual_coefficients : StepOn Residual4 ↔ StepOn (fun c => Residual4 c ∧ ¬ Accepted c) := by
  simpa only [accepted_iff] using residual

#print axioms residual_coefficients
#print axioms funded
#print axioms residual
end CollatzConjecture.OneFamilySparseFiveShellsResidual
