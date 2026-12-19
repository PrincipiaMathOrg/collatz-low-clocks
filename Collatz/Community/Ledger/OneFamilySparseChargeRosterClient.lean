import Collatz.Community.Ledger.OneFamilySparseChargeRoster00
import Collatz.Community.Ledger.OneFamilySparseChargeRoster01
import Collatz.Community.Ledger.OneFamilySparseChargeRoster02
import Collatz.Community.Ledger.OneFamilySparseChargeRoster03
import Collatz.Community.Ledger.OneFamilySparseChargeRoster04
import Collatz.Community.Ledger.OneFamilySparseChargeRoster05
import Collatz.Community.Ledger.OneFamilySparseChargeRoster06
import Collatz.Community.Ledger.OneFamilySparseChargeRoster07
import Collatz.Community.Ledger.OneFamilySparseChargeRoster08
import Collatz.Community.Ledger.OneFamilySparseChargeRoster09
import Collatz.Community.Ledger.OneFamilySparseChargeRoster10
import Collatz.Community.Ledger.OneFamilySparseChargeRoster11
import Collatz.Community.Ledger.OneFamilySparseChargeRoster12
import Collatz.Community.Ledger.OneFamilySparseChargeRoster13
import Collatz.Community.Ledger.OneFamilySparseChargeRoster14
import Collatz.Community.Ledger.OneFamilySparseChargeRoster15
import Collatz.Community.Ledger.OneFamilySparseChargeRoster16
import Collatz.Community.Ledger.OneFamilySparseChargeRoster17
import Collatz.Community.Ledger.OneFamilySparseChargeRoster18
import Collatz.Community.Ledger.OneFamilySparseChargeRoster19
import Collatz.Community.Ledger.OneFamilySparseChargeRoster20
import Collatz.Community.Ledger.OneFamilySparseChargeRoster21
import Collatz.Community.Ledger.OneFamilySparseChargeRoster22

namespace CollatzConjecture.OneFamilySparseChargeRoster
open OneFamilySparseChargePacket
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

def entries : List Charge :=
  Block00.entries ++
  Block01.entries ++
  Block02.entries ++
  Block03.entries ++
  Block04.entries ++
  Block05.entries ++
  Block06.entries ++
  Block07.entries ++
  Block08.entries ++
  Block09.entries ++
  Block10.entries ++
  Block11.entries ++
  Block12.entries ++
  Block13.entries ++
  Block14.entries ++
  Block15.entries ++
  Block16.entries ++
  Block17.entries ++
  Block18.entries ++
  Block19.entries ++
  Block20.entries ++
  Block21.entries ++
  Block22.entries

theorem listed_count : entries.length = 11767 := by
  simp only [entries, List.length_append, Block00.count, Block01.count, Block02.count, Block03.count, Block04.count, Block05.count, Block06.count, Block07.count, Block08.count, Block09.count, Block10.count, Block11.count, Block12.count, Block13.count, Block14.count, Block15.count, Block16.count, Block17.count, Block18.count, Block19.count, Block20.count, Block21.count, Block22.count]

theorem valid_of_mem (c : Charge) (hc : c ∈ entries) : Valid c := by
  have allValid : entries.all (fun r => decide (Valid r)) = true := by
    simp only [entries, List.all_append, Block00.checked, Block01.checked, Block02.checked, Block03.checked, Block04.checked, Block05.checked, Block06.checked, Block07.checked, Block08.checked, Block09.checked, Block10.checked, Block11.checked, Block12.checked, Block13.checked, Block14.checked, Block15.checked, Block16.checked, Block17.checked, Block18.checked, Block19.checked, Block20.checked, Block21.checked, Block22.checked, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp allValid c hc)

theorem wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : Charge} (hc : c ∈ entries) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer c j)) :
    (P (buyer c j) ↔ P 1) ∧ (P (9 * buyer c j - 1) ↔ P 1) :=
  paid inv (valid_of_mem c hc) j below

theorem original_step_iff : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ ∀ c ∈ entries, ∀ j, b ≠ buyer c j) := by
  constructor
  · intro allRows P inv b pos guard req below
    exact allRows P inv b pos guard req.1 below
  · intro remaining P inv b pos guard req below
    by_cases hit : ∃ c ∈ entries, ∃ j, b = buyer c j
    · obtain ⟨c, hc, j, rfl⟩ := hit
      obtain ⟨lo, hi⟩ := wallet inv hc j below
      exact lo.trans hi.symm
    · apply remaining P inv b pos guard ⟨req, ?_⟩ below
      exact fun c hc j heq => hit ⟨c, hc, j, heq⟩

end CollatzConjecture.OneFamilySparseChargeRoster

#print axioms CollatzConjecture.OneFamilySparseChargeRoster.listed_count
#print axioms CollatzConjecture.OneFamilySparseChargeRoster.valid_of_mem
#print axioms CollatzConjecture.OneFamilySparseChargeRoster.original_step_iff
