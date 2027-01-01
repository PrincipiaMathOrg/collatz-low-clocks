import Collatz.Community.Ledger.UpperH16R12Buyer
import Collatz.Community.Ledger.UpperH16R12Forms1
import Collatz.Community.Ledger.UpperH16R12Forms2
import Collatz.Community.Ledger.UpperH16R12Forms3
import Collatz.Community.Ledger.UpperH16R12Forms4
import Collatz.Community.Ledger.UpperH16R12Forms5
import Collatz.Community.Ledger.UpperH16R12Forms6
import Collatz.Community.Ledger.UpperH16R12Forms7
import Collatz.Community.Ledger.UpperH16R12Forms8
import Collatz.Community.Ledger.UpperH16R12Forms9
namespace CollatzConjecture.UpperH16R12
open NativeUpperPathAPI (Form Tree value upper verify)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
def forms : List Form := forms1 ++ forms2 ++ forms3 ++ forms4 ++ forms5 ++ forms6 ++ forms7 ++ forms8 ++ forms9
def pool : Array Form := forms.toArray
theorem positive_grades : forms.all (fun f => decide (0 < f.a ∧ 2^f.e ∣ f.s ∧ ¬ 2^(f.e+1) ∣ f.s)) = true := by decide +kernel
theorem ready_all : ∀ f ∈ forms, NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  intro f hf
  simp only [forms, List.mem_append] at hf
  rcases hf with hf|hf
  · rcases hf with hf|hf
    · rcases hf with hf|hf
      · rcases hf with hf|hf
        · rcases hf with hf|hf
          · rcases hf with hf|hf
            · rcases hf with hf|hf
              · rcases hf with hf|hf
                · exact ready_1 f hf
                · exact ready_2 f hf
              · exact ready_3 f hf
            · exact ready_4 f hf
          · exact ready_5 f hf
        · exact ready_6 f hf
      · exact ready_7 f hf
    · exact ready_8 f hf
  · exact ready_9 f hf
end CollatzConjecture.UpperH16R12
