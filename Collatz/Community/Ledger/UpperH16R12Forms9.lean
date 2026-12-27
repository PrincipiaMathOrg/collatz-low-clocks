import Collatz.Community.Ledger.UpperH16R12Buyer

namespace CollatzConjecture.UpperH16R12
open NativeUpperPathAPI (Form)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
def forms9 : List Form := [
⟨575006707203585504818482,726174527205650208915456,65⟩,
]
theorem ready_9 : ∀ f ∈ forms9, NativeProfileFlow.Ready buyer.a buyer.s f.a f.s := by
  intro f hf
  simp only [forms9] at hf
  fin_cases hf
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_13 Row314FootRank.CompanionBook.of243_0 8 12 (by decide) (by decide) 1002961368854847 1266637395197952 575006707203585504818482 726174527205650208915456 (by decide) (by decide)
end CollatzConjecture.UpperH16R12
