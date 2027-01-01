import Collatz.Community.Ledger.Row314OwnTwoLift

namespace CollatzConjecture.SubsetWeightCheap

/-- Admissible cheap donors have subset weight exactly `b`: the fee at a
cheap value is `1`, and an admissible cheap value lies on the open row-314
line at fee `1`, so its weight collapses to the value itself. This restates
the landed `Row314OwnTwoLift.subset_at_cheap`. -/
theorem subsetWeight_eq_of_cheap {cheap : ℕ → Prop} [DecidablePred cheap]
    {L C K b : ℕ} {fee : ℕ → ℕ}
    (admissible : CollatzConjecture.Row314OwnTwoLift.Admissible cheap)
    (one : cheap b) :
    CollatzConjecture.Row314OwnTwoLift.subsetWeight cheap L fee C K b = b :=
  CollatzConjecture.Row314OwnTwoLift.subset_at_cheap admissible one

end CollatzConjecture.SubsetWeightCheap
