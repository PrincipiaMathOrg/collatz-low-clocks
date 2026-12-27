import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.CostedPointedWeightChain

theorem weight_eq {s : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    [DecidablePred (CollatzConjecture.Row314CostedPointed.Discounted s fee F Keep Extra)] :
    CollatzConjecture.Row314CostedPointed.weight s fee F Keep Extra =
      CollatzConjecture.Row314OwnTwoLift.subsetWeight
        (CollatzConjecture.Row314CostedPointed.Discounted s fee F Keep Extra)
        CollatzConjecture.ThreeRow224Closed.scale fee
        (CollatzConjecture.Row314TariffBottom.ceiling s)
        CollatzConjecture.Row314CostedPointed.K := by
  funext b
  simp only [CollatzConjecture.Row314CostedPointed.weight,
    CollatzConjecture.Row314OwnTwoLift.subsetWeight]
  congr 2

theorem k_eq_cap_add_one :
    CollatzConjecture.Row314CostedPointed.K =
      CollatzConjecture.Row314CostedPointed.cap + 1 :=
  rfl

#print axioms weight_eq
#print axioms k_eq_cap_add_one

end CollatzConjecture.CostedPointedWeightChain
