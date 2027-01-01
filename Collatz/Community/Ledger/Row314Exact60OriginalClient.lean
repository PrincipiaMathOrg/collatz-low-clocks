import Collatz.Community.Ledger.Row314Exact60Original

namespace CollatzConjecture.Row314Exact60OriginalClient
open Row314Exact60Original (stock)
open Row314CommonRank (Below parent Paid)

theorem consume (grant : ∀ {h t : ℕ},
    parent h=257669665281531353125177138+278851018446969680223535104*t →
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(1609978177900919371+2^62*n))) :
    ThreeLowPairRank.Q P (82+576*(1609978177900919371+2^62*n)) :=
  Row314Exact60Original.original grant n inv prior
theorem consume_witness
    (offer : ∀ t : ℕ, Row314RunOneSourceOriginalClient.Witness
      (257669665281531353125177138+278851018446969680223535104*t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(1609978177900919371+2^62*n))) :
    ThreeLowPairRank.Q P (82+576*(1609978177900919371+2^62*n)) := by
  refine consume ?_ inv n prior
  intro h t eqn
  exact Row314RunOneSourceOriginalClient.funded_of_witness eqn
    (Row314Exact60Original.source_stock t) (offer t)

#print axioms consume_witness

#print axioms consume
end CollatzConjecture.Row314Exact60OriginalClient
