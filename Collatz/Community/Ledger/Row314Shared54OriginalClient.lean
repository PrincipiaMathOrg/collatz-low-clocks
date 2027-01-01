import Collatz.Community.Ledger.Row314Shared54Original

namespace CollatzConjecture.Row314Shared54OriginalClient
open Row314Shared54Original (stock)
open Row314CommonRank (Below parent Paid)

theorem consume (grant : ∀ {h t : ℕ},
    parent h=603882650731179169105714+2178523581616950626746368*t →
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(24711109066504779+2^55*n))) :
    ThreeLowPairRank.Q P (82+576*(24711109066504779+2^55*n)) :=
  Row314Shared54Original.original grant n inv prior
theorem consume_parities
    (evenGrant : ∀ {h t : ℕ}, parent h=603882650731179169105714+4357047163233901253492736*t →
      Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    (oddGrant : ∀ {h t : ℕ}, parent h=2782406232348129795852082+4357047163233901253492736*t →
      Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(24711109066504779+2^55*n))) :
    ThreeLowPairRank.Q P (82+576*(24711109066504779+2^55*n)) := by
  refine consume ?_ inv n prior
  intro h t hs
  rcases Nat.mod_two_eq_zero_or_one t with zero | one
  · apply evenGrant (t:=t/2)
    omega
  · apply oddGrant (t:=t/2)
    omega

theorem consume_witness_parities
    (evenOffer : ∀ t : ℕ, Row314RunOneSourceOriginalClient.Witness
      (603882650731179169105714+4357047163233901253492736*t))
    (oddOffer : ∀ t : ℕ, Row314RunOneSourceOriginalClient.Witness
      (2782406232348129795852082+4357047163233901253492736*t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(24711109066504779+2^55*n))) :
    ThreeLowPairRank.Q P (82+576*(24711109066504779+2^55*n)) := by
  refine consume ?_ inv n prior
  intro h t eqn
  apply Row314RunOneSourceOriginalClient.funded_of_witness eqn
    (Row314Shared54Original.source_stock t)
  rcases Nat.mod_two_eq_zero_or_one t with zero | one
  · have a : 603882650731179169105714+2178523581616950626746368*t =
        603882650731179169105714+4357047163233901253492736*(t/2) := by omega
    rw [a]
    exact evenOffer (t/2)
  · have a : 603882650731179169105714+2178523581616950626746368*t =
        2782406232348129795852082+4357047163233901253492736*(t/2) := by omega
    rw [a]
    exact oddOffer (t/2)

#print axioms consume_witness_parities

#print axioms consume
#print axioms consume_parities
end CollatzConjecture.Row314Shared54OriginalClient
