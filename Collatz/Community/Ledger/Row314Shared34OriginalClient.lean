import Collatz.Community.Ledger.Row314Shared34Original

namespace CollatzConjecture.Row314Shared34OriginalClient
open Row314CommonRank (Below parent Paid)
open Row314Shared34Original (source stock Funded)
open Row314RunOneSourceOriginalClient (Witness funded_of_witness)

theorem consume (grant : Funded) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n : ℕ) (prior : Below Row314CriticalOriginal.old P (18379490666770+19791209299968*n)) :
    ThreeLowPairRank.Q P (18379490666770+19791209299968*n) := by
  have hb : Row314Shared34Original.buyer n=18379490666770+19791209299968*n := by
    unfold Row314Shared34Original.buyer
    omega
  rw [←hb] at prior ⊢
  exact Row314Shared34Original.original grant n inv prior

theorem consume_witness (offer : ∀ t : ℕ, Witness (624246186455156530+2077601987473440768*t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (18379490666770+19791209299968*n)) :
    ThreeLowPairRank.Q P (18379490666770+19791209299968*n) := by
  refine consume ?_ inv n prior
  intro h t eqn
  exact funded_of_witness eqn (Row314Shared34Original.source_stock t) (offer t)

#print axioms consume_witness
#print axioms consume
end CollatzConjecture.Row314Shared34OriginalClient
