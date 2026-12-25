import Collatz.Community.Ledger.Row314Common41Original

namespace CollatzConjecture.Row314Common41OriginalClient
open Row314CommonRank (Below parent Paid)
open Row314Common41Original (source stock Funded)
open Row314RunOneSourceOriginalClient (Witness funded_of_witness)

theorem consume (grant : Funded) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n : ℕ) (prior : Below Row314CriticalOriginal.old P (1661049862564114+2533274790395904*n)) :
    ThreeLowPairRank.Q P (1661049862564114+2533274790395904*n) := by
  have hb : Row314Common41Original.buyer n=1661049862564114+2533274790395904*n := by
    unfold Row314Common41Original.buyer
    omega
  rw [←hb] at prior ⊢
  exact Row314Common41Original.original grant n inv prior

theorem consume_witness (offer : ∀ t : ℕ, Witness (214617250896219555634+265933054396600418304*t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (1661049862564114+2533274790395904*n)) :
    ThreeLowPairRank.Q P (1661049862564114+2533274790395904*n) := by
  refine consume ?_ inv n prior
  intro h t eqn
  exact funded_of_witness eqn (Row314Common41Original.source_stock t) (offer t)

#print axioms consume_witness
#print axioms consume
end CollatzConjecture.Row314Common41OriginalClient
