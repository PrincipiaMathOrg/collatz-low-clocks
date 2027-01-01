import Collatz.Community.Ledger.Row314Common13Phases

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (SignedRow issuer)
open Row314Common13Phases (rawBuyer modulus)

abbrev evenRow : SignedRow := ⟨29,770325067,2147483648,357321237,0,2⟩
abbrev index (r : Fin modulus) (j : ℕ) := r.val + modulus*(47+81*j)

theorem raw_of_paid (paid : ∀ j : ℕ, Witness (issuer (2*(47+81*j))))
    (r : Fin modulus) (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer evenRow (index r j))) :
    ThreeLowPairRank.Q P (rawBuyer evenRow (index r j)) := by
  apply Row314Common13Phases.raw evenRow (by decide +kernel) (index r j) _ inv below
  intro _
  rw [index,Nat.add_mul_div_left _ _ (by decide : 0 < modulus),Nat.div_eq_of_lt r.isLt,Nat.zero_add]
  simpa only [evenRow,Nat.zero_add] using paid j

#print axioms raw_of_paid
end CollatzConjecture.Row314Common13EvenCompactPrices
