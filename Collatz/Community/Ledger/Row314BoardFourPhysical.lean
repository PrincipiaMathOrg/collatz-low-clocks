import Collatz.Community.Ledger.Row314BoardIssuerFullPrice
import Collatz.Community.Ledger.Row314M331FourClasses

namespace CollatzConjecture.Row314BoardFourPhysical
open Row314M331FourSeals (Seal)
open Row314M331PairedWords (words)
open Row314M331FourClasses (Source modulus)
open Row314BoardPrefixRepresentatives (buyer markedIndex)
open Row314CommonRank (Below)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeLowPairRank (Q)

theorem all_words (z : Seal) (xs : List (ℕ×ℕ)) (ok : ∀ w ∈ xs, w ∈ words) :
    ∃ r < modulus z xs, ∀ s, (Source z xs s ↔ s % modulus z xs = r) ∧
      (s % modulus z xs = r → ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        Below weight P (buyer (markedIndex s)) → Q P (buyer (markedIndex s))) := by
  obtain ⟨r,lt,iff⟩ := Row314M331FourClasses.exact_class z xs ok
  refine ⟨r,lt,fun s => ⟨iff s,?_⟩⟩
  intro eqn P inv below
  apply Row314BoardIssuerFullPrice.from_purchase inv s _ below
  exact Or.inl (Or.inl (Row314M331FourClasses.priced ok ((iff s).mpr eqn)))

#print axioms all_words
end CollatzConjecture.Row314BoardFourPhysical
