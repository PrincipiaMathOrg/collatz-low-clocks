import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.RequiredPriceCore

/- Abstract required-price core for lean-fcf9faa74a7f
(required prices selection density o(B), unpaid iff
counterexample). Proved: (1) disjoint exception/unpaid/
required classes have additive cardinalities;
(2) injection bound: an injective selection map bounds
selected count by target count; (3) rate arithmetic:
unpaid at most `B/300` of `B` leaves at least
`299*B/300` paid. NOT proved here: Residual4 Below
bridge, anti-concentration, density o(B), or that
unpaid is equivalent to a counterexample.
Collatz is not proved. -/

theorem disjoint_classes_card {α : Type*} [DecidableEq α]
    {E U R : Finset α}
    (hEU : Disjoint E U) (hER : Disjoint E R)
    (hUR : Disjoint U R) :
    (E ∪ U ∪ R).card = E.card + U.card + R.card := by
  have h1 : Disjoint (E ∪ U) R :=
    Finset.disjoint_union_left.mpr ⟨hER, hUR⟩
  rw [Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint hEU]

theorem injection_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hmaps : ∀ a ∈ s, f a ∈ t)
    (hinj : Set.InjOn f s) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f hmaps hinj

theorem rate_paid {B unpaid paid : ℝ}
    (htotal : paid + unpaid = B)
    (hunpaid : unpaid ≤ B / 300) :
    299 * B / 300 ≤ paid := by
  linarith

end CollatzConjecture.RequiredPriceCore
