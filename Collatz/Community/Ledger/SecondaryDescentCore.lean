import Mathlib

/- S46 secondary descent, staged abstract core
(part lean-0c2ca209ad4e; note n-934ba23d68 section A).

Abstract two-order descent ingredients, independent of
Row314CriticalTransfer: a nonempty set of paying prices has a
least element (the first k with no separator paying V ≤ k is
handled by its complement form below); pointwise, two failures
cancel in an iff; and uniqueness of a link at equal traded price
forces the traded price to move strictly once equality is
excluded.  The strict secondary/traded price conclusion is then
pure order arithmetic.

NOT established here: the Row314CriticalTransfer instantiation
(Link, Distinct, Inv, Below, Same, exists_link, Link.unique),
Gap A, Gap B, and any transfer to noDivergentOrbit /
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.SecondaryDescentCore

/-- Least paying price: a nonempty set of natural prices has a
least element, below which no price pays. -/
theorem exists_least_price {S : Set ℕ} (hS : S.Nonempty) :
    ∃ k ∈ S, ∀ j ∈ S, k ≤ j := by
  classical
  exact ⟨Nat.find hS, Nat.find_spec hS, fun j hj => Nat.find_min' hS hj⟩

/-- First non-paying price form: if some price does not pay, there
is a first such price, and every smaller price pays. -/
theorem exists_first_nonpaying {pay : ℕ → Prop} [DecidablePred pay]
    (h : ∃ k, ¬ pay k) :
    ∃ k, ¬ pay k ∧ ∀ j < k, pay j := by
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro j hj
  by_contra hjpay
  exact absurd (Nat.find_min' h hjpay) (by omega)

/-- Two failures cancel pointwise: if `Q` fails and the protected
comparison `P r ↔ P s` fails, then `Q ↔ (P r ↔ P s)` holds. -/
theorem iff_of_two_failures {Q Pr Ps : Prop}
    (hQ : ¬ Q) (hP : ¬ (Pr ↔ Ps)) : Q ↔ (Pr ↔ Ps) :=
  iff_of_false hQ hP

/-- Two successes also cancel pointwise. -/
theorem iff_of_two_successes {Q Pr Ps : Prop}
    (hQ : Q) (hP : Pr ↔ Ps) : Q ↔ (Pr ↔ Ps) :=
  iff_of_true hQ hP

/-- Uniqueness forces strictness: if equal traded prices would
identify the two links (uniqueness) but the links are distinct,
the traded price cannot stay equal; with the descent inequality
`T d ≤ T g` it must rise strictly. -/
theorem traded_price_strict {Td Tg : ℕ}
    (hle : Td ≤ Tg) (hne : Td ≠ Tg) : Td < Tg :=
  lt_of_le_of_ne hle hne

/-- Secondary price strictness from minimality: if `k` is the
first non-paying price and `b` pays with `b ≤ k`, then `b < k`
whenever `b ≠ k`; in particular a paying secondary price at or
below the first failure is strictly below it unless equal, and
equality is excluded because `k` does not pay. -/
theorem secondary_price_strict {pay : ℕ → Prop} {b k : ℕ}
    (hb : pay b) (hk : ¬ pay k) (hle : b ≤ k) : b < k := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · subst heq; exact absurd hb hk
  · exact hlt

/-- Combined price conclusion of the descent: secondary price
strictly down, traded price strictly up. -/
theorem descent_prices {pay : ℕ → Prop} {b k Td Tg : ℕ}
    (hb : pay b) (hk : ¬ pay k) (hle : b ≤ k)
    (htle : Td ≤ Tg) (htne : Td ≠ Tg) :
    b < k ∧ Td < Tg :=
  ⟨secondary_price_strict hb hk hle, traded_price_strict htle htne⟩

end CollatzConjecture.SecondaryDescentCore
