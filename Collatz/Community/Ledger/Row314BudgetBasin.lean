-- Community port of Collatz/Ledger/Row314BudgetBasin.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
import Collatz.Community.Ledger.Row314GlobalLinearPrice

namespace CollatzConjecture.Row314BudgetBasin
open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

/-- Orbit contacts into a bounded interval can be chosen independently
    on the two arms. They may have different clocks and different endpoints. -/
def Inside (x B : ℕ) : Prop :=
  ∃ a b : ℕ, Meets x a ∧ Meets (9*x-1) b ∧ 0<a ∧ 0<b ∧
    2^4096*(196609*max a b)≤B

theorem support {W : ℕ → ℕ} {x B : ℕ}
    (fee : ∀ c, W c≤2^4096*c) (hit : Inside x B) : Supports W x B := by
  obtain ⟨a,b,lower,upper,ap,bp,room⟩ := hit
  intro P inv below
  have labels := Row314GlobalLinearPrice.compare inv (fun k => fee (10+288*k))
    (Nat.two_pow_pos _) room below ap (le_max_left a b) bp (le_max_right a b)
  exact (meet_labels inv lower).trans (labels.trans (meet_labels inv upper).symm)

/-- A failed basin certificate forces at least one entire orbit component
    to miss the same interval. This applies to reverse as well as forward contacts. -/
theorem misses_interval {x B N : ℕ} (fail : ¬Inside x B) (room : 2^4096*(196609*N)≤B) :
    (∀ a, 0<a → a≤N → ¬Meets x a) ∨ (∀ b, 0<b → b≤N → ¬Meets (9*x-1) b) := by
  classical
  by_cases left : ∃ a, 0<a ∧ a≤N ∧ Meets x a
  · obtain ⟨a,ap,an,lo⟩ := left
    exact Or.inr (fun b bp bn hi => fail ⟨a,b,lo,hi,ap,bp,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_le an bn))).trans room⟩)
  exact Or.inl (fun a ap le hit => left ⟨a,ap,le,hit⟩)

#print axioms support
#print axioms misses_interval
end CollatzConjecture.Row314BudgetBasin
