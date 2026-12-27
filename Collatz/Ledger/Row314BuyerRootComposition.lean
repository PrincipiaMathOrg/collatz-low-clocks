import Collatz.Ledger.Row314CircuitFrontier

namespace CollatzConjecture.Row314BuyerRootComposition

open Row314TariffBottom (parent)
open Row314BuyerFootprints (weight)
open Row314BuyerTransfers (Guard)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- The guarded purchase exported by an entire affine root, evaluated at its physical caller. -/
abbrev Root (a s L : ℕ) (P : ℕ → Prop) := ∀ z : ℕ,
  Guard L ((a + s*z - 82)/288) →
    TriplingAgreementBelowWith (weight L) P (a + s*z) → ThreeLowPairRank.Q P (a + s*z)

theorem callbacks {L : ℕ} {P : ℕ → Prop} (one : Root 82 576 L P) (two : Root 2098 2304 L P) :
    Row314CircuitFrontier.HeightOne L P ∧ Row314CircuitFrontier.HeightTwo L P := by
  constructor
  · intro h even _ guard _ _ _
    have addr : 82 + 576*(h/2) = parent h := by unfold parent; omega
    have atRoot := one (h/2)
    rw [addr] at atRoot
    exact atRoot (by simpa [parent] using guard)
  · intro h seven _ guard _ _ _ _
    have addr : 2098 + 2304*(h/8) = parent h := by unfold parent; omega
    have atRoot := two (h/8)
    rw [addr] at atRoot
    exact atRoot (by simpa [parent] using guard)

theorem open_steps {L : ℕ} (big : 2^77 < L) (one : Root 82 576 L ReachesOne)
    (two : Root 2098 2304 L ReachesOne) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  (Row314CircuitFrontier.open_steps_iff_remaining big).2 (callbacks one two)

theorem official {L : ℕ} (big : 2^77 < L) (one : Root 82 576 L ReachesOne)
    (two : Root 2098 2304 L ReachesOne) (n : ℕ) (hn : 0 < n) :
    ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_open_steps (open_steps big one two).1 (open_steps big one two).2 n hn

end CollatzConjecture.Row314BuyerRootComposition
