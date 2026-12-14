import Collatz.Ledger.MixedResiduesMore
import Collatz.Reduction

/-!
# The mixed-descent open step has exactly the strength of the Collatz conjecture

Part lean-07419dcfd6ea. The route sorry `MixedDescent.remaining_mergers`
(`Collatz/Routes/MixedDescent.lean`) is, as a universally quantified statement,
equivalent to the official Collatz statement, and hence to the two open steps
`NoNontrivialCycle ∧ NoDivergentOrbit`. Assembled from the ledger theorems
`collatz_of_mixedShortcutCandidates`, `mixed_descent_of_collatz`,
`collatz_of_open_steps`, `open_steps_of_collatz`.

So proving `remaining_mergers` is neither easier nor harder than the conjecture: the
residue filters (`MixedShortcutCandidate`) remove only cases the ledger already
settles, and no weaker form of the route's step suffices.
-/

namespace CollatzConjecture.MixedDescentExactStrength

/-- The open step of the mixed-descent route, as one statement. -/
def RemainingMergers : Prop :=
  ∀ n : ℕ, 1 < n → MixedShortcutCandidate n → MeetsSmaller n

/-- The official Collatz statement for `collatzStep`. -/
def CollatzStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m, collatzStep^[m] n = 1

/-- Unrestricted mixed descent. -/
def AllMeetSmaller : Prop :=
  ∀ n : ℕ, 1 < n → MeetsSmaller n

theorem remainingMergers_iff_collatz : RemainingMergers ↔ CollatzStatement := by
  constructor
  · intro h n hn
    exact collatz_of_mixedShortcutCandidates h n hn
  · intro h n hn _
    exact mixed_descent_of_collatz h n hn

theorem allMeetSmaller_iff_collatz : AllMeetSmaller ↔ CollatzStatement := by
  constructor
  · intro h n hn
    exact collatz_of_mixed_descent h n hn
  · intro h n hn
    exact mixed_descent_of_collatz h n hn

theorem remainingMergers_iff_allMeetSmaller : RemainingMergers ↔ AllMeetSmaller :=
  remainingMergers_iff_collatz.trans allMeetSmaller_iff_collatz.symm

theorem collatz_iff_openSteps : CollatzStatement ↔ NoNontrivialCycle ∧ NoDivergentOrbit := by
  constructor
  · intro h
    exact open_steps_of_collatz h
  · rintro ⟨hc, hd⟩ n hn
    exact collatz_of_open_steps hc hd n hn

/-- The route's open step is exactly the conjunction of the two open steps. -/
theorem remainingMergers_iff_openSteps :
    RemainingMergers ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=
  remainingMergers_iff_collatz.trans collatz_iff_openSteps

end CollatzConjecture.MixedDescentExactStrength
