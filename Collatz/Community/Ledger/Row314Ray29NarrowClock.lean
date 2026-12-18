import Collatz.Community.Ledger.Row314Ray29BoundaryMass
import Mathlib.Tactic.IntervalCases

namespace CollatzConjecture.Row314Ray29NarrowClock

open Function Row314Ray29BoundaryMass
open scoped BigOperators

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def visitors : Finset ℕ := {95334, 95543, 95625, 96312, 98033}

private def lateNodes (j : ℕ) : Finset ℕ :=
  if j = 0 then {95625, 96312} else ∅

/-- The two permitted late visitors have no later ancestor carrying their top observation. -/
private theorem earlier_ne {t j : ℕ} (ht : t = 95625 ∨ t = 96312)
    (hj : j < 11) (nonzero : j ≠ 0) : observed 16 t j ≠ observed 16 t 0 := by
  rcases ht with rfl | rfl <;> interval_cases j <;> first | contradiction | decide +kernel

/-- Five visitors to 3077 and at most two unresolved top incidences bound the
    candidate's first arrival. Its own trajectory is used only through clock 668. -/
theorem clock694 : Hit 694 (buyer 337262) := by
  apply candidate 16 11 527 501 337262 668 3077 visitors lateNodes
    (by decide) (by decide +kernel)
  · intro t ht
    simp [visitors] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨501, by decide, by decide +kernel⟩
    · exact ⟨501, by decide, by decide +kernel⟩
    · exact ⟨539, by decide, by decide +kernel⟩
    · exact ⟨539, by decide, by decide +kernel⟩
    · exact ⟨501, by decide, by decide +kernel⟩
  · intro t ht
    simp [visitors] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro t ht j hj same _cut missing
    by_cases unsettled : t = 95625 ∨ t = 96312
    · by_cases zero : j = 0
      · subst j
        simpa [lateNodes] using unsettled
      · exact (earlier_ne unsettled hj zero same).elim
    · apply False.elim
      apply missing
      rw [same]
      simp [visitors] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact (unsettled (Or.inl rfl)).elim
        | exact (unsettled (Or.inr rfl)).elim
        | exact ⟨527, by decide, by decide +kernel⟩
  · decide +kernel

end CollatzConjecture.Row314Ray29NarrowClock
