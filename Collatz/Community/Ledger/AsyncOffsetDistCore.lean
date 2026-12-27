import Mathlib
/-! # Async offset finite distribution: generic core
Pool-exhaustion claim of critic-parked lean-225f814839be.
Critic steer: finite count/density row is not a link of a
written chain; no more level tables. Only generic finite
distribution counting. No h<20000 scan identification, no
uniform statement, neither open step established. -/
namespace CollatzConjecture.AsyncOffsetDistCore

/-- Distinct offset fibres are disjoint. -/
theorem offset_fibers_disjoint (s : Finset ℕ) (off : ℕ → ℕ)
    {k j : ℕ} (h : k ≠ j) :
    Disjoint (s.filter (fun x => off x = k))
      (s.filter (fun x => off x = j)) := by
  rw [Finset.disjoint_left]
  intro x hx hxj
  simp at hx hxj
  exact h (hx.2.symm.trans hxj.2)

/-- Each offset count is a sub-count of the total. -/
theorem offset_count_le (s : Finset ℕ) (off : ℕ → ℕ) (k : ℕ) :
    (s.filter (fun x => off x = k)).card ≤ s.card :=
  Finset.card_filter_le s _

/-- Even h below 20000 are a sub-count of h below 20000. -/
theorem even_below_card_le :
    ((Finset.range 20000).filter Even).card ≤ 20000 := by
  have h := Finset.card_filter_le (Finset.range 20000) Even
  simpa using h

/-- First-offset predicate is a sub-count. -/
theorem first_offset_le (s : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    (s.filter p).card ≤ s.card :=
  Finset.card_filter_le s p

/-- Finite distribution does not give the uniform statement:
explicit countermodel shape. -/
theorem finite_not_uniform :
    (∀ h < 2, h ≠ 2) ∧ ¬ (∀ h : ℕ, h ≠ 2) := by
  constructor
  · intro h hh; omega
  · intro h; exact h 2 rfl

end CollatzConjecture.AsyncOffsetDistCore
