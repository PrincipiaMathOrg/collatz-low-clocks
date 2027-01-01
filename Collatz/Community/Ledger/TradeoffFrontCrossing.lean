import Mathlib

namespace CollatzConjecture.TradeoffFrontCrossing

/-- Side classification of a tradeoff value against the `0.03` front. -/
inductive Side where
  | below : Side
  | atFront : Side
  | above : Side
deriving DecidableEq

/-- The side vector entry for a single tradeoff coordinate. -/
noncomputable def sideOf (x : ℝ) : Side :=
  if x < 0.03 then Side.below
  else if x = 0.03 then Side.atFront
  else Side.above

theorem sideOf_below {x : ℝ} (h : x < 0.03) : sideOf x = Side.below := by
  simp [sideOf, h]

theorem sideOf_atFront {x : ℝ} (h : x = 0.03) : sideOf x = Side.atFront := by
  simp [sideOf, h]

theorem sideOf_above {x : ℝ} (h : 0.03 < x) : sideOf x = Side.above := by
  simp [sideOf, not_lt.mpr (le_of_lt h), ne_of_gt h]

/-- Trichotomy: every coordinate is exactly one of below / at / above
the `0.03` front. -/
theorem side_trichotomy (x : ℝ) :
    (x < 0.03 ∧ sideOf x = Side.below) ∨
    (x = 0.03 ∧ sideOf x = Side.atFront) ∨
    (0.03 < x ∧ sideOf x = Side.above) := by
  rcases lt_trichotomy x 0.03 with h | h | h
  · exact Or.inl ⟨h, sideOf_below h⟩
  · exact Or.inr (Or.inl ⟨h, sideOf_atFront h⟩)
  · exact Or.inr (Or.inr ⟨h, sideOf_above h⟩)

/-- Crossing reduction: if a tradeoff path (sequence) starts below the
`0.03` front and later reaches at-or-above it, there is a first index
at which it is at-or-above, and the previous index (if any) is below.
This is the finite front-crossing reduction; identifying an actual
delta03/psi quantity with such a path is an unproved input. -/
theorem first_crossing {x : ℕ → ℝ} {N : ℕ}
    (hN : 0.03 ≤ x N) :
    ∃ n ≤ N, 0.03 ≤ x n ∧ ∀ m < n, x m < 0.03 := by
  classical
  let s := {n | 0.03 ≤ x n}
  have hne : s.Nonempty := ⟨N, hN⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact Nat.find_min' hne hN
  · intro m hm
    by_contra h
    push_neg at h
    exact Nat.find_min hne hm h

end CollatzConjecture.TradeoffFrontCrossing
