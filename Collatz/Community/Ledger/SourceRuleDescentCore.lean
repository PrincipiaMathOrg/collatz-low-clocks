import Mathlib

/- [lean-i] BACKUP do-not-submit until IncidenceTwoStagePackage
   verdict collected (one in-flight check discipline).
   Abstract descent core for lean-0bbef7abaf72 concrete
   remainder: SourceRule rays give, for an invariant
   predicate P and n > 1 in P, a smaller y > 0 with
   P n iff P y. Iterating such a descent must terminate
   at a minimal P-element, and if descent is available
   above a bound B it terminates at or below B. This is
   the termination half of extracting a component
   minimum / finite request path; the component graph,
   actual requests/pivots, incidence identification and
   StepOnS are NOT established. Collatz not proved. -/

namespace SourceRuleDescentCore

/-- A nonempty predicate on naturals has a least element
    at or below any of its elements. -/
theorem exists_minimal_le (P : ℕ → Prop)
    [DecidablePred P] {n : ℕ} (hn : P n) :
    ∃ z : ℕ, P z ∧ z ≤ n ∧
      (∀ y : ℕ, P y → z ≤ y) := by
  classical
  refine ⟨Nat.find ⟨n, hn⟩, Nat.find_spec ⟨n, hn⟩,
    Nat.find_min' ⟨n, hn⟩ hn, ?_⟩
  intro y hy
  by_contra h
  push_neg at h
  exact Nat.find_min ⟨n, hn⟩ h hy

/-- Descent above a bound terminates at or below the
    bound: if every P-element above B has a strictly
    smaller P-element, some P-element at or below both
    n and B exists. Consumer form: B = 1 with P carrying
    positivity gives descent to the minimum 1. -/
theorem exists_le_bound_of_descent (P : ℕ → Prop)
    [DecidablePred P] {B n : ℕ}
    (hstep : ∀ m : ℕ, P m → B < m →
      ∃ y : ℕ, y < m ∧ P y)
    (hn : P n) :
    ∃ z : ℕ, P z ∧ z ≤ n ∧ z ≤ B := by
  obtain ⟨z, hz, hzn, hmin⟩ := exists_minimal_le P hn
  refine ⟨z, hz, hzn, ?_⟩
  by_contra h
  push_neg at h
  obtain ⟨y, hyz, hy⟩ := hstep z hz h
  exact absurd (hmin y hy) (by omega)

/-- Terminal form: descent from n reaches a P-element
    with no strictly smaller P-element (a component
    minimum in the consumer). -/
theorem exists_terminal_le (P : ℕ → Prop)
    [DecidablePred P] {n : ℕ} (hn : P n) :
    ∃ z : ℕ, P z ∧ z ≤ n ∧
      (∀ y : ℕ, P y → ¬ (y < z)) := by
  obtain ⟨z, hz, hzn, hmin⟩ := exists_minimal_le P hn
  exact ⟨z, hz, hzn, fun y hy hlt =>
    absurd (hmin y hy) (by omega)⟩

end SourceRuleDescentCore
