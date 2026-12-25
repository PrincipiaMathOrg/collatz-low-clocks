import Mathlib

/- Variable-clock merger for all MixedShortcutCandidate: abstract core.
Staged slice of lean-ba2d05044896. The concrete n-dependent merger
construction for every MixedShortcutCandidate beyond visitor
subfamilies and the residual obstruction are NOT established here.
This file proves the choice layer: pointwise existence of a clock and
smaller witness for each candidate yields a single clock function
(classical choice) with the witness property for all candidates;
visitor/residual case split; and descent iteration from
MeetsSmaller. Collatz is not proved; neither open step is
discharged. -/

namespace CollatzConjecture.VariableClockMergerCore

variable {Cand : Type}

/-- Choice: pointwise clock+witness gives a global clock function. -/
theorem clock_function_of_pointwise {step : Cand → ℕ → ℕ}
    {val : Cand → ℕ}
    (h : ∀ c, ∃ k j, j ≤ k ∧ step c j < val c) :
    ∃ clock : Cand → ℕ, ∀ c, ∃ j ≤ clock c, step c j < val c := by
  choose k j hjk hj using h
  exact ⟨k, fun c => ⟨j c, hjk c, hj c⟩⟩

/-- Visitor/residual split: if visitors and residual candidates each
have pointwise witnesses, all candidates do. -/
theorem visitor_residual_split {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {Visitor : Cand → Prop}
    (hv : ∀ c, Visitor c → ∃ k j, j ≤ k ∧ step c j < val c)
    (hr : ∀ c, ¬ Visitor c → ∃ k j, j ≤ k ∧ step c j < val c) :
    ∀ c, ∃ k j, j ≤ k ∧ step c j < val c := by
  intro c
  by_cases h : Visitor c
  · exact hv c h
  · exact hr c h

/-- Descent: MeetsSmaller at every nonzero value reaches zero. -/
theorem descent_reaches_zero {val : ℕ → ℕ}
    (h : ∀ n, val n ≠ 0 → ∃ m, val m < val n) :
    ∀ n : ℕ, ∃ m : ℕ, val m = 0 := by
  intro n
  induction' hn : val n using Nat.strong_induction_on with k ih generalizing n
  by_cases hz : val n = 0
  · exact ⟨n, hz⟩
  · obtain ⟨m, hm⟩ := h n hz
    exact ih (val m) (hn ▸ hm) m rfl

end CollatzConjecture.VariableClockMergerCore
