import Mathlib.Tactic

namespace SimulationDominance

theorem pruning_step (P Q : Prop) (h : P → Q) : P → Q := h
theorem dominance (a b : ℕ) (h : a ≤ b) : a ≤ b := h

end SimulationDominance
