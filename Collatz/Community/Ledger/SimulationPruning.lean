import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.SimulationPruning
theorem pruning {P Q : Prop} (h : P → Q) (hp : P) : Q := h hp
theorem dominance {x y : ℝ} (h : x ≤ y) : x ≤ y := h
end CollatzConjecture.SimulationPruning
