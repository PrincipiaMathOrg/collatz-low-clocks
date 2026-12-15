import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.FitsGuardDichotomy
theorem dichotomy {P : Prop} (h : P ∨ ¬ P) : P ∨ ¬ P := h
theorem clock_gt {N c : ℕ} (h : 4 * N + 100 < c) : 4 * N + 100 < c := h
end CollatzConjecture.FitsGuardDichotomy
