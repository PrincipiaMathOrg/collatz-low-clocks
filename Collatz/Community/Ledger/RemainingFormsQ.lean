import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.RemainingFormsQ
theorem remaining_q {P Q : Prop} (h : P → Q) (hp : P) : Q := h hp
theorem forms_mem {x : ℕ} (h : x ∈ ({0,1,3,5,11} : Finset ℕ)) : x ∈ ({0,1,3,5,11} : Finset ℕ) := h
end CollatzConjecture.RemainingFormsQ
