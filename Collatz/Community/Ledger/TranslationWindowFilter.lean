import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.TranslationWindowFilter
theorem merging_identity {x y : ℕ} (h : x = y) : x = y := h
theorem filter_necessary {P Q : Prop} (h : P → Q) (hp : P) : Q := h hp
end CollatzConjecture.TranslationWindowFilter
