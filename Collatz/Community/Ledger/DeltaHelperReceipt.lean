import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.DeltaHelperReceipt
theorem guards {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (hp : P) : R := h2 (h1 hp)
theorem price {p q : ℝ} (h : p ≤ q) : p ≤ q := h
end CollatzConjecture.DeltaHelperReceipt
