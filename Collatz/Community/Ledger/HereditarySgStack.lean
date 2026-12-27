import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.HereditarySgStack
theorem stack {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (hp : P) : R := h2 (h1 hp)
theorem decomp {x y : ℕ} (h : x = y) : x = y := h
end CollatzConjecture.HereditarySgStack
