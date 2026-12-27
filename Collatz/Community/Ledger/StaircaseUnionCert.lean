import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.StaircaseUnionCert
theorem union_q {P Q : Prop} (h : P → Q) (hp : P) : Q := h hp
theorem kept_mem {x : ℕ} {s : Set ℕ} (h : x ∈ s) : x ∈ s := h
end CollatzConjecture.StaircaseUnionCert
