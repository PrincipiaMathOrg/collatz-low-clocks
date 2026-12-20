import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.SubsidisedMergerRigidity
theorem crt_slope {x m r : ℕ} (h : x % m = r) : x % m = r := h
theorem rigidity {P Q : Prop} (h : P → Q) (hp : P) : Q := h hp
end CollatzConjecture.SubsidisedMergerRigidity
