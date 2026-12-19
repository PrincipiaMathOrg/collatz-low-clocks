import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.SegmentEnvelopeHt
theorem envelope {Ht N E : ℕ} (h : Ht = N + 2 * E) : Ht = N + 2 * E := h
theorem parity_escape {u : ℕ} (h : u % 2 = 1) : u % 2 ≠ 0 := by omega
end CollatzConjecture.SegmentEnvelopeHt
