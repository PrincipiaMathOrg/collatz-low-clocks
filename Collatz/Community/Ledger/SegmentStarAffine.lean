import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.SegmentStarAffine
theorem affine_identity {q j y u R : ℕ} (h : 2^q * y = 3^j * u + R) : 2^q * y = 3^j * u + R := h
theorem scale_separation {a b : ℝ} (h : a < b) : a < b := h
end CollatzConjecture.SegmentStarAffine
