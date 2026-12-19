-- Direct roots 29/40: exact DirectImages contacts with the root endpoint labels
-- (part lean-22a5e203e42d, from n-4d62f6f1e9 / think-fcf73c07ab92).  Exact
-- reverse enumeration over RayComponentCore.norm, as in V217UpperSmallHelpers.
-- New mathematics: computation (findings note of this part).  No callback discharged.
import Collatz.Community.Ledger.DirectRootLabelsCore

namespace CollatzConjecture.DirectRootLabels
open RayComponentCore (Label advance norm)
open V217UpperSmallHelpers (level)

/-- Endpoint labels of direct root 40: lower arm and upper (`9B - 1`) arm. -/
theorem root40_arms :
    norm ((ray 40).1, (ray 40).2) 30 = (40125677255, 3 ^ 22) ∧
    norm (9 * (ray 40).1 - 1, 9 * (ray 40).2) 30 = (120377031761, 3 ^ 23) := by
  decide +kernel

theorem root40_slope : (ray 40).2 = 2 ^ 30 * 3 ^ 9 := by decide +kernel

def allowed40 : List (ℕ × ℕ × ℕ) := [(30, 0, 1), (40, 0, 1)]

set_option maxHeartbeats 16000000 in
theorem check40_lo : scan (ray 40).2 46 allowed40 45 0 (level 46 40125677255 22 0) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem check40_hi : scan (ray 40).2 46 allowed40 45 0 (level 46 120377031761 23 0) = true := by
  decide +kernel

theorem slope40_lt : (ray 40).2 < 2 ^ 45 := by decide +kernel

/-- Exact DirectImages contacts of direct root 40: a sub-progression `(ray i)(u + m w)` of any
    listed DirectImages ray, with slope `2^e 3^j` at most the root's slope, has an endpoint
    (lower or `9f - 1`) normalizing to one of the root's two endpoint labels only if
    (i, u, m) = (30, 0, 1) ∨ (i, u, m) = (40, 0, 1). -/
theorem root40_contacts (i u m e j : ℕ) (hi : i < 44) (hs : (ray i).2 * m = 2 ^ e * 3 ^ j)
    (hS : 2 ^ e * 3 ^ j ≤ (ray 40).2)
    (hn : norm ((ray i).1 + (ray i).2 * u, 2 ^ e * 3 ^ j) e = (40125677255, 3 ^ 22) ∨
      norm (9 * ((ray i).1 + (ray i).2 * u) - 1, 9 * (2 ^ e * 3 ^ j)) e = (40125677255, 3 ^ 22) ∨
      norm ((ray i).1 + (ray i).2 * u, 2 ^ e * 3 ^ j) e = (120377031761, 3 ^ 23) ∨
      norm (9 * ((ray i).1 + (ray i).2 * u) - 1, 9 * (2 ^ e * 3 ^ j)) e = (120377031761, 3 ^ 23)) :
    (i, u, m) ∈ allowed40 := by
  rcases hn with h | h | h | h
  · exact contact check40_lo slope40_lt i u m e j hi hs hS (Or.inl h)
  · exact contact check40_lo slope40_lt i u m e j hi hs hS (Or.inr h)
  · exact contact check40_hi slope40_lt i u m e j hi hs hS (Or.inl h)
  · exact contact check40_hi slope40_lt i u m e j hi hs hS (Or.inr h)

#print axioms root40_contacts
end CollatzConjecture.DirectRootLabels
