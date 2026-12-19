-- Direct roots 29/40: exact DirectImages contacts with the root endpoint labels
-- (part lean-22a5e203e42d, from n-4d62f6f1e9 / think-fcf73c07ab92).  Exact
-- reverse enumeration over RayComponentCore.norm, as in V217UpperSmallHelpers.
-- New mathematics: computation (findings note of this part).  No callback discharged.
import Collatz.Community.Ledger.DirectRootLabelsCore

namespace CollatzConjecture.DirectRootLabels
open RayComponentCore (Label advance norm)
open V217UpperSmallHelpers (level)

/-- Endpoint labels of direct root 29: lower arm and upper (`9B - 1`) arm. -/
theorem root29_arms :
    norm ((ray 29).1, (ray 29).2) 24 = (1426592066453, 3 ^ 25) ∧
    norm (9 * (ray 29).1 - 1, 9 * (ray 29).2) 24 = (1956916415, 3 ^ 19) := by
  decide +kernel

theorem root29_slope : (ray 29).2 = 2 ^ 24 * 3 ^ 11 := by decide +kernel

def allowed29 : List (ℕ × ℕ × ℕ) := [(29, 0, 1)]

set_option maxHeartbeats 16000000 in
theorem check29_lo : scan (ray 29).2 43 allowed29 42 0 (level 43 1426592066453 25 0) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem check29_hi : scan (ray 29).2 43 allowed29 42 0 (level 43 1956916415 19 0) = true := by
  decide +kernel

theorem slope29_lt : (ray 29).2 < 2 ^ 42 := by decide +kernel

/-- Exact DirectImages contacts of direct root 29: a sub-progression `(ray i)(u + m w)` of any
    listed DirectImages ray, with slope `2^e 3^j` at most the root's slope, has an endpoint
    (lower or `9f - 1`) normalizing to one of the root's two endpoint labels only if
    (i, u, m) = (29, 0, 1). -/
theorem root29_contacts (i u m e j : ℕ) (hi : i < 44) (hs : (ray i).2 * m = 2 ^ e * 3 ^ j)
    (hS : 2 ^ e * 3 ^ j ≤ (ray 29).2)
    (hn : norm ((ray i).1 + (ray i).2 * u, 2 ^ e * 3 ^ j) e = (1426592066453, 3 ^ 25) ∨
      norm (9 * ((ray i).1 + (ray i).2 * u) - 1, 9 * (2 ^ e * 3 ^ j)) e = (1426592066453, 3 ^ 25) ∨
      norm ((ray i).1 + (ray i).2 * u, 2 ^ e * 3 ^ j) e = (1956916415, 3 ^ 19) ∨
      norm (9 * ((ray i).1 + (ray i).2 * u) - 1, 9 * (2 ^ e * 3 ^ j)) e = (1956916415, 3 ^ 19)) :
    (i, u, m) ∈ allowed29 := by
  rcases hn with h | h | h | h
  · exact contact check29_lo slope29_lt i u m e j hi hs hS (Or.inl h)
  · exact contact check29_lo slope29_lt i u m e j hi hs hS (Or.inr h)
  · exact contact check29_hi slope29_lt i u m e j hi hs hS (Or.inl h)
  · exact contact check29_hi slope29_lt i u m e j hi hs hS (Or.inr h)

#print axioms root29_contacts
end CollatzConjecture.DirectRootLabels
