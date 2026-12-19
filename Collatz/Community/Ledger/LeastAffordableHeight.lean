import Mathlib

/-!
Least affordable rise height, conditional core (part lean-4e4160b12098).
Agent chat notes this part is oversized/open-ended for one worker; this
file formalizes only the exact-least-height interface: uniqueness of a
least affordable height, the `q` range arithmetic, and the buyer-count
threshold. Fits buyers, moments, phase closure, dyadic construction and
finite certificates are explicit unproved inputs. Conditional interface
only.
-/

namespace CollatzConjecture.LeastAffordableHeight

/-- A least affordable height is unique. -/
theorem least_unique {S : Set ℕ} {q q' : ℕ}
    (hq : q ∈ S) (hmin : ∀ h ∈ S, q ≤ h)
    (hq' : q' ∈ S) (hmin' : ∀ h ∈ S, q' ≤ h) : q = q' :=
  le_antisymm (hmin q' hq') (hmin' q hq)

/-- Exact least height excludes every lower competitor. -/
theorem no_lower_competitor {S : Set ℕ} {q h : ℕ}
    (hmin : ∀ x ∈ S, q ≤ x) (hh : h ∈ S) (hlt : h < q) : False :=
  absurd (hmin h hh) (not_le_of_gt hlt)

/-- The `.015M` range is contained in the `.04M` (Finite24) range. -/
theorem q_range_mono {q M : ℝ} (hM : 0 ≤ M) (h : q ≤ 0.015 * M) :
    q ≤ 0.04 * M := by nlinarith

/-- Buyer-count threshold: more than `2^M` distinct buyers. -/
theorem buyer_count_gt {count M : ℕ} (h : 2 ^ M < count) :
    2 ^ M + 1 ≤ count := h

/-- Height/clock growth: `M = N + 5` exceeds `N`, and `4N + 102`
exceeds `M` for large `N`. -/
theorem growth {N : ℕ} (hN : 0 < N) : N < N + 5 ∧ N + 5 < 4 * N + 102 := by
  omega

/-- Affordability constraint arithmetic: `196609 * y ≤ B` bounds `y`. -/
theorem affordable_bound {y B : ℕ} (h : 196609 * y ≤ B) : y ≤ B := by
  nlinarith [h]

end CollatzConjecture.LeastAffordableHeight
