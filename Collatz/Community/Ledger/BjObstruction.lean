import Mathlib
import Collatz.Community.Ledger.BjDefinitions
import Collatz.Community.Ledger.BjLowerBound

namespace BjObstruction

open BjDefinitions

/-- A cofinal lower-density pair obstructs eventual `B_j = o(4^j)`. -/
theorem not_B_small_of_lower_density {c : ℝ} (hc : 0 < c)
    (h : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ m e : ℕ, (m, e) ∈ pairs j ∧
      c * 2 ^ j ≤ U j m e ∧ c * 2 ^ j ≤ V j m e) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j → (B j : ℝ) ≤ ε * 4 ^ j := by
  intro hsmall
  obtain ⟨J, hJ⟩ := hsmall (c ^ 2 / 2) (by positivity)
  obtain ⟨j, hjJ, m, e, hx, hU, hV⟩ := h J
  have hlb := (BjLowerBound.lower_bound_of_pair hc.le hx hU hV).2
  have hup := hJ j hjJ
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  nlinarith [hlb, hup, h4, sq_pos_of_pos hc]

end BjObstruction
