import Mathlib
import Collatz.Community.Ledger.BjDefinitions
import Collatz.Community.Ledger.BjTail
import Collatz.Community.Ledger.BjFixedZero

namespace BjAssembly

open BjDefinitions

/-- Tail bound plus every root dropping below itself gives
`B_j = o(4^j)` in eventual epsilon form. -/
theorem B_small_of_tail_and_drop (hT : BjTail.TailBound)
    (hdrop : ∀ m : ℕ, 1 < m → ∃ t : ℕ, 1 ≤ t ∧ shortcut^[t] m < m) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j → (B j : ℝ) ≤ ε * 4 ^ j := by
  apply BjTail.B_small_of_tail_and_fixed hT
  intro R ε hε
  obtain ⟨J, hJ⟩ := BjFixedZero.fixedB_eventually_zero
    (R := R) (fun m hm _ => hdrop m hm)
  refine ⟨J, fun j hj => ?_⟩
  rw [hJ j hj]
  simp [hε.le]

end BjAssembly
