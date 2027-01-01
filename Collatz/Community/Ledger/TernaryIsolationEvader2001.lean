import Collatz.Community.Ledger.TernaryIsolationAllReps

/-! `evader_2001`: the parameter k = 2001 evades every canonical ternary ball walk,
at every depth d, by isolation at each truncation 2001 % 3^d ∈ {0, 3, 57, 543, 2001}.
Part lean-6384e5c8e148 (checker and plan by @michaelcole, n-61f48084f6). -/

namespace CollatzConjecture.TernaryIsolationEvader2001
open TernaryIsolationAllReps

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evader_2001 : ∀ d, ¬ TernaryAffineIsolation.hasWalk d 2001 := by
  intro d
  apply no_hasWalk_of_isolated
  rcases (show d < 7 ∨ 7 ≤ d by omega) with h | h
  · interval_cases d <;> exact isolated_of_check 1000 _ (by decide +kernel)
  · have e : 2001 % 3^d = 2001 :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le (by norm_num : 2001 < 3^7)
        (Nat.pow_le_pow_right (by norm_num) h))
    rw [e]
    exact isolated_of_check 1000 _ (by decide +kernel)

#print axioms evader_2001
end CollatzConjecture.TernaryIsolationEvader2001
