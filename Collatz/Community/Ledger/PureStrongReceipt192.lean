import Collatz.Community.Ledger.PurePackedSteps

/-!
# Strong pure receipt at t = 192 (explicit clocks)

`receipt_of_test` is `PurePackedSteps.of_test` with the clocks kept explicit:
`receipt t (8m + exponent t) (8n + exponent t)`. At `t = 192` (`m = 4945`, `n = 332`, witnesses
of @kelvinleung on lean-8abb5d78ed30) this gives the lower clock 53044 and upper clock 16140.
-/

namespace CollatzConjecture.PureStrongReceipt192
open Function MixedLateSquare PureCurrentCylinder
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

theorem receipt_of_test (t m n : ℕ) (yes : PurePackedSteps.test t m n = true) :
    receipt t (8 * m + exponent t) (8 * n + exponent t) := by
  unfold PurePackedSteps.test at yes
  obtain ⟨_, _, c, d⟩ := of_decide_eq_true yes
  obtain ⟨l, u⟩ := MixedLateMargins.exit (MixedLateSquare.grade t)
  change shortcutStep^[exponent t] (source t) = _ at l
  change shortcutStep^[exponent t] (9 * source t - 1) = _ at u
  unfold receipt
  rw [iterate_add_apply, iterate_add_apply, l, u, ← PurePackedSteps.steps_eq,
    ← PurePackedSteps.steps_eq]
  exact ⟨c, d⟩

theorem rec192 : receipt 192 (8 * 4945 + exponent 192) (8 * 332 + exponent 192) :=
  receipt_of_test 192 4945 332 (by decide +kernel)

#print axioms rec192

end CollatzConjecture.PureStrongReceipt192
