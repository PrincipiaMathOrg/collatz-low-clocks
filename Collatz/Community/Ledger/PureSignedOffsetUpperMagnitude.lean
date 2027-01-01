import Collatz.Community.Ledger.PureSignedOffsetBudget

namespace CollatzConjecture.PureSignedOffsetUpperMagnitude
open Function ScaledSignedPeriodicPump PureSignedOffsetShape PureSignedOffsetBudget

private theorem magnitudeStep (x : ℤ) :
    2 * -(step 1 x) ≤ (3:ℤ)^(if x%2=0 then 0 else 1) * -x := by
  by_cases even : x%2=0
  · simp only [step, even, if_true, pow_zero, one_mul]
    omega
  · simp only [step, even, if_false, pow_one]
    omega

/-- A negative signed preparation is bounded above by the product
of its odd-step multipliers divided by the full dyadic denominator. -/
theorem magnitude (n : ℕ) (x : ℤ) :
    (2:ℤ)^n * -((step 1)^[n] x) ≤ 3^(n-evenClocks n x) * -x := by
  induction n generalizing x with
  | zero => simp [evenClocks]
  | succ n ih =>
    let isOdd : ℕ := if x%2=0 then 0 else 1
    have evens := evens_le n (step 1 x)
    have odds : n+1-evenClocks (n+1) x = (n-evenClocks n (step 1 x))+isOdd := by
      unfold isOdd
      by_cases even : x%2=0 <;> simp only [evenClocks, even, if_true, if_false] <;> omega
    rw [iterate_succ_apply, odds, pow_add]
    calc
      _ = 2*((2:ℤ)^n * -((step 1)^[n] (step 1 x))) := by
        rw [pow_succ]
        ring
      _ ≤ 2*(3^(n-evenClocks n (step 1 x)) * -(step 1 x)) :=
        mul_le_mul_of_nonneg_left (ih (step 1 x)) (by decide)
      _ = 3^(n-evenClocks n (step 1 x))*(2 * -(step 1 x)) := by ring
      _ ≤ 3^(n-evenClocks n (step 1 x))*((3:ℤ)^isOdd * -x) :=
        mul_le_mul_of_nonneg_left (magnitudeStep x) (by positivity)
      _ = _ := by ring

#print axioms magnitude

end CollatzConjecture.PureSignedOffsetUpperMagnitude
