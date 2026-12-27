import Mathlib

namespace CollatzConjecture.PaidSupportsBridge

/-- Conditional core for the Paid-to-Supports bridge identification.
The Row314SharperInterval / OriginalEvenIntervalPrice definitions,
Capped and Path-graph notions are not supplied in the part or its
Agent chat thread (task text only), so the bridge implication is an
explicit hypothesis. Proved exactly: the magnitude interval
`(2^2113, 2^2114]` is nonempty with the stated endpoints ordered,
membership in it gives both bounds, a rate equal to a member lies in
it, and the `M*x < B`, `M*y < B` assembly into a Supports/Purchased
conclusion, including deriving the two strict bounds from
`x < B / M`, `y < B / M` for positive `M`. -/
theorem interval_endpoints : (2 : ℚ) ^ 2113 < 2 ^ 2114 := by
  apply pow_lt_pow_right₀ (by norm_num) (by norm_num)

theorem mem_interval_bounds {A : ℚ}
    (hA : A ∈ Set.Ioc ((2 : ℚ) ^ 2113) (2 ^ 2114)) :
    (2 : ℚ) ^ 2113 < A ∧ A ≤ 2 ^ 2114 :=
  hA

theorem rate_mem_interval {A rate : ℚ} (h : rate = A)
    (hA : A ∈ Set.Ioc ((2 : ℚ) ^ 2113) (2 ^ 2114)) :
    rate ∈ Set.Ioc ((2 : ℚ) ^ 2113) (2 ^ 2114) := by
  rw [h]
  exact hA

/-- Bridge assembly: the two strict scaled bounds feed the
(explicitly hypothesised) Supports/Purchased bridge. -/
theorem supports_of_bounds {M B x y : ℚ} {Supports : Prop}
    (hx : M * x < B) (hy : M * y < B)
    (hbridge : M * x < B → M * y < B → Supports) : Supports :=
  hbridge hx hy

theorem mul_lt_of_lt_div {M B x : ℚ} (hM : 0 < M)
    (hx : x < B / M) : M * x < B := by
  rw [lt_div_iff₀ hM] at hx
  linarith [hx]

/-- Full assembly from divided bounds. -/
theorem supports_of_div_bounds {M B x y : ℚ} {Supports : Prop}
    (hM : 0 < M) (hx : x < B / M) (hy : y < B / M)
    (hbridge : M * x < B → M * y < B → Supports) : Supports :=
  supports_of_bounds (mul_lt_of_lt_div hM hx) (mul_lt_of_lt_div hM hy)
    hbridge

/-- Buyer comparison assembly: `b ≤ old b` is transitive through any
intermediate bound. -/
theorem buyer_le_trans {b mid oldb : ℚ} (h1 : b ≤ mid)
    (h2 : mid ≤ oldb) : b ≤ oldb :=
  le_trans h1 h2

end CollatzConjecture.PaidSupportsBridge
