import Mathlib

namespace TwoDonorBridgeOrder

/-- The literal affine rows in `q`. -/
def X (q : ℕ) : ℕ := 129242395 + 301989888 * q
def Y (q : ℕ) : ℕ := 109048267 + 254803968 * q
def N (q : ℕ) : ℕ := 131005696 + 306110016 * q

/-- `N` agrees with `256 + 288 * k` for `k = 454880 + 1062882 * q`,
exact arithmetic. -/
theorem N_eq (q : ℕ) :
    N q = 256 + 288 * (454880 + 1062882 * q) := by
  unfold N; ring

/-- Strict ordering `0 < Y q < X q < N q` for every `q`: the
old-weight fee comparison range left open after the landed class
theorem. -/
theorem order_all (q : ℕ) : 0 < Y q ∧ Y q < X q ∧ X q < N q := by
  unfold X Y N
  omega

/-- Exact gaps: `X - Y` and `N - X` as affine functions of `q`. -/
theorem gaps (q : ℕ) :
    X q - Y q = 20194128 + 47185920 * q ∧
    N q - X q = 1763301 + 4120128 * q := by
  unfold X Y N
  constructor <;> omega

/-- The three contact targets in affine form: `N/16 - 1` and
`N/8 - 1` are exact affine rows (divisibility checked by the
coefficients). -/
theorem targets (q : ℕ) :
    N q = 16 * (8187856 + 19131876 * q) ∧
    N q = 8 * (16375712 + 38263752 * q) := by
  unfold N
  constructor <;> ring

/-- Fee form: if the old-weight fee of a donor below `N` is at most
its value (hypothesis), both donors are fee-bounded by `N`. Actual
fee certification at the callers remains unproved. -/
theorem fee_bounded {fee : ℕ → ℕ}
    (hfee : ∀ a, fee a ≤ a) (q : ℕ) :
    fee (X q) < N q ∧ fee (Y q) < N q := by
  have h := order_all q
  constructor
  · exact lt_of_le_of_lt (hfee (X q)) h.2.2
  · exact lt_of_le_of_lt (hfee (Y q)) (lt_trans h.2.1 h.2.2)

/-- Conditional package: ordering plus fee bound under the fee
hypothesis. The three `T` contact equalities are in the landed
class theorem, not reproved here. -/
theorem bridge_package {fee : ℕ → ℕ}
    (hfee : ∀ a, fee a ≤ a) (q : ℕ) :
    (0 < Y q ∧ Y q < X q ∧ X q < N q) ∧ fee (X q) < N q :=
  ⟨order_all q, (fee_bounded hfee q).1⟩

end TwoDonorBridgeOrder
