import Mathlib.Tactic

/-!
# Branch helper dyadic template gap

Source: note `n-fe2457059e`. Unique branch helper
`c = (17935 + 19683v)/16`, `rho' = D - 4`, `c ≡ 1 (mod 9)`,
price old, upper exact at `D = 10..16`; lower gap
`-8 / 3^(D+4) ≠ 0`, so `R_d` does not vanish and a
chain/deeper template is needed. Integrality forces
`v ≡ 11 (mod 16)`, giving `c = 14653 + 19683t`.
-/

namespace CollatzConjecture.BranchHelperDyadicGap

/-- Integrality condition for the dyadic template. -/
theorem integrality_iff (v : ℕ) :
    (17935 + 19683 * v) % 16 = 0 ↔ v % 16 = 11 := by
  have h : (17935 + 19683 * v) % 16 = (15 + 3 * (v % 16)) % 16 := by
    omega
  rw [h]
  constructor <;> intro hv <;> omega

/-- Helper form on the integrality class. -/
theorem helper_form (t : ℕ) :
    (17935 + 19683 * (11 + 16 * t)) / 16 = 14653 + 19683 * t := by
  have h : 17935 + 19683 * (11 + 16 * t) =
      16 * (14653 + 19683 * t) := by ring
  rw [h]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- Helper is `1 mod 9`. -/
theorem helper_mod9 (t : ℕ) :
    (14653 + 19683 * t) % 9 = 1 := by
  have h : 19683 * t = 9 * (2187 * t) := by ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Lower gap is nonzero at every depth. -/
theorem lower_gap_ne_zero (D : ℕ) :
    (-8 : ℚ) / 3 ^ (D + 4) ≠ 0 := by
  have h : (3 : ℚ) ^ (D + 4) ≠ 0 := by positivity
  exact div_ne_zero (by norm_num) h

/-- Upper exactness at `D = 10..16` does not close the lower
gap: if a payment required both upper exactness and vanishing
lower gap, it is impossible. -/
theorem no_closure_of_gap {D : ℕ} {Payment : Prop}
    (h : Payment → (-8 : ℚ) / 3 ^ (D + 4) = 0) :
    ¬ Payment :=
  fun hp => lower_gap_ne_zero D (h hp)

/-- Depth range arithmetic. -/
theorem depth_range : 10 - 4 = 6 ∧ 16 - 4 = 12 ∧
    19683 = 3 ^ 9 ∧ 14653 % 9 = 1 := by norm_num

end CollatzConjecture.BranchHelperDyadicGap
