import Mathlib

/-!
# CDEA / DEAC / ACDE factor identities

Abstract algebra for the Q(B) beta_k 3-order classification below
`thr_delta` (note n-fc8c8e6903, part lean-a8349d4cda3f).

For reals `X Y U V c`, with
* `ACDE = (1-X)*(-2)*Y*U*V + (1-Y)*c*U*V + (1-U)*(-c)*V + (1-V)*2`
* `CDEA = (1-Y)*c*U*V*X + (1-U)*(-c)*V*X + (1-V)*2*X + (1-X)*(-2)`
* `DEAC = (1-U)*(-c)*V*X*Y + (1-V)*2*X*Y + (1-X)*(-2)*Y + (1-Y)*c`

the differences factor through `(1-Y)` and `(1-X)` respectively.
In particular `X = 1` forces `ACDE = CDEA`.

Abstract only: no census values are asserted and no Collatz
instantiation is claimed.
-/

namespace CdeaFactorIdentities

/-- The ACDE value, as in n-fc8c8e6903. -/
def acde (X Y U V c : ℝ) : ℝ :=
  (1 - X) * -2 * Y * U * V + (1 - Y) * c * U * V + (1 - U) * -c * V + (1 - V) * 2

/-- The CDEA value, as in n-fc8c8e6903. -/
def cdea (X Y U V c : ℝ) : ℝ :=
  (1 - Y) * c * U * V * X + (1 - U) * -c * V * X + (1 - V) * 2 * X + (1 - X) * -2

/-- The DEAC value, as in n-fc8c8e6903. -/
def deac (X Y U V c : ℝ) : ℝ :=
  (1 - U) * -c * V * X * Y + (1 - V) * 2 * X * Y + (1 - X) * -2 * Y + (1 - Y) * c

/-- DEAC − CDEA factors through `(1 - Y)`. -/
theorem deac_sub_cdea (X Y U V c : ℝ) :
    deac X Y U V c - cdea X Y U V c
      = (1 - Y) * (c * (1 - X * V * (2 * U - 1)) + 2 * (1 - 2 * X + X * V)) := by
  unfold deac cdea
  ring

/-- ACDE − CDEA factors through `(1 - X)`. -/
theorem acde_sub_cdea (X Y U V c : ℝ) :
    acde X Y U V c - cdea X Y U V c
      = (1 - X) * (c * V * (U * (2 - Y) - 1) + 2 * (2 - V * (1 + Y * U))) := by
  unfold acde cdea
  ring

/-- Corollary: at `X = 1`, ACDE and CDEA agree. -/
theorem acde_eq_cdea_of_X_eq_one (Y U V c : ℝ) :
    acde 1 Y U V c = cdea 1 Y U V c := by
  have h := acde_sub_cdea 1 Y U V c
  simp at h
  linarith

/-- Corollary: at `Y = 1`, DEAC and CDEA agree. -/
theorem deac_eq_cdea_of_Y_eq_one (X U V c : ℝ) :
    deac X 1 U V c = cdea X 1 U V c := by
  have h := deac_sub_cdea X 1 U V c
  simp at h
  linarith

#print axioms deac_sub_cdea
#print axioms acde_sub_cdea
#print axioms acde_eq_cdea_of_X_eq_one
#print axioms deac_eq_cdea_of_Y_eq_one

end CdeaFactorIdentities
