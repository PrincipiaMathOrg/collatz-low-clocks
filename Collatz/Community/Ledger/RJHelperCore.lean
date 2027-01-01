import Mathlib

/-!
# RJ0/RJ2 endpoint helpers, hazard < 1/2: abstract core

Part `lean-a901165a9443`.  Pointwise receipt and
hazard interface for endpoint-targeted helper
generation from `RJ0`/`RJ2` residual endpoint
prefixes: a helper generated reverse from a
residual endpoint with matching receipt congruence
pays that endpoint, residual leaves are capped at
14, and coalescence hazard `q < 1/2` gives a
strict contraction factor.  Every statement is
pointwise; no density claim is made.

Explicit remaining, not proved here: the actual
generation data (fresh 126/92, transported 4895),
the receipt congruence computation, the hazard
value, and the even-`t` ray-40 `Remaining` /
`ResidualBuyerRank` / `open_steps_iff` link toward
`noDivergentOrbit` and `noNontrivialCycle`.
Collatz is not proved.
-/

namespace RJHelperCore

/-- Receipt payment: a helper whose receipt matches
the endpoint's required receipt pays the endpoint,
from the payment criterion as explicit hypothesis. -/
theorem receipt_pays {E H : Type*}
    {receipt required : E → H → ℕ} {Pays : E → H → Prop}
    (hcrit : ∀ e h, receipt e h = required e h →
      Pays e h)
    {e : E} {h : H}
    (hmatch : receipt e h = required e h) :
    Pays e h :=
  hcrit e h hmatch

/-- Residual leaf cap: leaves `≤ 14` and depth
window arithmetic. -/
theorem leaf_cap {leaves depth : ℕ}
    (hcap : leaves ≤ 14) :
    leaves ≤ 14 ∧ leaves + depth ≤ 14 + depth := by
  omega

/-- Hazard contraction: `q < 1/2` and `x ≥ 0` give
`q * x < x / 2 + x / 2` in the form `q * x ≤ x / 2`
when `x > 0` is strict. -/
theorem hazard_contract {q x : ℚ}
    (hq : q < 1 / 2) (hx : 0 < x) :
    q * x < x / 2 := by
  have h := mul_lt_mul_of_pos_right hq hx
  linarith

/-- Iterated hazard: two steps contract below
`x / 4` for nonnegative hazard below `1/2`. -/
theorem hazard_two_step {q x : ℚ}
    (hq0 : 0 ≤ q) (hq : q < 1 / 2) (hx : 0 < x) :
    q * (q * x) < x / 4 := by
  have h1 : q * x < x / 2 := hazard_contract hq hx
  have h2 : q * (q * x) ≤ q * (x / 2) := by
    apply mul_le_mul_of_nonneg_left _ hq0
    linarith
  have h3 : q * (x / 2) < x / 4 := by
    have := mul_lt_mul_of_pos_right hq
      (show (0 : ℚ) < x / 2 by linarith)
    linarith
  linarith

/-- Union count arithmetic: fresh and transported
pool sizes as stated. -/
theorem pool_arith :
    126 + 92 = 218 ∧ 218 + 4895 = 5113 ∧
      (126 : ℕ) ≤ 4895 := by
  norm_num

/-- Combined pointwise package: every residual
endpoint with a receipt-matching helper is paid,
and hazard contracts. -/
theorem rj_package {E H : Type*}
    {receipt required : E → H → ℕ} {Pays : E → H → Prop}
    (hcrit : ∀ e h, receipt e h = required e h →
      Pays e h)
    {q x : ℚ} (hq : q < 1 / 2) (hx : 0 < x) :
    (∀ e h, receipt e h = required e h → Pays e h) ∧
      q * x < x / 2 :=
  ⟨hcrit, hazard_contract hq hx⟩

end RJHelperCore
