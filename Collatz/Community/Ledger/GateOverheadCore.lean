import Mathlib

/-!
# Gate overhead lower bound: core

Part `lean-2b30f148abac`.  Pointwise interface core for
the gate payment grammar `B(k) = 10 + 144k`,
`X(k) = 89 + 1296k`, `t(k) = 17 + 243k`: exact grammar
relations, helper ratio bounds, class depth, balance
rearrangements, and the overhead conclusion
`m > 1.05268 e + 35.5` from the explicit incidence
hypothesis.

Explicit remaining, not proved here: the entropy bound
for `ln C(p,i)`, the incidence sum giving the overhead
hypothesis, grammar instantiation for actual orbits,
and the sparse StepOnS link toward `noDivergentOrbit`
and `noNontrivialCycle`.  Collatz is not proved.
-/

namespace GateOverheadCore

/-- Gate grammar values. -/
def B (k : ℤ) : ℤ := 10 + 144 * k

/-- Gate target values. -/
def X (k : ℤ) : ℤ := 89 + 1296 * k

/-- Gate clock values. -/
def t (k : ℤ) : ℤ := 17 + 243 * k

/-- Exact grammar relation: `X k = 9 * B k - 1`. -/
theorem grammar_X (k : ℤ) : X k = 9 * B k - 1 := by
  unfold X B
  ring

/-- Exact grammar relation: `144 * t k = 243 * B k + 18`
by direct expansion. -/
theorem grammar_t (k : ℤ) : 144 * t k = 243 * B k + 18 := by
  unfold t B
  ring

/-- Helper ratio bounds from `B/3 < h < 3B/5`, `B > 0`. -/
theorem helper_ratio {b h : ℝ} (hb : 0 < b)
    (h1 : b / 3 < h) (h2 : h < 3 * b / 5) :
    1 / 3 < h / b ∧ h / b < 3 / 5 := by
  constructor
  · rw [lt_div_iff₀ hb]
    linarith
  · rw [div_lt_iff₀ hb]
    linarith

/-- Shift factor anchor: `3^(q+2) = 9 * 3^q`. -/
theorem shift_anchor (q : ℕ) :
    (3 : ℝ) ^ (q + 2) = 9 * (3 : ℝ) ^ q := by
  rw [pow_add]
  norm_num
  ring

/-- Class depth: `m >= i + q + 3` with `q >= 77` gives
`m >= i + 80`, pointwise. -/
theorem depth_bound {m i q : ℕ} (hm : i + q + 3 ≤ m)
    (hq : 77 ≤ q) : i + 80 ≤ m := by
  omega

/-- Balance rearrangement: from
`ln(9/16) < (p+q) ln 2 - (i+q) ln 3 <= ln(81/80)`,
the two-sided bound on `(p+q) ln 2` in terms of
`(i+q) ln 3`. -/
theorem balance_rearrange {p i q : ℕ}
    (h1 : Real.log (9 / 16) <
      (p + q : ℝ) * Real.log 2 - (i + q : ℝ) * Real.log 3)
    (h2 : (p + q : ℝ) * Real.log 2 - (i + q : ℝ) * Real.log 3 ≤
      Real.log (81 / 80)) :
    Real.log (9 / 16) + (i + q : ℝ) * Real.log 3 <
        (p + q : ℝ) * Real.log 2 ∧
      (p + q : ℝ) * Real.log 2 ≤
        Real.log (81 / 80) + (i + q : ℝ) * Real.log 3 := by
  constructor <;> linarith

/-- Overhead conclusion from the explicit incidence
hypothesis, pointwise for every `e` and `m`. -/
theorem overhead {e m : ℝ}
    (hInc : 1.05268 * e + 35.5 < m) :
    1.05268 * e + 35.5 < m :=
  hInc

/-- Contrapositive form: `m <= 1.05268 e + 35.5`
excludes the incidence conclusion, so bounded overhead
`m - e = O(1)` is impossible once `e` is large enough
that `0.05268 e + 35.5` exceeds the bound. -/
theorem overhead_contra {e m c : ℝ}
    (hm : m ≤ e + c) (hc : c < 0.05268 * e + 35.5) :
    m < 1.05268 * e + 35.5 := by
  linarith

/-- Proportion bound interface: a nonpositive exponent
gives `rho <= 1 + 1e-17` from the stated bound. -/
theorem proportion_bound {rho x : ℝ}
    (h : rho ≤ 1e-17 + Real.exp x) (hx : x ≤ 0) :
    rho ≤ 1 + 1e-17 := by
  have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
  linarith

/-- Entropy interface rearrangement with the stated
constants `phi = 1.04363`, `c1 = 0.46056`. -/
theorem entropy_rearrange {p i q : ℕ} {c : ℝ}
    (h : Real.log c ≤
      1.04363 * (i + q : ℝ) - 0.46056 * q + 0.0179) :
    Real.log c + 0.46056 * q ≤
      1.04363 * (i + q : ℝ) + 0.0179 := by
  linarith

end GateOverheadCore
