import Mathlib

/-!
# Arbitrary-centre reduction: unequal-slope core, slice 2

Part `lean-1bdc31e94ffe`, staged remainder after
`ArbitraryCentreExcessCore` landed (note `n-7eac5c0206`).

Unequal-slope determination at interface level: an affine
equality `a * U + b = c * U + d` with `a ≠ c` determines
`U = (d - b) / (a - c)`, so it cannot hold for two distinct
`U`, and cannot hold beyond any bound exceeding that value;
equal slopes force equal intercepts.  Transient-versus-excess:
a transient term below the excess leaves a positive margin,
and scaling the transient down preserves the margin.

Explicit remaining, not proved here: affine-label seven-shell
instantiation, transient constants, identification of
`beta`/`c'`/`A`/clocks with note `n-f3b8f89f73`, and callback
composition `lean-5e87057a20e0` toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreSlopeCore

/-- Unequal slopes determine `U`. -/
theorem unequal_slope_determines {a b c d U : ℚ} (hac : a ≠ c)
    (h : a * U + b = c * U + d) :
    U = (d - b) / (a - c) := by
  field_simp
  linarith

/-- Unequal-slope equality cannot hold at two distinct points. -/
theorem unequal_slope_unique {a b c d U V : ℚ} (hac : a ≠ c)
    (hU : a * U + b = c * U + d)
    (hV : a * V + b = c * V + d) : U = V := by
  rw [unequal_slope_determines hac hU,
    unequal_slope_determines hac hV]

/-- Unequal-slope equality fails beyond the determined value:
the `U > U0` exclusion shape. -/
theorem unequal_slope_excluded_beyond {a b c d U U0 : ℚ}
    (hac : a ≠ c) (hU0 : (d - b) / (a - c) ≤ U0)
    (hU : U0 < U) :
    a * U + b ≠ c * U + d := by
  intro h
  have := unequal_slope_determines hac h
  linarith

/-- Equal slopes in an affine equality force equal intercepts. -/
theorem equal_slope_intercept {a b d U : ℚ}
    (h : a * U + b = a * U + d) : b = d := by linarith

/-- Transient below excess leaves positive margin. -/
theorem margin_pos {excess transient : ℚ}
    (h : transient < excess) : 0 < excess - transient := by
  linarith

/-- Scaling a nonnegative transient down preserves margin. -/
theorem margin_mono_scale {excess transient q : ℚ}
    (ht : 0 ≤ transient) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : transient < excess) :
    q * transient < excess := by
  have h1 : q * transient ≤ transient := by
    nlinarith [ht, hq0, hq1]
  linarith

/-- Package: beyond the slope-determined bound, only the
equal-slope case can occur. -/
theorem beyond_bound_equal_slope {a b c d U U0 : ℚ}
    (hU0 : (d - b) / (a - c) ≤ U0) (hU : U0 < U)
    (h : a * U + b = c * U + d) : a = c := by
  by_contra hac
  exact unequal_slope_excluded_beyond hac hU0 hU h

end ArbitraryCentreSlopeCore
