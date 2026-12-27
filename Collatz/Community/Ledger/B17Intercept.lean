import Mathlib

/-!
# B17 230 intercept guarantee (abstract)

Source: delegate `lean-2440a680d75a`, paper
`n-55ef5260fd` (block=0: both-best = both-hit).
Arm form `a(w) = u + v*w`, `B(w) = Bw + Nw*w`,
`R = C*v/Nw`. The gap
`4*B(w) - C*a(w) = (4*Bw - C*u) + (4*Nw - C*v)*w`
is affine in `w`; if `R < 4` (i.e. `C*v < 4*Nw`,
`Nw > 0`) its slope is positive, so on `w >= 230`
the sharp sufficient condition is positivity at
`w = 230`. The pure ratio condition `u/v <= Bw/Nw`
also suffices but is not necessary: at `j = 0`
arm1, `A/M > Bw/Nw` exactly
(`A = 1442098`, `M = 4478976`, `Bw = 3111415570`,
`Nw = 9663676416`, cross difference positive,
checked in the mirror).

Not proved: that the sharp condition holds on the
actual hit prefixes, block=0, coverage/discharge,
MarkedRows i=16, Collatz.
Mirror: `audit/verify_lean_f_b17_intercept.py`
ALL PASS. No axioms beyond the standard ones.
-/

namespace CollatzConjecture.B17Intercept

/-- Gap identity: `4*B(w) - C*a(w)` is affine in `w`. -/
theorem gap_eq (C u v Bw Nw w : ℚ) :
    4 * (Bw + Nw * w) - C * (u + v * w)
      = (4 * Bw - C * u) + (4 * Nw - C * v) * w := by
  ring

/-- Sharp intercept guarantee: `R < 4` plus positivity
of the gap at `w = 230` gives `C*a(w) < 4*B(w)` for
all `w >= 230`. -/
theorem intercept_of_gap230 {C u v Bw Nw w : ℚ}
    (hR : C * v < 4 * Nw) (hw : 230 ≤ w)
    (h230 : 0 < (4 * Bw - C * u) + (4 * Nw - C * v) * 230) :
    C * (u + v * w) < 4 * (Bw + Nw * w) := by
  have hslope : 0 < 4 * Nw - C * v := by linarith
  have hgap : 0 < 4 * (Bw + Nw * w) - C * (u + v * w) := by
    rw [gap_eq]
    nlinarith [mul_le_mul_of_nonneg_left hw (le_of_lt hslope)]
  linarith

/-- `R < 4` form: `C * v / Nw < 4` with `Nw > 0`. -/
theorem intercept_of_R_lt_four {C u v Bw Nw w : ℚ}
    (hNw : 0 < Nw) (hR : C * v / Nw < 4) (hw : 230 ≤ w)
    (h230 : 0 < (4 * Bw - C * u) + (4 * Nw - C * v) * 230) :
    C * (u + v * w) < 4 * (Bw + Nw * w) := by
  apply intercept_of_gap230 _ hw h230
  rw [div_lt_iff₀ hNw] at hR
  linarith

/-- Ratio sufficient condition: `u * Nw <= Bw * v`
(the cross-multiplied `u/v <= Bw/Nw`), `Bw > 0`, plus
`R < 4` gives the intercept bound for all `w >= 0`,
with no threshold condition needed. -/
theorem intercept_of_ratio {C u v Bw Nw w : ℚ}
    (hC : 0 ≤ C) (hv : 0 < v) (hNw : 0 < Nw) (hBw : 0 < Bw)
    (hw : 0 ≤ w)
    (hratio : u * Nw ≤ Bw * v) (hR : C * v < 4 * Nw) :
    C * (u + v * w) < 4 * (Bw + Nw * w) := by
  have h1 : C * u * Nw ≤ C * Bw * v := by
    nlinarith [mul_le_mul_of_nonneg_left hratio hC]
  have h2 : C * Bw * v < 4 * Bw * Nw := by
    nlinarith [mul_lt_mul_of_pos_right hR hBw]
  have hCu : C * u < 4 * Bw := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon (le_of_lt hNw)]
  have hslope : 0 < 4 * Nw - C * v := by linarith
  have hgap : 0 < 4 * (Bw + Nw * w) - C * (u + v * w) := by
    rw [gap_eq]
    nlinarith [mul_nonneg (le_of_lt hslope) hw]
  linarith

/-- Exact constants: the ratio condition fails at
`j = 0` arm1, so the sharp threshold form is the
right one. `A * Nw > M * Bw`. -/
theorem ratio_fails_at_j0 :
    (3111415570 : ℚ) * 4478976 < 1442098 * 9663676416 := by
  norm_num

end CollatzConjecture.B17Intercept
