import Mathlib

/- tao_prop78 sloped boundary, staged abstract core
(part lean-16d110aaf9b6).

Geometry of the sloped-boundary hypothesis: for slope
`3 <= alpha <= 7/2`, intercept `beta`, and scale `K >= 1` with
`K <= (alpha * x + beta - y) / 8`, the point `(x, y)` lies
strictly below the line, indeed `y + 8K <= alpha * x + beta`, so
the covering hypothesis applies to it if it is bad.  Admissible
scales are downward closed, the gap is monotone in `beta` (and in
`alpha` for `x >= 0`), and the line is trapped between the
slope-3 and slope-7/2 lines on each side of `x = 0`.

Obstruction: the covering hypothesis constrains nothing on or
above the line.  Adding an arbitrary bad point on or above the
line to any covered `Bad` preserves the hypothesis, so no
conclusion about above-line bad points can be drawn from it;
the strip hypothesis really is absent, not hidden.

NOT established here: TaoGeom.Blk/Tri, Qrec, the decay bound
`(K:R)^A * Qrec ... <= C`, and any transfer to
noDivergentOrbit / noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.SlopedBoundaryCore

/-- The signed gap from `(x, y)` to the line `alpha * x + beta`. -/
def gap (alpha beta x y : ℝ) : ℝ := alpha * x + beta - y

/-- Admissible scale: `1 <= K` and `K <= gap / 8`. -/
def Admissible (alpha beta x y : ℝ) (K : ℕ) : Prop :=
  1 ≤ K ∧ (K : ℝ) ≤ gap alpha beta x y / 8

theorem admissible_iff (alpha beta x y : ℝ) (K : ℕ) :
    Admissible alpha beta x y K ↔ 1 ≤ K ∧ y + 8 * K ≤ alpha * x + beta := by
  unfold Admissible gap
  constructor
  · rintro ⟨hK, h⟩
    refine ⟨hK, by linarith⟩
  · rintro ⟨hK, h⟩
    refine ⟨hK, by linarith⟩

/-- An admissible point lies strictly below the line, so the
covering hypothesis applies to it. -/
theorem below_line_of_admissible {alpha beta x y : ℝ} {K : ℕ}
    (h : Admissible alpha beta x y K) : y < alpha * x + beta := by
  rw [admissible_iff] at h
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast h.1
  linarith

/-- Admissible scales are downward closed above 1. -/
theorem admissible_of_le {alpha beta x y : ℝ} {K K' : ℕ}
    (h : Admissible alpha beta x y K) (h1 : 1 ≤ K') (hle : K' ≤ K) :
    Admissible alpha beta x y K' := by
  refine ⟨h1, le_trans ?_ h.2⟩
  exact_mod_cast hle

/-- Doubling the scale needs twice the gap. -/
theorem admissible_two_mul_iff (alpha beta x y : ℝ) (K : ℕ) :
    Admissible alpha beta x y (2 * K) ↔
      1 ≤ 2 * K ∧ y + 16 * K ≤ alpha * x + beta := by
  rw [admissible_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
    · have hcast : ((2 * K : ℕ) : ℝ) = 2 * K := by push_cast; ring
      simp only [hcast] at h2 ⊢ <;> linarith

/-- The gap is monotone in the intercept. -/
theorem gap_mono_beta {alpha beta beta' x y : ℝ} (h : beta ≤ beta') :
    gap alpha beta x y ≤ gap alpha beta' x y := by
  unfold gap; linarith

/-- The gap is monotone in the slope for `x >= 0`, antitone for
`x <= 0`. -/
theorem gap_mono_alpha {alpha alpha' beta x y : ℝ}
    (h : alpha ≤ alpha') (hx : 0 ≤ x) :
    gap alpha beta x y ≤ gap alpha' beta x y := by
  unfold gap
  have := mul_le_mul_of_nonneg_right h hx
  linarith

theorem gap_anti_alpha {alpha alpha' beta x y : ℝ}
    (h : alpha ≤ alpha') (hx : x ≤ 0) :
    gap alpha' beta x y ≤ gap alpha beta x y := by
  unfold gap
  have := mul_le_mul_of_nonpos_right h hx
  linarith

/-- For `3 <= alpha <= 7/2` and `x >= 0`, the line is trapped
between the slope-3 and slope-7/2 lines. -/
theorem line_trapped_nonneg {alpha beta x : ℝ}
    (h3 : 3 ≤ alpha) (h7 : alpha ≤ 7 / 2) (hx : 0 ≤ x) :
    3 * x + beta ≤ alpha * x + beta ∧
      alpha * x + beta ≤ 7 / 2 * x + beta := by
  constructor
  · have := mul_le_mul_of_nonneg_right h3 hx; linarith
  · have := mul_le_mul_of_nonneg_right h7 hx; linarith

/-- For `x <= 0` the trapping reverses. -/
theorem line_trapped_nonpos {alpha beta x : ℝ}
    (h3 : 3 ≤ alpha) (h7 : alpha ≤ 7 / 2) (hx : x ≤ 0) :
    7 / 2 * x + beta ≤ alpha * x + beta ∧
      alpha * x + beta ≤ 3 * x + beta := by
  constructor
  · have := mul_le_mul_of_nonpos_right h7 hx; linarith
  · have := mul_le_mul_of_nonpos_right h3 hx; linarith

/-- Covering hypothesis, abstractly: every bad point strictly
below the line lies in some block (block membership abstracted
as `InBlock`). -/
def Covered (Bad : ℤ → ℤ → Prop) (InBlock : ℤ → ℤ → Prop)
    (alpha beta : ℝ) : Prop :=
  ∀ x y : ℤ, Bad x y → (y : ℝ) < alpha * x + beta → InBlock x y

/-- Obstruction: adding an arbitrary bad point on or above the
line preserves coverage.  The hypothesis says nothing about
above-line bad points. -/
theorem covered_add_above_line {Bad : ℤ → ℤ → Prop}
    {InBlock : ℤ → ℤ → Prop} {alpha beta : ℝ}
    (hcov : Covered Bad InBlock alpha beta)
    {x₀ y₀ : ℤ} (habove : alpha * x₀ + beta ≤ y₀) :
    Covered (fun x y => Bad x y ∨ (x = x₀ ∧ y = y₀)) InBlock alpha beta := by
  intro x y hbad hbelow
  rcases hbad with h | ⟨rfl, rfl⟩
  · exact hcov x y h hbelow
  · linarith

/-- Hence coverage alone cannot exclude a bad point above the
line with no block: the constant-false block predicate is
compatible with coverage once all below-line points are good. -/
theorem above_line_unconstrained {alpha beta : ℝ} {x₀ y₀ : ℤ}
    (habove : alpha * x₀ + beta ≤ y₀) :
    Covered (fun x y => x = x₀ ∧ y = y₀) (fun _ _ => False) alpha beta := by
  intro x y hbad hbelow
  rcases hbad with ⟨rfl, rfl⟩
  linarith

end CollatzConjecture.SlopedBoundaryCore
