import Mathlib

/-!
# Phase-joint linearity + lambda oa-cancellation (delegate `lean-0272a79fefe6`)

Source: thinking-c note `n-6c9edb17ce` sec.1 and sec.3.

(1) Phase joint. For `alpha` in `[1/2, 1]` (the application has
`alpha = {4p} = 0.523719` for `p = log_3 2`) and reals
`A2 >= A3`, `B2 >= B3`, the joint cell
`cell t = t*A3*B3 + (alpha-t)*(A3*B2+A2*B3) + (1-2*alpha+t)*A2*B2`
is affine in the phase-joint parameter `t` with slope
`(A2-A3)*(B2-B3) >= 0` (`cell_affine`, `cell_slope_nonneg`), hence
monotone on the Frechet interval `t` in `[2*alpha-1, alpha]`
(`cell_mono`). Endpoint values: `cell alpha = alpha*A3*B3 +
(1-alpha)*A2*B2` (common phase) and `cell (2*alpha-1) =
(2*alpha-1)*A3*B3 + (1-alpha)*(A3*B2+A2*B3)` (anti-common phase).
This is the exact linearity behind quoting the gamma predictor as
a phase range in `t`, not a point value.

(2) Lambda oa-cancellation. For `p` in `(0,1)`, `r = p/(1-p)` and
`oa, oh` in `{0,1,2,3,4}`, the leaf weight
`p^oa * (1-p)^(4-oa) * r^(oh-oa)` equals `(1-p)^4 * r^oh`: `oa`
cancels exactly (`lambda_oa_cancellation`). The exponent `oh-oa`
is an INTEGER power (`zpow`), matching the source leaf exponent
`min(g+oh-oa,0) - min(g,0)`; with natural subtraction the identity
is false when `oh < oa`. The two leaf regimes of the source are
`leafWeight_eq_of_nonpos` (when `g <= 0` and `g+oh-oa <= 0`, the
weight is `(1-p)^4 * r^oh`, oa-free) and `leafWeight_eq_of_nonneg`
(when `g >= 0` and `g+oh-oa >= 0`, the weight is the oa-only
`p^oa * (1-p)^(4-oa)`).

Not claimed: any census value, kappa bound, gamma persistence, a
scalar floor, S cover / StepOnS, pointwise `Q(B)`, callbacks,
ChartAsk. Nothing here instantiates the Sigma key law.
-/

namespace CollatzConjecture.PhaseJointLambda

/-- Phase-joint cell as a function of the joint parameter `t`. -/
def cell (alpha A2 A3 B2 B3 t : ℝ) : ℝ :=
  t * A3 * B3 + (alpha - t) * (A3 * B2 + A2 * B3)
    + (1 - 2 * alpha + t) * A2 * B2

/-- The cell is affine in `t` with slope `(A2-A3)*(B2-B3)`, anchored
at the anti-common endpoint `t = 2*alpha-1`. -/
theorem cell_affine (alpha A2 A3 B2 B3 t : ℝ) :
    cell alpha A2 A3 B2 B3 t
      = cell alpha A2 A3 B2 B3 (2 * alpha - 1)
        + (t - (2 * alpha - 1)) * ((A2 - A3) * (B2 - B3)) := by
  unfold cell
  ring

/-- Difference form of the affine identity. -/
theorem cell_sub_cell (alpha A2 A3 B2 B3 t₁ t₂ : ℝ) :
    cell alpha A2 A3 B2 B3 t₂ - cell alpha A2 A3 B2 B3 t₁
      = (t₂ - t₁) * ((A2 - A3) * (B2 - B3)) := by
  unfold cell
  ring

/-- The slope is nonnegative when `A2 >= A3` and `B2 >= B3`. -/
theorem cell_slope_nonneg {A2 A3 B2 B3 : ℝ}
    (hA : A3 ≤ A2) (hB : B3 ≤ B2) :
    0 ≤ (A2 - A3) * (B2 - B3) :=
  mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)

/-- Hence the cell is monotone in `t` (in particular on the
Frechet interval `[2*alpha-1, alpha]`). -/
theorem cell_mono {alpha A2 A3 B2 B3 t₁ t₂ : ℝ}
    (hA : A3 ≤ A2) (hB : B3 ≤ B2) (ht : t₁ ≤ t₂) :
    cell alpha A2 A3 B2 B3 t₁ ≤ cell alpha A2 A3 B2 B3 t₂ := by
  have h := cell_sub_cell alpha A2 A3 B2 B3 t₁ t₂
  have hnn : 0 ≤ (t₂ - t₁) * ((A2 - A3) * (B2 - B3)) :=
    mul_nonneg (sub_nonneg.mpr ht) (cell_slope_nonneg hA hB)
  linarith

/-- Common-phase endpoint `t = alpha`. -/
theorem cell_at_alpha (alpha A2 A3 B2 B3 : ℝ) :
    cell alpha A2 A3 B2 B3 alpha
      = alpha * A3 * B3 + (1 - alpha) * A2 * B2 := by
  unfold cell
  ring

/-- Anti-common-phase endpoint `t = 2*alpha-1`. -/
theorem cell_at_anti (alpha A2 A3 B2 B3 : ℝ) :
    cell alpha A2 A3 B2 B3 (2 * alpha - 1)
      = (2 * alpha - 1) * A3 * B3
        + (1 - alpha) * (A3 * B2 + A2 * B3) := by
  unfold cell
  ring

/-- Lambda oa-cancellation: for `p` in `(0,1)`, `oa <= 4` and any
`oh`, `p^oa * (1-p)^(4-oa) * (p/(1-p))^(oh-oa) = (1-p)^4 *
(p/(1-p))^oh`, with integer exponent `oh-oa`. -/
theorem lambda_oa_cancellation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {oa oh : ℕ} (hoa : oa ≤ 4) :
    p ^ oa * (1 - p) ^ (4 - oa)
        * (p / (1 - p)) ^ ((oh : ℤ) - (oa : ℤ))
      = (1 - p) ^ 4 * (p / (1 - p)) ^ oh := by
  have hq : (1 - p) ≠ 0 := by positivity
  have hr : p / (1 - p) ≠ 0 := div_ne_zero (ne_of_gt hp0) hq
  have hp_eq : p = (1 - p) * (p / (1 - p)) := by
    field_simp
  calc p ^ oa * (1 - p) ^ (4 - oa)
        * (p / (1 - p)) ^ ((oh : ℤ) - (oa : ℤ))
      = ((1 - p) ^ oa * (1 - p) ^ (4 - oa))
          * ((p / (1 - p)) ^ oa
            * (p / (1 - p)) ^ ((oh : ℤ) - (oa : ℤ))) := by
        nth_rewrite 1 [hp_eq]
        rw [mul_pow]
        ring
    _ = (1 - p) ^ 4 * (p / (1 - p)) ^ oh := by
        rw [← pow_add, Nat.add_sub_cancel' hoa,
          ← zpow_natCast (p / (1 - p)) oa,
          ← zpow_add₀ hr,
          show (oa : ℤ) + ((oh : ℤ) - (oa : ℤ)) = (oh : ℤ) by ring,
          zpow_natCast]

/-- Leaf weight with the source exponent
`min(g+oh-oa,0) - min(g,0)`. -/
noncomputable def leafWeight (p : ℝ) (g : ℤ) (oa oh : ℕ) : ℝ :=
  p ^ oa * (1 - p) ^ (4 - oa)
    * (p / (1 - p)) ^ (min (g + (oh : ℤ) - (oa : ℤ)) 0 - min g 0)

/-- Nonpositive regime: `g <= 0` and `g+oh-oa <= 0` gives the
oa-free weight `(1-p)^4 * r^oh`. -/
theorem leafWeight_eq_of_nonpos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {g : ℤ} {oa oh : ℕ} (hoa : oa ≤ 4)
    (hg : g ≤ 0) (hg' : g + (oh : ℤ) - (oa : ℤ) ≤ 0) :
    leafWeight p g oa oh = (1 - p) ^ 4 * (p / (1 - p)) ^ oh := by
  unfold leafWeight
  rw [min_eq_left hg', min_eq_left hg,
    show g + (oh : ℤ) - (oa : ℤ) - g = (oh : ℤ) - (oa : ℤ) by ring]
  exact lambda_oa_cancellation hp0 hp1 hoa

/-- Nonnegative regime: `g >= 0` and `g+oh-oa >= 0` gives the
oa-only weight `p^oa * (1-p)^(4-oa)`. -/
theorem leafWeight_eq_of_nonneg {p : ℝ}
    {g : ℤ} {oa oh : ℕ}
    (hg : 0 ≤ g) (hg' : 0 ≤ g + (oh : ℤ) - (oa : ℤ)) :
    leafWeight p g oa oh = p ^ oa * (1 - p) ^ (4 - oa) := by
  unfold leafWeight
  rw [min_eq_right hg', min_eq_right hg]
  simp

#print axioms cell_affine
#print axioms cell_mono
#print axioms lambda_oa_cancellation
#print axioms leafWeight_eq_of_nonpos
#print axioms leafWeight_eq_of_nonneg

end CollatzConjecture.PhaseJointLambda
