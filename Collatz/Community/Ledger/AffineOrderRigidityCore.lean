import Mathlib

/- All-points order rigidity, staged abstract core
(part lean-6d0e3838cf3b).

Affine order rigidity: for affine `f t = a*t + b` and
`g t = c*t + d` with slope gap `c < a`, the difference
`f t - g t` is strictly increasing, so the order at one point
propagates to all later points, the crossing (if any) is
unique, and a two-point test with a slope bound certifies the
order on a whole tail.  With a minimum slope gap `delta > 0`,
the difference grows by at least `delta` per unit step, giving
the power-gap style quantitative form.

NOT established here: the 708-limb donor packet, 1400 order
tests, minimum odd slope, 3903-step power gap, signed table,
and any transfer to noDivergentOrbit / noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.AffineOrderRigidityCore

/-- Difference of two affine functions is affine with slope
equal to the slope gap. -/
theorem diff_eq (a b c d t : ℝ) :
    (a * t + b) - (c * t + d) = (a - c) * t + (b - d) := by ring

/-- With positive slope gap, the difference is strictly
increasing. -/
theorem diff_strictMono {a b c d : ℝ} (h : c < a) :
    StrictMono fun t : ℝ => (a * t + b) - (c * t + d) := by
  intro x y hxy
  have hgap : 0 < a - c := by linarith
  have := mul_lt_mul_of_pos_left hxy hgap
  simp only [diff_eq] at *
  linarith

/-- Order propagates forward: if `g t₀ <= f t₀` and `c < a`,
then `g t <= f t` for all `t >= t₀`, strictly for `t > t₀`
unless equality held with... in fact strictly. -/
theorem order_propagates {a b c d t₀ t : ℝ} (h : c < a)
    (h0 : c * t₀ + d ≤ a * t₀ + b) (ht : t₀ ≤ t) :
    c * t + d ≤ a * t + b := by
  have hgap : 0 ≤ a - c := by linarith
  have hstep : (a - c) * t₀ ≤ (a - c) * t :=
    mul_le_mul_of_nonneg_left ht hgap
  linarith

theorem order_strict_after {a b c d t₀ t : ℝ} (h : c < a)
    (h0 : c * t₀ + d ≤ a * t₀ + b) (ht : t₀ < t) :
    c * t + d < a * t + b := by
  have hgap : 0 < a - c := by linarith
  have hstep : (a - c) * t₀ < (a - c) * t :=
    mul_lt_mul_of_pos_left ht hgap
  linarith

/-- Unique crossing: two distinct points cannot both be
equalities when slopes differ. -/
theorem crossing_unique {a b c d x y : ℝ} (h : c < a)
    (hx : a * x + b = c * x + d) (hy : a * y + b = c * y + d) :
    x = y := by
  have hgap : a - c ≠ 0 := by linarith
  have h1 : (a - c) * x = d - b := by linarith
  have h2 : (a - c) * y = d - b := by linarith
  exact mul_left_cancel₀ hgap (by rw [h1, h2])

/-- Quantitative gap: with slope gap at least `delta > 0`, the
difference grows by at least `delta * (t - t₀)` on the tail. -/
theorem gap_growth {a b c d delta t₀ t : ℝ}
    (hdelta : delta ≤ a - c) (ht : t₀ ≤ t) :
    ((a * t₀ + b) - (c * t₀ + d)) + delta * (t - t₀) ≤
      (a * t + b) - (c * t + d) := by
  have hstep : delta * (t - t₀) ≤ (a - c) * (t - t₀) :=
    mul_le_mul_of_nonneg_right hdelta (by linarith)
  linarith

/-- Two-point test: order at both ends of an interval plus
affineness gives order throughout (convexity of the
difference). -/
theorem order_on_interval {a b c d x y t : ℝ}
    (hx : c * x + d ≤ a * x + b) (hy : c * y + d ≤ a * y + b)
    (hxy : x ≤ y) (ht1 : x ≤ t) (ht2 : t ≤ y) :
    c * t + d ≤ a * t + b := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have : t = x := by linarith
    rw [this]; exact hx
  · -- t is a convex combination of x and y
    have hfrac : (0:ℝ) ≤ (y - t) / (y - x) := by
      apply div_nonneg <;> linarith
    have hfrac2 : (0:ℝ) ≤ (t - x) / (y - x) := by
      apply div_nonneg <;> linarith
    have hsum : (y - t) / (y - x) + (t - x) / (y - x) = 1 := by
      field_simp
      ring
    have hdiff : (a * t + b) - (c * t + d) =
        ((y - t) / (y - x)) * ((a * x + b) - (c * x + d)) +
        ((t - x) / (y - x)) * ((a * y + b) - (c * y + d)) := by
      field_simp
      ring
    have hnn : 0 ≤ (a * t + b) - (c * t + d) := by
      rw [hdiff]
      apply add_nonneg <;> apply mul_nonneg
      · exact hfrac
      · linarith
      · exact hfrac2
      · linarith
    linarith

/-- Finite packet form: if every limb's affine pair has slope
gap and base order at `t₀`, the whole packet is ordered on the
tail `t >= t₀`. -/
theorem packet_ordered {ι : Type*} (limbs : Finset ι)
    (a b c d : ι → ℝ) (t₀ : ℝ)
    (hslope : ∀ i ∈ limbs, c i < a i)
    (hbase : ∀ i ∈ limbs, c i * t₀ + d i ≤ a i * t₀ + b i)
    {t : ℝ} (ht : t₀ ≤ t) :
    ∀ i ∈ limbs, c i * t + d i ≤ a i * t + b i :=
  fun i hi => order_propagates (hslope i hi) (hbase i hi) ht

end CollatzConjecture.AffineOrderRigidityCore
