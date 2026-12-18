import Mathlib

/-!
# Window-mean ratio of a two-phase mixture

Source: part lean-3af866c393eb (0f3f DP slice; consumer n-98f45dd26e).

A positive sequence is split into two phases (bad/good). In a window, the pooled mean is
`pooled p B G = p B + (1 - p) G`, with `p` the bad-phase proportion and `B`, `G` the phase means.
From a window `lo` to a window `hi` with position ratio `r = hi/lo ≥ 1`, each phase decays:
`B' ≤ r^(-a_b) B`, `G' ≤ r^(-a_g) G`; the proportion moves from `p` to `p'`.

* `pooled_shift`: `pooled p' B G = pooled p B G + (p' - p)(B - G)` (mediant identity).
* `pooled_le` (exact): `pooled p' B' G' ≤ r^(-min a_b a_g) (pooled p B G + (p' - p)(B - G))`.
* `ratio_le`: `pooled p' B' G' / pooled p B G ≤ r^(-min a_b a_g) (1 + |p' - p| |B - G| / min B G)`;
  `level_ratio_form`: `|B - G| / min B G = |κ - 1| / min κ 1` with `κ = B/G`.
* `ratio_le_of_drift_nonpos`: if `(p' - p)(B - G) ≤ 0` (the mix moves toward the lower phase),
  the pooled ratio is at most `r^(-min a_b a_g)`.
* `log_ratio_le`: `log(pooled'/pooled) ≤ -(min a_b a_g) log r + log(1 + |p' - p| |B - G| / min B G)`,
  i.e. the pooled window-mean exponent is at least `min a_b a_g - log(1 + ε)/log r`.
* `ratio_attained`: `p = 0`, `p' = 1`, `B ≥ G`, both phases at rate `a`: equality in `ratio_le`.
-/

namespace PhaseMixtureRatio

/-- Pooled window mean: bad-phase proportion `p`, phase means `B` (bad) and `G` (good). -/
def pooled (p B G : ℝ) : ℝ := p * B + (1 - p) * G

/-- Mediant identity. -/
theorem pooled_shift (p p' B G : ℝ) :
    pooled p' B G = pooled p B G + (p' - p) * (B - G) := by
  unfold pooled
  ring

/-- For `r ≥ 1`, `r^(-a) ≤ r^(-min a b)`. -/
theorem rpow_neg_le_min {r : ℝ} (hr : 1 ≤ r) (a b : ℝ) : r ^ (-a) ≤ r ^ (-(min a b)) :=
  Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg (min_le_left a b))

/-- A mixture with `p ∈ [0, 1]` is at least the smaller phase mean. -/
theorem min_le_pooled {p B G : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : min B G ≤ pooled p B G := by
  unfold pooled
  have h1 : min B G ≤ B := min_le_left B G
  have h2 : min B G ≤ G := min_le_right B G
  nlinarith

/-- **Exact mediant bound.** -/
theorem pooled_le {r p p' B G B' G' ab ag : ℝ} (hr : 1 ≤ r) (hp0' : 0 ≤ p') (hp1' : p' ≤ 1)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hB' : B' ≤ r ^ (-ab) * B) (hG' : G' ≤ r ^ (-ag) * G) :
    pooled p' B' G' ≤ r ^ (-(min ab ag)) * (pooled p B G + (p' - p) * (B - G)) := by
  set L := r ^ (-(min ab ag))
  have hb : B' ≤ L * B :=
    hB'.trans (mul_le_mul_of_nonneg_right (rpow_neg_le_min hr ab ag) hB)
  have hg : G' ≤ L * G :=
    hG'.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg (min_le_right ab ag))) hG)
  calc pooled p' B' G' = p' * B' + (1 - p') * G' := rfl
    _ ≤ p' * (L * B) + (1 - p') * (L * G) :=
        add_le_add (mul_le_mul_of_nonneg_left hb hp0')
          (mul_le_mul_of_nonneg_left hg (by linarith))
    _ = L * pooled p' B G := by unfold pooled; ring
    _ = L * (pooled p B G + (p' - p) * (B - G)) := by rw [pooled_shift p p']

/-- **Ratio form.** -/
theorem ratio_le {r p p' B G B' G' ab ag : ℝ} (hr : 1 ≤ r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp0' : 0 ≤ p') (hp1' : p' ≤ 1) (hB : 0 < B) (hG : 0 < G) (hB' : B' ≤ r ^ (-ab) * B)
    (hG' : G' ≤ r ^ (-ag) * G) :
    pooled p' B' G' / pooled p B G ≤
      r ^ (-(min ab ag)) * (1 + |p' - p| * |B - G| / min B G) := by
  set L := r ^ (-(min ab ag))
  have hL : 0 ≤ L := Real.rpow_nonneg (by linarith) _
  have hm : 0 < min B G := lt_min hB hG
  have hmM : min B G ≤ pooled p B G := min_le_pooled hp0 hp1
  have hM : 0 < pooled p B G := hm.trans_le hmM
  set X := |p' - p| * |B - G|
  have hX : 0 ≤ X := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hXM : X ≤ X * pooled p B G / min B G := by
    rw [le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hmM hX
  have hdrift : (p' - p) * (B - G) ≤ X :=
    (le_abs_self _).trans (abs_mul (p' - p) (B - G)).le
  rw [div_le_iff₀ hM]
  calc pooled p' B' G' ≤ L * (pooled p B G + (p' - p) * (B - G)) :=
        pooled_le hr hp0' hp1' hB.le hG.le hB' hG'
    _ ≤ L * (pooled p B G + X * pooled p B G / min B G) := by
        gcongr
        exact hdrift.trans hXM
    _ = L * (1 + X / min B G) * pooled p B G := by
        field_simp

/-- The ratio term through the level ratio `κ = B / G`. -/
theorem level_ratio_form {B G : ℝ} (hB : 0 < B) (hG : 0 < G) :
    |B - G| / min B G = |B / G - 1| / min (B / G) 1 := by
  have h1 : B / G - 1 = (B - G) / G := by field_simp
  have h2 : min (B / G) 1 = min B G / G := by
    rw [show (1 : ℝ) = G / G from (div_self hG.ne').symm, min_div_div_right hG.le]
  rw [h1, h2, abs_div, abs_of_pos hG]
  have hm : 0 < min B G := lt_min hB hG
  field_simp

/-- If the proportion drifts toward the lower-level phase, the pooled ratio decays at least
at rate `min a_b a_g`. -/
theorem ratio_le_of_drift_nonpos {r p p' B G B' G' ab ag : ℝ} (hr : 1 ≤ r) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hp0' : 0 ≤ p') (hp1' : p' ≤ 1) (hB : 0 < B) (hG : 0 < G)
    (hB' : B' ≤ r ^ (-ab) * B) (hG' : G' ≤ r ^ (-ag) * G) (hdrift : (p' - p) * (B - G) ≤ 0) :
    pooled p' B' G' / pooled p B G ≤ r ^ (-(min ab ag)) := by
  have hL : 0 ≤ r ^ (-(min ab ag)) := Real.rpow_nonneg (by linarith) _
  have hM : 0 < pooled p B G := (lt_min hB hG).trans_le (min_le_pooled hp0 hp1)
  rw [div_le_iff₀ hM]
  calc pooled p' B' G' ≤ r ^ (-(min ab ag)) * (pooled p B G + (p' - p) * (B - G)) :=
        pooled_le hr hp0' hp1' hB.le hG.le hB' hG'
    _ ≤ r ^ (-(min ab ag)) * pooled p B G := by
        apply mul_le_mul_of_nonneg_left _ hL
        linarith

/-- **Exponent form.** For `r > 1` the pooled window-mean exponent
`-log(pooled'/pooled)/log r` is at least `min a_b a_g - log(1 + ε)/log r`. -/
theorem log_ratio_le {r p p' B G B' G' ab ag : ℝ} (hr : 1 ≤ r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp0' : 0 ≤ p') (hp1' : p' ≤ 1) (hB : 0 < B) (hG : 0 < G) (hB' : B' ≤ r ^ (-ab) * B)
    (hG' : G' ≤ r ^ (-ag) * G) (hpos : 0 < pooled p' B' G') :
    Real.log (pooled p' B' G' / pooled p B G) ≤
      -(min ab ag) * Real.log r + Real.log (1 + |p' - p| * |B - G| / min B G) := by
  have hM : 0 < pooled p B G := (lt_min hB hG).trans_le (min_le_pooled hp0 hp1)
  have hr0 : 0 < r := by linarith
  have hε : 0 < 1 + |p' - p| * |B - G| / min B G := by
    have : 0 ≤ |p' - p| * |B - G| / min B G :=
      div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (lt_min hB hG).le
    linarith
  calc Real.log (pooled p' B' G' / pooled p B G)
      ≤ Real.log (r ^ (-(min ab ag)) * (1 + |p' - p| * |B - G| / min B G)) :=
        Real.log_le_log (div_pos hpos hM)
          (ratio_le hr hp0 hp1 hp0' hp1' hB hG hB' hG')
    _ = -(min ab ag) * Real.log r + Real.log (1 + |p' - p| * |B - G| / min B G) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hr0 _).ne' hε.ne', Real.log_rpow hr0]

/-- **Sharpness.** All weight moves from the lower phase `G` to the higher phase `B ≥ G`, both
phases decaying at the same rate `a`: `ratio_le` holds with equality. -/
theorem ratio_attained {r B G a : ℝ} (hG : 0 < G) (hBG : G ≤ B) :
    pooled 1 (r ^ (-a) * B) (r ^ (-a) * G) / pooled 0 B G =
      r ^ (-(min a a)) * (1 + |(1 : ℝ) - 0| * |B - G| / min B G) := by
  have h1 : pooled 1 (r ^ (-a) * B) (r ^ (-a) * G) = r ^ (-a) * B := by unfold pooled; ring
  have h2 : pooled 0 B G = G := by unfold pooled; ring
  have h3 : (1 : ℝ) + (B - G) / G = B / G := by
    rw [sub_div, div_self hG.ne']
    ring
  rw [h1, h2, min_self, min_eq_right hBG, abs_of_nonneg (sub_nonneg.mpr hBG), sub_zero, abs_one,
    one_mul, h3, mul_div_assoc]

#print axioms pooled_shift
#print axioms pooled_le
#print axioms ratio_le
#print axioms level_ratio_form
#print axioms ratio_le_of_drift_nonpos
#print axioms log_ratio_le
#print axioms ratio_attained

end PhaseMixtureRatio
