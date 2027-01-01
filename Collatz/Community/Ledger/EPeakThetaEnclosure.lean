import Mathlib

/-!
# E_peak theta enclosure (abstract core)

Abstract algebra for the E_peak theta enclosure with upper
main-coefficient 1, plus the dc Uc-scale family identity
`fac0 - (4 - r) * h0 = -G(129G + 452) / (20736(G + 1)) <= -269/25920`
for `G ∈ (2/3, 1)`, where `x = (1+G) * 16/81`,
`r = G / (16(1+G))`, `K = G/81`,
`fac0 = (1 - r/2)(1 + K - x)` and `h0 = (1 - x)/4 + 7K/16`.

Scope: the identification of `theta`, `main`, `fac`, `dc`, `q`, `Uc`
with the concrete E_peak gap lines is an explicit hypothesis of the
consumer, not proved here. The full `dc <= -main/200` family is a
second stage and is not claimed. No census/gamma/persistence claim.
-/

namespace EPeakThetaEnclosure

/-- The family factor `fac0 = (1 - r/2)(1 + K - x)` at
`x = (1+G) * 16/81`, `r = G / (16(1+G))`, `K = G/81`. -/
noncomputable def fac0 (G : ℝ) : ℝ :=
  (1 - (G / (16 * (1 + G))) / 2) * (1 + G / 81 - (1 + G) * 16 / 81)

/-- The family offset `h0 = (1 - x)/4 + 7K/16` at
`x = (1+G) * 16/81`, `K = G/81`. -/
noncomputable def h0 (G : ℝ) : ℝ :=
  (1 - (1 + G) * 16 / 81) / 4 + 7 * (G / 81) / 16

/-- Theta max-algebra: the common `main * fac` term factors out. -/
theorem theta_eq {theta main fac dc q : ℝ}
    (h : theta = max (3 / 2 + main * fac - dc) (3 - 3 * q / 8 + main * fac)) :
    theta = main * fac + max (3 / 2 - dc) (3 - 3 * q / 8) := by
  rw [h]
  rcases le_total (3 / 2 - dc) (3 - 3 * q / 8) with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
  · rw [max_eq_left hle, max_eq_left (by linarith)]; ring

/-- Two-sided enclosure with upper main-coefficient 1, from a lower
bound `lb < fac`, `fac < 1`, and `-1/20480 ≤ dc ≤ 1/(4Uc)`. -/
theorem enclosure {theta main fac dc q Uc lb : ℝ}
    (h : theta = max (3 / 2 + main * fac - dc) (3 - 3 * q / 8 + main * fac))
    (hmain : 0 ≤ main) (hlb : lb < fac) (hfac : fac < 1)
    (hdc_lo : -1 / 20480 ≤ dc) (hdc_hi : dc ≤ 1 / (4 * Uc)) :
    main * lb + max (3 / 2 - 1 / (4 * Uc)) (3 - 3 * q / 8) ≤ theta ∧
      theta ≤ main + max (3 / 2 + 1 / 20480) (3 - 3 * q / 8) := by
  rw [theta_eq h]
  constructor
  · have h1 : main * lb ≤ main * fac :=
      mul_le_mul_of_nonneg_left hlb.le hmain
    have h2 : max (3 / 2 - 1 / (4 * Uc)) (3 - 3 * q / 8)
        ≤ max (3 / 2 - dc) (3 - 3 * q / 8) :=
      max_le_max (by linarith) le_rfl
    linarith
  · have h1 : main * fac ≤ main := by
      have := mul_le_mul_of_nonneg_left hfac.le hmain
      simpa using this
    have h2 : max (3 / 2 - dc) (3 - 3 * q / 8)
        ≤ max (3 / 2 + 1 / 20480) (3 - 3 * q / 8) :=
      max_le_max (by linarith) le_rfl
    linarith

/-- Enclosure at the stated `175/288 < fac` lower bound. -/
theorem enclosure_175 {theta main fac dc q Uc : ℝ}
    (h : theta = max (3 / 2 + main * fac - dc) (3 - 3 * q / 8 + main * fac))
    (hmain : 0 ≤ main) (hlb : 175 / 288 < fac) (hfac : fac < 1)
    (hdc_lo : -1 / 20480 ≤ dc) (hdc_hi : dc ≤ 1 / (4 * Uc)) :
    main * (175 / 288) + max (3 / 2 - 1 / (4 * Uc)) (3 - 3 * q / 8) ≤ theta ∧
      theta ≤ main + max (3 / 2 + 1 / 20480) (3 - 3 * q / 8) :=
  enclosure h hmain hlb hfac hdc_lo hdc_hi

/-- Enclosure at the sharper `j ≥ 7` lower bound `635/864 < fac`. -/
theorem enclosure_j7 {theta main fac dc q Uc : ℝ}
    (h : theta = max (3 / 2 + main * fac - dc) (3 - 3 * q / 8 + main * fac))
    (hmain : 0 ≤ main) (hlb : 635 / 864 < fac) (hfac : fac < 1)
    (hdc_lo : -1 / 20480 ≤ dc) (hdc_hi : dc ≤ 1 / (4 * Uc)) :
    main * (635 / 864) + max (3 / 2 - 1 / (4 * Uc)) (3 - 3 * q / 8) ≤ theta ∧
      theta ≤ main + max (3 / 2 + 1 / 20480) (3 - 3 * q / 8) :=
  enclosure h hmain hlb hfac hdc_lo hdc_hi

/-- Exact family identity, verified in exact rational arithmetic
before drafting. -/
theorem family_identity {G : ℝ} (hG : G ≠ -1) :
    fac0 G - (4 - G / (16 * (1 + G))) * h0 G
      = -G * (129 * G + 452) / (20736 * (G + 1)) := by
  unfold fac0 h0
  have h1 : (1 + G) ≠ 0 := by
    intro hcon; apply hG; linarith
  have h2 : G + 1 ≠ 0 := by
    intro hcon; apply hG; linarith
  have h3 : (16 : ℝ) * (1 + G) ≠ 0 := mul_ne_zero (by norm_num) h1
  have h4 : (20736 : ℝ) * (G + 1) ≠ 0 := mul_ne_zero (by norm_num) h2
  field_simp [h1, h2, h3, h4]
  ring

/-- The family value is at most `-269/25920` on `(2/3, 1)`, with
equality in the limit `G → 2/3`; the difference factors as
`5184 * (3G - 2) * (215G + 538)` after clearing denominators. -/
theorem family_bound {G : ℝ} (hlo : 2 / 3 < G) (hhi : G < 1) :
    fac0 G - (4 - G / (16 * (1 + G))) * h0 G ≤ -269 / 25920 := by
  rw [family_identity (by linarith : G ≠ -1)]
  have hpos : (0 : ℝ) < 20736 * (G + 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hfact : (0 : ℝ) ≤ 5184 * (3 * G - 2) * (215 * G + 538) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  nlinarith [hfact]

end EPeakThetaEnclosure
