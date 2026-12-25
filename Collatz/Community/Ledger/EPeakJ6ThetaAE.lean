import Mathlib

/-!
# E_peak j>=6 theta_AE factorisation (abstract core)

The remainder `rem = V(2x-K)(1+K-x) / (4(2Uc-x))` in
`theta_AE = 3 - 3q/8 + rem` satisfies `0 < rem < 61/1000` under
the explicit sufficient hypotheses `16 <= V <= Uc`,
`0 <= K <= 1/81`, `0 < x <= 1/5`, `K < 2x`
(constant exact-verified in rational arithmetic before drafting).
Also: `E <= min(Epair, Eae)` from the two bounds, `theta =
max(theta_pair, theta_AE)` from the witness alternative, and the
`q = 4` boundary sign conclusions.

Scope: simplified ACDE_i/EACD_i gap-line forms, the theta_AE
formula in situ, and witness excess computations are explicit
consumer hypotheses, not proved here. No census/gamma/persistence
claim.
-/

namespace EPeakJ6ThetaAE

/-- The theta_AE remainder term. -/
noncomputable def rem (V Uc K x : ℝ) : ℝ :=
  V * (2 * x - K) * (1 + K - x) / (4 * (2 * Uc - x))

theorem rem_pos {V Uc K x : ℝ}
    (hV : 16 ≤ V) (hVU : V ≤ Uc) (hK0 : 0 ≤ K) (hK : K ≤ 1 / 81)
    (hx0 : 0 < x) (hx : x ≤ 1 / 5) (hKx : K < 2 * x) :
    0 < rem V Uc K x := by
  unfold rem
  apply div_pos
  · apply mul_pos (mul_pos (by linarith) (by linarith))
    linarith
  · linarith

theorem rem_lt {V Uc K x : ℝ}
    (hV : 16 ≤ V) (hVU : V ≤ Uc) (hK0 : 0 ≤ K) (hK : K ≤ 1 / 81)
    (hx0 : 0 < x) (hx : x ≤ 1 / 5) (hKx : K < 2 * x) :
    rem V Uc K x < 61 / 1000 := by
  unfold rem
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 4 * (2 * Uc - x))]
  have hnum : V * (2 * x - K) * (1 + K - x) ≤ V * (2 / 5) * (82 / 81) := by
    have hprod : (2 * x - K) * (1 + K - x) ≤ (2 / 5) * (82 / 81) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hstep := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ V)
    convert hstep using 1 <;> ring
  nlinarith [hnum, hV, hVU, hx]

/-- Theta_AE enclosure from the formula and remainder bounds. -/
theorem thetaAE_bounds {thetaAE q V Uc K x : ℝ}
    (h : thetaAE = 3 - 3 * q / 8 + rem V Uc K x)
    (hV : 16 ≤ V) (hVU : V ≤ Uc) (hK0 : 0 ≤ K) (hK : K ≤ 1 / 81)
    (hx0 : 0 < x) (hx : x ≤ 1 / 5) (hKx : K < 2 * x) :
    3 - 3 * q / 8 < thetaAE ∧ thetaAE < 3 - 3 * q / 8 + 61 / 1000 := by
  rw [h]
  constructor <;> linarith [rem_pos hV hVU hK0 hK hx0 hx hKx,
    rem_lt hV hVU hK0 hK hx0 hx hKx]

/-- `E <= min(Epair, Eae)` from the two separate bounds. -/
theorem E_le_min {E Epair Eae : ℝ}
    (h1 : E ≤ Epair) (h2 : E ≤ Eae) : E ≤ min Epair Eae :=
  le_min h1 h2

/-- `theta = max(theta_pair, theta_AE)` from the witness
alternative and the two lower bounds. -/
theorem theta_eq_max {theta thetaPair thetaAE : ℝ}
    (h1 : thetaPair ≤ theta) (h2 : thetaAE ≤ theta)
    (hw : theta = thetaPair ∨ theta = thetaAE) :
    theta = max thetaPair thetaAE := by
  rcases hw with rfl | rfl
  · exact (max_eq_left h2).symm
  · exact (max_eq_right h1).symm

/-- q=4 boundary: below 4 the AE theta exceeds 3/2; at or above 4
it is below 3/2 + 61/1000. -/
theorem q_boundary {thetaAE q V Uc K x : ℝ}
    (h : thetaAE = 3 - 3 * q / 8 + rem V Uc K x)
    (hV : 16 ≤ V) (hVU : V ≤ Uc) (hK0 : 0 ≤ K) (hK : K ≤ 1 / 81)
    (hx0 : 0 < x) (hx : x ≤ 1 / 5) (hKx : K < 2 * x) :
    (q < 4 → 3 / 2 < thetaAE) ∧
      (4 ≤ q → thetaAE < 3 / 2 + 61 / 1000) := by
  have hb := thetaAE_bounds h hV hVU hK0 hK hx0 hx hKx
  constructor
  · intro hq; linarith [hb.1]
  · intro hq; linarith [hb.2]

end EPeakJ6ThetaAE
