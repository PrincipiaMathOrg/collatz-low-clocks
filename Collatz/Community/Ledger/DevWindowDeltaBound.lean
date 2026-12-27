import Mathlib.Tactic

namespace DevWindowDeltaBound

/-- Deviation coordinate `dev = (b - theta) / D`. -/
noncomputable def dev (b theta D : ℚ) : ℚ := (b - theta) / D

/-- Centre coordinate `C = dev + delta`. -/
def centre (devValue delta : ℚ) : ℚ := devValue + delta

/-- Corrected survivor filter from the part statement. -/
def Survivor (devValue delta1 Cmin Cmax : ℚ) (k0 : ℕ) : Prop :=
  devValue + delta1 ≤ Cmax ∧
    Cmin ≤ devValue + delta1 + (2 : ℚ) ^ 33 / 3 ^ (k0 + 1)

theorem b_eq_of_dev {b theta D : ℚ} (hD : D ≠ 0) :
    b = theta + D * dev b theta D := by
  unfold dev
  field_simp
  ring

theorem dev_le_of_b_le_cap {b theta D cap : ℚ} (hD : 0 < D) (hb : b ≤ cap) :
    dev b theta D ≤ (cap - theta) / D := by
  unfold dev
  gcongr

theorem dev_pos_of_theta_lt_b {b theta D : ℚ} (hD : 0 < D) (hb : theta < b) :
    0 < dev b theta D := by
  unfold dev
  exact div_pos (sub_pos.mpr hb) hD

theorem centre_bounds_of_abs_delta_le {devValue delta bound : ℚ}
    (hdelta : |delta| ≤ bound) :
    devValue - bound ≤ centre devValue delta ∧
      centre devValue delta ≤ devValue + bound := by
  unfold centre
  constructor <;> linarith [neg_le_of_abs_le hdelta, le_of_abs_le hdelta]

theorem correction_term_pos (k0 : ℕ) :
    0 < (2 : ℚ) ^ 33 / 3 ^ (k0 + 1) := by positivity

/-- If the (explicitly hypothesised) prefix bound is `delta ≤ oPre / 3^k`
with final `k ∈ [46, 70]`, the centre is at most `dev + oPre / 3^46`. -/
theorem centre_le_of_prefix_delta_bound {devValue delta : ℚ} {oPre k : ℕ}
    (hdelta : delta ≤ (oPre : ℚ) / 3 ^ k) (hk : 46 ≤ k) :
    centre devValue delta ≤ devValue + (oPre : ℚ) / 3 ^ 46 := by
  have hmono : (oPre : ℚ) / 3 ^ k ≤ (oPre : ℚ) / 3 ^ 46 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hk
  unfold centre
  linarith

theorem survivor_window {devValue delta1 Cmin Cmax : ℚ} {k0 : ℕ}
    (h : Survivor devValue delta1 Cmin Cmax k0) :
    Cmin - (2 : ℚ) ^ 33 / 3 ^ (k0 + 1) ≤ devValue + delta1 ∧
      devValue + delta1 ≤ Cmax := by
  obtain ⟨hupper, hlower⟩ := h
  constructor <;> linarith

theorem survivor_width {devValue delta1 Cmin Cmax : ℚ} {k0 : ℕ}
    (h : Survivor devValue delta1 Cmin Cmax k0) :
    Cmin ≤ Cmax + (2 : ℚ) ^ 33 / 3 ^ (k0 + 1) := by
  obtain ⟨hupper, hlower⟩ := h
  linarith

/-- Determination of `b` from the survivor window: with `D > 0` and
`delta1 = delta`, the filter bounds `b` between explicit affine endpoints. -/
theorem b_window_of_survivor {b theta D delta Cmin Cmax : ℚ} {k0 : ℕ}
    (hD : 0 < D)
    (h : Survivor (dev b theta D) delta Cmin Cmax k0) :
    theta + D * (Cmin - (2 : ℚ) ^ 33 / 3 ^ (k0 + 1) - delta) ≤ b ∧
      b ≤ theta + D * (Cmax - delta) := by
  obtain ⟨hlower, hupper⟩ := survivor_window h
  have hb : b = theta + D * dev b theta D := b_eq_of_dev (ne_of_gt hD)
  have h1 : D * (Cmin - (2 : ℚ) ^ 33 / 3 ^ (k0 + 1) - delta)
      ≤ D * dev b theta D :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hD)
  have h2 : D * dev b theta D ≤ D * (Cmax - delta) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hD)
  constructor <;> linarith

end DevWindowDeltaBound
