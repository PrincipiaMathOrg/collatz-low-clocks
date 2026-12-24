import Mathlib

/-!
# E_peak i=0 witness (abstract core)

The sequence `e m = 1/8 - (1/2)(2/3)^m + 2(1/3)^m` satisfies
`e m >= 11/216` for all `m`, with equality at `m = 3, 4`
(exact-verified in rational arithmetic before drafting).
Given the scaled E/D/A line formulas at the witness as explicit
hypotheses, the scaled minimum is at least
`-1 + 11G/216 - G/(16Uc) - 1/60000`, and hence
`theta <= 3/2 + 97G/216 + G/(16Uc) + 1/60000 <= 1.977`
for `0 <= G <= 1`, `Uc >= 9/4`.

Scope: identification of the scaled lines with the concrete
ACDE/DEAC/EACD gap lines, and the `eps` bound in situ, are explicit
consumer hypotheses, not proved here. No census/gamma/persistence
claim.
-/

namespace EPeakI0Witness

/-- The i=0 witness sequence `e m = 1/8 - (1/2)(2/3)^m + 2(1/3)^m`. -/
noncomputable def e (m : ℕ) : ℝ :=
  1 / 8 - (1 / 2) * (2 / 3 : ℝ) ^ m + 2 * (1 / 3 : ℝ) ^ m

theorem e_three : e 3 = 11 / 216 := by
  unfold e; norm_num

theorem e_diff (m : ℕ) :
    e (m + 1) - e m = (1 / 3 : ℝ) ^ m * ((2 : ℝ) ^ m / 6 - 4 / 3) := by
  unfold e
  rw [pow_succ, pow_succ, div_pow,
    show (1 / 3 : ℝ) ^ m = 1 / 3 ^ m by rw [div_pow]; norm_num]
  ring

/-- `e m >= 11/216` for all `m`, equality at `m = 3, 4`. -/
theorem e_ge (m : ℕ) : 11 / 216 ≤ e m := by
  match m with
  | 0 => unfold e; norm_num
  | 1 => unfold e; norm_num
  | 2 => unfold e; norm_num
  | m + 3 =>
    have key : ∀ k : ℕ, e 3 ≤ e (3 + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hdiff : 0 ≤ e (3 + k + 1) - e (3 + k) := by
          rw [e_diff]
          apply mul_nonneg (by positivity)
          have h2 : (8 : ℝ) ≤ 2 ^ (3 + k) := by
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (3 + k) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hsum : 3 + (k + 1) = 3 + k + 1 := by ring
        rw [hsum]
        linarith
    have := key m
    rw [e_three] at this
    have hsum : 3 + m = m + 3 := by ring
    rw [hsum] at this
    exact this

/-- Scaled E/D/A lines at the witness are all at least the target
bound, given their closed forms as explicit hypotheses. -/
theorem scaled_lines_ge {G Uc : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1)
    {Em Dm Am eps : ℕ → ℝ}
    (hE : ∀ m, Em m = -1 + G * e m - G / (16 * Uc) + eps m)
    (heps : ∀ m, |eps m| ≤ 1 / 60000)
    (hD : ∀ m, -1 + G / 8 - G / (16 * Uc) - 1 / 60000 ≤ Dm m)
    (hA : ∀ m, -3 + 2 * (3 / 2 : ℝ) ^ m + 2 * G / 2 ^ m - 3 * G / 8
      - G / (16 * Uc) - 1 / 60000 ≤ Am m) :
    (∀ m, -1 + 11 * G / 216 - G / (16 * Uc) - 1 / 60000 ≤ Em m) ∧
    (∀ m, -1 + 11 * G / 216 - G / (16 * Uc) - 1 / 60000 ≤ Dm m) ∧
    (∀ m, -1 + 11 * G / 216 - G / (16 * Uc) - 1 / 60000 ≤ Am m) := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [hE m]
    have h1 : 11 * G / 216 ≤ G * e m := by
      have := mul_le_mul_of_nonneg_left (e_ge m) hG0
      linarith [this]
    have h2 : -(1 / 60000 : ℝ) ≤ eps m := neg_le_of_abs_le (heps m)
    linarith
  · have := hD m
    linarith
  · have hAm := hA m
    match m with
    | 0 =>
      simp only [pow_zero] at hAm ⊢
      linarith
    | m + 1 =>
      have hpow : (3 : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ (m + 1) := by
        calc (3 : ℝ) / 2 = (3 / 2 : ℝ) ^ 1 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      have hterm : 0 ≤ 2 * G / 2 ^ (m + 1) := by positivity
      linarith

/-- Theta conclusion from the scaled minimum bound and the
`V(f + 1/2) = (1+G)/2 - q/8` identity, all as explicit hypotheses. -/
theorem theta_le {theta V E f G Uc q : ℝ}
    (htheta : theta = (f - E) * V)
    (hf : V * (f + 1 / 2) = (1 + G) / 2 - q / 8)
    (hq : 0 ≤ q)
    (hE : -1 + 11 * G / 216 - G / (16 * Uc) - 1 / 60000 ≤ V * (E + 1 / 2)) :
    theta ≤ 3 / 2 + 97 * G / 216 + G / (16 * Uc) + 1 / 60000 := by
  have hdecomp : theta = V * (f + 1 / 2) - V * (E + 1 / 2) := by
    rw [htheta]; ring
  rw [hdecomp, hf]
  linarith

/-- Uniform numeric bound `theta <= 1.977` for `0 <= G <= 1`,
`Uc >= 9/4`. -/
theorem theta_le_1977 {theta V E f G Uc q : ℝ}
    (htheta : theta = (f - E) * V)
    (hf : V * (f + 1 / 2) = (1 + G) / 2 - q / 8)
    (hq : 0 ≤ q) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hUc : 9 / 4 ≤ Uc)
    (hE : -1 + 11 * G / 216 - G / (16 * Uc) - 1 / 60000 ≤ V * (E + 1 / 2)) :
    theta ≤ 1977 / 1000 := by
  have h1 := theta_le htheta hf hq hE
  have h2 : G / (16 * Uc) ≤ 1 / 36 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Uc)]
    nlinarith [hG1, hUc]
  linarith [h1, h2, hG1]

end EPeakI0Witness
